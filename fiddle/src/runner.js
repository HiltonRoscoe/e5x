/**
 * Sandboxed iframe runner builder for E5X Fiddle.
 *
 * Receives already-lowered ES module JS from `@e5x/syntax` and builds an
 * isolated `srcdoc` HTML document that mounts `@e5x/runtime` and the user
 * module as in-sandbox Blob ES modules (avoiding `data:` import-map quirks in
 * opaque-origin `sandbox="allow-scripts"` iframes) and captures console output
 * and runtime errors via `postMessage`.
 */
import { parse } from 'acorn';
import MagicString from 'magic-string';

export const MESSAGE_SOURCE = 'e5x-fiddle';
export const DEFAULT_TIMEOUT_MS = 5000;
export const DEFAULT_MAX_CONSOLE_MESSAGES = 500;

const VALID_MESSAGE_TYPES = new Set(['console', 'clear', 'runtime-error', 'done']);
const VALID_CONSOLE_LEVELS = new Set(['log', 'info', 'warn', 'error']);

const RUNTIME_SYMBOL_HINTS = new Set([
  'XML',
  'XMLList',
  'QName',
  'Namespace',
  'NoNamespace',
  'xml',
  'xmlList',
  'addXml',
  'isXMLName',
  'forEachValues'
]);

const VLQ_CHARS = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
const VLQ_LOOKUP = new Int8Array(128).fill(-1);
for (let i = 0; i < VLQ_CHARS.length; i++) {
  VLQ_LOOKUP[VLQ_CHARS.charCodeAt(i)] = i;
}

/**
 * UTF-8 safe Base64 encoder that handles large payloads (like the runtime
 * bundle) without overflowing the call stack.
 *
 * @param {string} text
 * @returns {string}
 */
export function utf8ToBase64(text) {
  const bytes = new TextEncoder().encode(text);
  const chunkSize = 0x8000;
  let binary = '';
  for (let i = 0; i < bytes.length; i += chunkSize) {
    const slice = bytes.subarray(i, i + chunkSize);
    binary += String.fromCharCode(...slice);
  }
  return btoa(binary);
}

function walkAst(node, visit) {
  if (!node || typeof node !== 'object') return;
  visit(node);
  for (const key of Object.keys(node)) {
    if (key === 'loc' || key === 'range') continue;
    const child = node[key];
    if (!child || typeof child !== 'object') continue;
    if (Array.isArray(child)) {
      for (const item of child) {
        if (item && typeof item.type === 'string') walkAst(item, visit);
      }
    } else if (typeof child.type === 'string') {
      walkAst(child, visit);
    }
  }
}

/**
 * Rewrite `@e5x/runtime` module specifiers in compiled ES module code to a
 * concrete runtime module URL using Acorn AST traversal + MagicString.
 *
 * Handles static imports (`import ... from '@e5x/runtime'`, `import '@e5x/runtime'`),
 * re-exports (`export ... from '@e5x/runtime'`, `export * from '@e5x/runtime'`),
 * and dynamic `import('@e5x/runtime')`, while leaving strings, comments,
 * regexes, and template literals untouched.
 *
 * @param {string} code
 * @param {string} runtimeUrl
 * @returns {string}
 */
export function rewriteRuntimeImports(code, runtimeUrl) {
  const target = '@e5x/runtime';
  const quoted = JSON.stringify(runtimeUrl);

  let ast;
  try {
    ast = parse(code, {
      ecmaVersion: 'latest',
      sourceType: 'module',
      allowHashBang: true
    });
  } catch {
    return code;
  }

  const ms = new MagicString(code);
  let changed = false;

  const rewriteLiteral = (sourceNode) => {
    if (sourceNode && sourceNode.type === 'Literal' && sourceNode.value === target) {
      ms.overwrite(sourceNode.start, sourceNode.end, quoted);
      changed = true;
    }
  };

  walkAst(ast, (node) => {
    if (
      node.type === 'ImportDeclaration' ||
      node.type === 'ExportNamedDeclaration' ||
      node.type === 'ExportAllDeclaration'
    ) {
      rewriteLiteral(node.source);
    } else if (node.type === 'ImportExpression') {
      rewriteLiteral(node.source);
    }
  });

  return changed ? ms.toString() : code;
}

/**
 * Map a 1-indexed generated `(line, column)` from a V3 source map (such as
 * `transformWithMap().map`) back to the 1-indexed original editor line.
 *
 * @param {{ mappings?: string } | null | undefined} map
 * @param {number | null | undefined} generatedLine
 * @param {number | null} [generatedColumn]
 * @returns {number | null}
 */
export function mapGeneratedLineToSource(map, generatedLine, generatedColumn = null) {
  if (!map || typeof map.mappings !== 'string') return null;
  if (typeof generatedLine !== 'number' || !Number.isInteger(generatedLine) || generatedLine < 1) {
    return null;
  }

  const mappings = map.mappings;
  const targetLineIdx = generatedLine - 1;
  const targetColIdx =
    typeof generatedColumn === 'number' && Number.isInteger(generatedColumn) && generatedColumn >= 1
      ? generatedColumn - 1
      : null;

  let lineIdx = 0;
  let pos = 0;
  const len = mappings.length;

  let origLine = 0;
  let genCol = 0;
  let bestOrigLine = null;
  let firstOrigLine = null;

  const readVlq = () => {
    let result = 0;
    let shift = 0;
    while (pos < len) {
      const code = mappings.charCodeAt(pos++);
      const digit = code < 128 ? VLQ_LOOKUP[code] : -1;
      if (digit < 0) return null;
      result += (digit & 31) << shift;
      shift += 5;
      if ((digit & 32) === 0) {
        return (result & 1) === 1 ? -(result >> 1) : (result >> 1);
      }
    }
    return null;
  };

  while (pos < len && lineIdx <= targetLineIdx) {
    const ch = mappings.charCodeAt(pos);
    if (ch === 59) { // ';'
      if (lineIdx === targetLineIdx) break;
      lineIdx++;
      genCol = 0;
      pos++;
      continue;
    }
    if (ch === 44) { // ','
      pos++;
      continue;
    }

    const genColDelta = readVlq();
    if (genColDelta === null) break;
    genCol += genColDelta;

    if (pos < len && mappings.charCodeAt(pos) !== 44 && mappings.charCodeAt(pos) !== 59) {
      const srcDelta = readVlq();
      const origLineDelta = readVlq();
      const origColDelta = readVlq();
      if (srcDelta === null || origLineDelta === null || origColDelta === null) break;
      origLine += origLineDelta;
      // Optional 5th field (name index delta)
      if (pos < len && mappings.charCodeAt(pos) !== 44 && mappings.charCodeAt(pos) !== 59) {
        if (readVlq() === null) break;
      }

      if (lineIdx === targetLineIdx) {
        if (firstOrigLine === null) firstOrigLine = origLine;
        if (targetColIdx === null) {
          return origLine + 1;
        }
        if (genCol <= targetColIdx) {
          bestOrigLine = origLine;
        }
      }
    }
  }

  const resolved = bestOrigLine !== null ? bestOrigLine : firstOrigLine;
  return resolved !== null ? resolved + 1 : null;
}

/**
 * Validate an incoming `postMessage` payload from the sandbox iframe.
 * Returns the normalized payload if valid, or `null` if malformed/unmatched.
 *
 * @param {unknown} data
 * @param {number} expectedRunId
 * @returns {Record<string, any> | null}
 */
export function validateSandboxMessage(data, expectedRunId) {
  if (!data || typeof data !== 'object') return null;
  if (data.source !== MESSAGE_SOURCE) return null;
  if (typeof data.runId !== 'number' || data.runId !== expectedRunId) return null;
  if (typeof data.type !== 'string' || !VALID_MESSAGE_TYPES.has(data.type)) return null;

  if (data.type === 'console') {
    const level = VALID_CONSOLE_LEVELS.has(data.level) ? data.level : 'log';
    if (!Array.isArray(data.args)) return null;
    const args = data.args.filter((item) => item && typeof item === 'object' && typeof item.kind === 'string');
    return { type: 'console', level, args };
  }

  if (data.type === 'clear') {
    return { type: 'clear' };
  }

  if (data.type === 'runtime-error') {
    return {
      type: 'runtime-error',
      name: typeof data.name === 'string' && data.name ? data.name : 'Runtime Error',
      message: typeof data.message === 'string' && data.message ? data.message : 'Unknown error',
      stack: typeof data.stack === 'string' ? data.stack : '',
      line: typeof data.line === 'number' && Number.isInteger(data.line) && data.line > 0 ? data.line : null,
      column: typeof data.column === 'number' && Number.isInteger(data.column) && data.column > 0 ? data.column : null
    };
  }

  if (data.type === 'done') {
    return {
      type: 'done',
      durationMs: typeof data.durationMs === 'number' && Number.isFinite(data.durationMs) ? data.durationMs : 0,
      failed: Boolean(data.failed)
    };
  }

  return null;
}

/**
 * Return a concise remediation hint for common E5X runtime errors.
 *
 * @param {string} message
 * @returns {string | null}
 */
export function hintForRuntimeError(message) {
  if (!message) return null;
  const match = message.match(/\b([A-Za-z_$][\w$]*)\s+is not defined\b/);
  if (match && RUNTIME_SYMBOL_HINTS.has(match[1])) {
    return `Tip: add \`import { ${match[1]} } from '@e5x/runtime';\` at the top of your script.`;
  }
  return null;
}

/**
 * Build the isolated `srcdoc` HTML string for executing a compiled E5X module.
 *
 * All sandbox harness state (`post`, `reportedError`, flood counters, Blob URLs)
 * stays closure-private inside a single `<script type="module">` so user code
 * cannot tamper with message delivery or error tracking.
 *
 * @param {{
 *   compiledCode: string,
 *   runtimeEsmSource: string,
 *   runId: number,
 *   maxMessages?: number
 * }} options
 * @returns {string}
 */
export function buildSandboxSrcdoc({
  compiledCode,
  runtimeEsmSource,
  runId,
  maxMessages = DEFAULT_MAX_CONSOLE_MESSAGES
}) {
  let runtimeSentinel = '__E5X_RUNTIME_MODULE_URL__';
  while (compiledCode.includes(runtimeSentinel)) {
    runtimeSentinel += '_';
  }
  const preparedUserCode = rewriteRuntimeImports(compiledCode, runtimeSentinel);
  const runtimeB64 = utf8ToBase64(runtimeEsmSource);
  const userB64 = utf8ToBase64(preparedUserCode);
  const safeSource = JSON.stringify(MESSAGE_SOURCE);
  const safeRunId = Number(runId) || 0;
  const safeMaxMessages = Math.max(1, Math.floor(Number(maxMessages) || DEFAULT_MAX_CONSOLE_MESSAGES));

  return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
</head>
<body>
<script type="module">
const parentPostMessage = window.parent.postMessage.bind(window.parent);
const revokeUrl = URL.revokeObjectURL.bind(URL);
const MAX_MESSAGES = ${safeMaxMessages};
let reportedError = false;
let consoleCount = 0;
let truncatedNotified = false;
let runtimeUrl = '';
let userUrl = '';

function post(type, payload) {
  parentPostMessage(
    Object.assign({ source: ${safeSource}, runId: ${safeRunId}, type }, payload || {}),
    '*'
  );
}

function cleanupUrls() {
  if (userUrl) {
    revokeUrl(userUrl);
    userUrl = '';
  }
  if (runtimeUrl) {
    revokeUrl(runtimeUrl);
    runtimeUrl = '';
  }
}

window.addEventListener('pagehide', cleanupUrls);
window.addEventListener('unload', cleanupUrls);

window.addEventListener('error', (event) => {
  const err = event.error;
  reportedError = true;
  post('runtime-error', {
    name: (err && err.name) || 'Error',
    message: (err && err.message) || event.message || 'Uncaught error',
    stack: (err && err.stack) || '',
    line: event.lineno || null,
    column: event.colno || null
  });
});

window.addEventListener('unhandledrejection', (event) => {
  const reason = event.reason;
  reportedError = true;
  post('runtime-error', {
    name: (reason && reason.name) || 'Error',
    message: (reason && reason.message) || String(reason),
    stack: (reason && reason.stack) || ''
  });
});

function base64ToUtf8(b64) {
  const binary = atob(b64);
  const bytes = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i++) bytes[i] = binary.charCodeAt(i);
  return new TextDecoder().decode(bytes);
}

function safeCall(fn, fallback = '') {
  try {
    return fn();
  } catch (err) {
    return fallback || (err && err.message ? '[' + err.message + ']' : '[error]');
  }
}

const startedAt = performance.now();

try {
  const runtimeSrc = base64ToUtf8(${JSON.stringify(runtimeB64)});
  runtimeUrl = URL.createObjectURL(new Blob([runtimeSrc], { type: 'text/javascript' }));
  const { XML, XMLList, QName, Namespace } = await import(runtimeUrl);

  function formatXmlNode(val) {
    try {
      return val.toXMLString();
    } catch (err) {
      if (safeCall(() => val.hasComplexContent(), false)) {
        return safeCall(() => val.toString(), '');
      }
      const text = safeCall(() => val.toString(), null);
      if (text !== null) return text;
      return '[XML serialization failed: ' + ((err && err.message) || String(err)) + ']';
    }
  }

  function formatXmlList(val) {
    try {
      return val.toXMLString();
    } catch {
      const items = safeCall(() => val.toArray(), null);
      if (Array.isArray(items)) {
        return items.map((item) => formatXmlNode(item)).join('\\n');
      }
      return safeCall(() => val.toString(), '');
    }
  }

  function formatPlain(val, depth, seen) {
    if (val === null) return 'null';
    if (val === undefined) return 'undefined';
    if (typeof val === 'string') return JSON.stringify(val);
    if (typeof val === 'number') return Object.is(val, -0) ? '-0' : String(val);
    if (typeof val === 'bigint') return val.toString() + 'n';
    if (typeof val !== 'object') return String(val);
    if (val instanceof XML) return 'XML(' + formatXmlNode(val) + ')';
    if (val instanceof XMLList) return 'XMLList[' + safeCall(() => val.length(), 0) + '](' + formatXmlList(val) + ')';
    if (val instanceof QName) return 'QName(' + safeCall(() => val.toString(), '') + ')';
    if (val instanceof Namespace) return 'Namespace(' + JSON.stringify(val.prefix) + ', ' + JSON.stringify(val.uri) + ')';
    if (val instanceof Error) return (val.name || 'Error') + ': ' + (val.message || '');
    if (val instanceof Date) return Number.isNaN(val.getTime()) ? 'Invalid Date' : val.toISOString();
    if (val instanceof RegExp) return val.toString();
    if (depth > 4) return Array.isArray(val) ? '[...]' : '{...}';
    if (seen.has(val)) return '[Circular]';
    seen.add(val);
    try {
      if (Array.isArray(val)) {
        return '[' + val.map((item) => formatPlain(item, depth + 1, seen)).join(', ') + ']';
      }
      const entries = Object.keys(val).map(
        (key) => JSON.stringify(key) + ': ' + formatPlain(val[key], depth + 1, seen)
      );
      return '{ ' + entries.join(', ') + ' }';
    } finally {
      seen.delete(val);
    }
  }

  function serializeValue(val, depth = 0, seen = new WeakSet()) {
    if (val === null) return { kind: 'null', text: 'null' };
    if (val === undefined) return { kind: 'undefined', text: 'undefined' };
    const t = typeof val;
    if (t === 'string') return { kind: 'string', text: val };
    if (t === 'number') return { kind: 'number', text: Object.is(val, -0) ? '-0' : String(val) };
    if (t === 'boolean') return { kind: 'boolean', text: String(val) };
    if (t === 'bigint') return { kind: 'bigint', text: val.toString() + 'n' };
    if (t === 'symbol') return { kind: 'symbol', text: val.toString() };
    if (t === 'function') return { kind: 'function', text: '[Function' + (val.name ? ': ' + val.name : '') + ']' };

    if (val instanceof XML) {
      return {
        kind: 'xml',
        nodeKind: safeCall(() => val.nodeKind(), 'xml'),
        xml: formatXmlNode(val),
        text: safeCall(() => val.toString(), '')
      };
    }
    if (val instanceof XMLList) {
      return {
        kind: 'xmllist',
        length: safeCall(() => val.length(), 0),
        xml: formatXmlList(val),
        text: safeCall(() => val.toString(), '')
      };
    }
    if (val instanceof QName) {
      return {
        kind: 'qname',
        uri: val.uri,
        localName: val.localName,
        text: safeCall(() => val.toString(), '')
      };
    }
    if (val instanceof Namespace) {
      return {
        kind: 'namespace',
        prefix: val.prefix,
        uri: val.uri,
        text: safeCall(() => val.toString(), '')
      };
    }
    if (val instanceof Error) {
      return {
        kind: 'error',
        name: val.name || 'Error',
        message: val.message || String(val),
        stack: val.stack || ''
      };
    }
    if (val instanceof Date) {
      const text = Number.isNaN(val.getTime()) ? 'Invalid Date' : val.toISOString();
      return { kind: 'object', text };
    }
    if (val instanceof RegExp) return { kind: 'object', text: val.toString() };
    if (depth > 4) return { kind: 'object', text: Array.isArray(val) ? '[Array]' : '[Object]' };
    if (seen.has(val)) return { kind: 'object', text: '[Circular]' };
    try {
      return { kind: 'object', text: formatPlain(val, depth, seen) };
    } catch {
      return { kind: 'object', text: safeCall(() => String(val), '[Object]') };
    }
  }

  function emitConsole(level, args) {
    if (consoleCount >= MAX_MESSAGES) {
      if (!truncatedNotified) {
        truncatedNotified = true;
        post('console', {
          level: 'warn',
          args: [{ kind: 'string', text: 'Console output truncated after ' + MAX_MESSAGES + ' messages.' }]
        });
      }
      return;
    }
    consoleCount += 1;
    post('console', {
      level,
      args: Array.from(args).map((arg) => serializeValue(arg))
    });
  }

  console.log = (...args) => emitConsole('log', args);
  console.info = (...args) => emitConsole('info', args);
  console.warn = (...args) => emitConsole('warn', args);
  console.error = (...args) => emitConsole('error', args);
  console.clear = () => {
    consoleCount = 0;
    truncatedNotified = false;
    post('clear', {});
  };

  const userSrc = base64ToUtf8(${JSON.stringify(userB64)}).replaceAll(
    ${JSON.stringify(runtimeSentinel)},
    () => runtimeUrl
  );
  userUrl = URL.createObjectURL(new Blob([userSrc], { type: 'text/javascript' }));
  await import(userUrl);
  post('done', { durationMs: performance.now() - startedAt, failed: reportedError });
} catch (err) {
  reportedError = true;
  post('runtime-error', {
    name: (err && err.name) || 'Error',
    message: (err && err.message) || String(err),
    stack: (err && err.stack) || ''
  });
  post('done', { durationMs: performance.now() - startedAt, failed: true });
} finally {
  if (userUrl) {
    revokeUrl(userUrl);
    userUrl = '';
  }
}
</script>
</body>
</html>`;
}
