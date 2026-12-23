/**
 * Sandboxed iframe runner builder for E5X Fiddle.
 *
 * Receives already-lowered ES module JS from `@e5x/syntax` and builds an
 * isolated `srcdoc` HTML document that mounts `@e5x/runtime` and the user
 * module as in-sandbox Blob ES modules (avoiding `data:` import-map quirks in
 * opaque-origin `sandbox="allow-scripts"` iframes) and captures console output
 * and runtime errors via `postMessage`.
 */

export const MESSAGE_SOURCE = 'e5x-fiddle';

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

/**
 * Rewrite `@e5x/runtime` module specifiers in compiled ES module code to a
 * concrete runtime module URL.
 *
 * @param {string} code
 * @param {string} runtimeUrl
 * @returns {string}
 */
export function rewriteRuntimeImports(code, runtimeUrl) {
  const target = '@e5x/runtime';
  const quoted = JSON.stringify(runtimeUrl);
  const idStart = /[A-Za-z_$]/;
  const idPart = /[\w$]/;
  let out = '';
  let i = 0;
  let prev = '';
  let prevPrev = '';
  const len = code.length;

  const push = (tok, text) => {
    out += text;
    prevPrev = prev;
    prev = tok;
  };

  const skipTemplate = (start) => {
    let j = start + 1;
    while (j < len) {
      const ch = code[j];
      if (ch === '\\') {
        j += 2;
      } else if (ch === '`') {
        return j + 1;
      } else if (ch === '$' && code[j + 1] === '{') {
        let depth = 1;
        j += 2;
        while (j < len && depth > 0) {
          const c = code[j];
          if (c === '{') depth++;
          else if (c === '}') depth--;
          else if (c === '`') {
            j = skipTemplate(j);
            continue;
          } else if (c === '"' || c === "'") {
            const q = c;
            j++;
            while (j < len && code[j] !== q) j += code[j] === '\\' ? 2 : 1;
          }
          j++;
        }
      } else {
        j++;
      }
    }
    return len;
  };

  while (i < len) {
    const ch = code[i];
    if (/\s/.test(ch)) {
      out += ch;
      i++;
    } else if (ch === '/' && code[i + 1] === '/') {
      let j = code.indexOf('\n', i);
      if (j === -1) j = len;
      out += code.slice(i, j);
      i = j;
    } else if (ch === '/' && code[i + 1] === '*') {
      let j = code.indexOf('*/', i + 2);
      j = j === -1 ? len : j + 2;
      out += code.slice(i, j);
      i = j;
    } else if (ch === '"' || ch === "'") {
      let j = i + 1;
      while (j < len && code[j] !== ch && code[j] !== '\n') j += code[j] === '\\' ? 2 : 1;
      j = Math.min(j + 1, len);
      const literal = code.slice(i, j);
      const isTarget = literal.slice(1, -1) === target;
      const isImportSpecifier =
        prev === 'from' || prev === 'import' || (prev === '(' && prevPrev === 'import');
      out += isTarget && isImportSpecifier ? quoted : literal;
      push('string', '');
      i = j;
    } else if (ch === '`') {
      const j = skipTemplate(i);
      out += code.slice(i, j);
      push('template', '');
      i = j;
    } else if (idStart.test(ch)) {
      let j = i + 1;
      while (j < len && idPart.test(code[j])) j++;
      const word = code.slice(i, j);
      out += word;
      const isProperty = prev === '.';
      push(isProperty ? 'name' : word, '');
      i = j;
    } else if (/[0-9]/.test(ch)) {
      let j = i + 1;
      while (j < len && /[\w.]/.test(code[j])) j++;
      out += code.slice(i, j);
      push('number', '');
      i = j;
    } else if (
      ch === '/' &&
      !(prev === 'name' || prev === 'number' || prev === 'string' || prev === 'template' ||
        prev === ')' || prev === ']' || prev === '}' ||
        (/^[A-Za-z_$][\w$]*$/.test(prev) && !/^(return|typeof|case|in|of|delete|void|throw|new|else|do|yield|await)$/.test(prev)))
    ) {
      let j = i + 1;
      let inClass = false;
      while (j < len && code[j] !== '\n') {
        const c = code[j];
        if (c === '\\') j++;
        else if (c === '[') inClass = true;
        else if (c === ']') inClass = false;
        else if (c === '/' && !inClass) break;
        j++;
      }
      j++;
      while (j < len && idPart.test(code[j])) j++;
      out += code.slice(i, j);
      push('regex', '');
      i = j;
    } else {
      out += ch;
      push(ch, '');
      i++;
    }
  }
  return out;
}

/**
 * Compute how many leading lines `transform()` added when injecting an
 * `import { ... } from '@e5x/runtime';` statement so runtime error line
 * numbers can be adjusted back toward the original E5X source.
 *
 * @param {string} source
 * @param {string} compiled
 * @returns {number}
 */
export function computeInjectedLineOffset(source, compiled) {
  const sourceLines = source.split('\n').length;
  const compiledLines = compiled.split('\n').length;
  return compiledLines > sourceLines ? compiledLines - sourceLines : 0;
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
 * Format compact XML emitted by `XML.prototype.toString()` (the §10.1 subset
 * serialiser) using the active `XML.settings()` indentation when §10.2.1
 * `toXMLString()` cannot run (for example on unnamespaced elements or
 * unqualified attributes). Returns `xmlStr` unchanged if it is not balanced
 * XML markup.
 *
 * @param {string} xmlStr
 * @param {number} [indentStep=2]
 * @returns {string}
 */
export function prettyPrintXml(xmlStr, indentStep = 2) {
  if (!xmlStr || !xmlStr.includes('<')) return xmlStr;
  const step = Number.isInteger(indentStep) && indentStep > 0 ? indentStep : 0;

  const tokens = [];
  let i = 0;
  const len = xmlStr.length;

  while (i < len) {
    if (xmlStr[i] !== '<') {
      const next = xmlStr.indexOf('<', i);
      const end = next === -1 ? len : next;
      tokens.push({ type: 'text', raw: xmlStr.slice(i, end) });
      i = end;
      continue;
    }

    if (xmlStr.startsWith('<!--', i)) {
      const close = xmlStr.indexOf('-->', i + 4);
      if (close === -1) return xmlStr;
      tokens.push({ type: 'comment', raw: xmlStr.slice(i, close + 3) });
      i = close + 3;
      continue;
    }

    if (xmlStr.startsWith('<![CDATA[', i)) {
      const close = xmlStr.indexOf(']]>', i + 9);
      if (close === -1) return xmlStr;
      tokens.push({ type: 'cdata', raw: xmlStr.slice(i, close + 3) });
      i = close + 3;
      continue;
    }

    if (xmlStr.startsWith('<?', i)) {
      const close = xmlStr.indexOf('?>', i + 2);
      if (close === -1) return xmlStr;
      tokens.push({ type: 'pi', raw: xmlStr.slice(i, close + 2) });
      i = close + 2;
      continue;
    }

    if (xmlStr.startsWith('</', i)) {
      const close = xmlStr.indexOf('>', i + 2);
      if (close === -1) return xmlStr;
      const tagName = xmlStr.slice(i + 2, close).trim();
      if (!tagName) return xmlStr;
      tokens.push({ type: 'close', tagName, raw: xmlStr.slice(i, close + 1) });
      i = close + 1;
      continue;
    }

    // Opening or self-closing tag — scan while respecting quoted attributes
    let j = i + 1;
    let quote = null;
    while (j < len) {
      const ch = xmlStr[j];
      if (quote) {
        if (ch === quote) quote = null;
      } else if (ch === '"' || ch === "'") {
        quote = ch;
      } else if (ch === '>') {
        break;
      }
      j++;
    }
    if (j >= len) return xmlStr;

    const raw = xmlStr.slice(i, j + 1);
    const selfClosing = raw.endsWith('/>');
    const nameMatch = raw.match(/^<([^\s/>]+)/);
    if (!nameMatch) return xmlStr;
    tokens.push({
      type: selfClosing ? 'self' : 'open',
      tagName: nameMatch[1],
      raw
    });
    i = j + 1;
  }

  const roots = [];
  const stack = [];
  const append = (node) => {
    if (stack.length > 0) stack[stack.length - 1].children.push(node);
    else roots.push(node);
  };

  for (const tok of tokens) {
    if (tok.type === 'open') {
      const el = { type: 'element', tagName: tok.tagName, openRaw: tok.raw, closeRaw: '', selfClosing: false, children: [] };
      append(el);
      stack.push(el);
    } else if (tok.type === 'self') {
      append({ type: 'element', tagName: tok.tagName, openRaw: tok.raw, closeRaw: '', selfClosing: true, children: [] });
    } else if (tok.type === 'close') {
      if (stack.length === 0 || stack[stack.length - 1].tagName !== tok.tagName) {
        return xmlStr;
      }
      const el = stack.pop();
      el.closeRaw = tok.raw;
    } else {
      append(tok);
    }
  }

  if (stack.length !== 0) return xmlStr;

  const trimXmlWs = (s) => s.replace(/^[ \t\r\n]+|[ \t\r\n]+$/g, '');

  function render(node, depth) {
    const lead = ' '.repeat(depth * step);
    if (node.type === 'text') {
      return lead + trimXmlWs(node.raw);
    }
    if (node.type === 'comment' || node.type === 'pi' || node.type === 'cdata') {
      return lead + node.raw;
    }
    if (node.selfClosing) {
      return lead + node.openRaw;
    }
    if (node.children.length === 0) {
      return lead + node.openRaw.slice(0, -1) + '/>';
    }
    if (node.children.length === 1 && node.children[0].type === 'text') {
      return lead + node.openRaw + trimXmlWs(node.children[0].raw) + node.closeRaw;
    }
    const meaningful = node.children.filter(
      (child) => child.type !== 'text' || trimXmlWs(child.raw) !== ''
    );
    if (meaningful.length === 0) {
      return lead + node.openRaw.slice(0, -1) + '/>';
    }
    if (meaningful.length === 1 && meaningful[0].type === 'text') {
      return lead + node.openRaw + trimXmlWs(meaningful[0].raw) + node.closeRaw;
    }
    const body = meaningful.map((child) => render(child, depth + 1)).join('\n');
    return `${lead}${node.openRaw}\n${body}\n${lead}${node.closeRaw}`;
  }

  const topNodes = roots.filter((node) => node.type !== 'text' || trimXmlWs(node.raw) !== '');
  if (topNodes.length === 0) return xmlStr;
  return topNodes.map((node) => render(node, 0)).join('\n');
}

/**
 * Build the isolated `srcdoc` HTML string for executing a compiled E5X module.
 *
 * @param {{
 *   compiledCode: string,
 *   runtimeEsmSource: string,
 *   runId: number
 * }} options
 * @returns {string}
 */
export function buildSandboxSrcdoc({ compiledCode, runtimeEsmSource, runId }) {
  let runtimeSentinel = '__E5X_RUNTIME_MODULE_URL__';
  while (compiledCode.includes(runtimeSentinel)) {
    runtimeSentinel += '_';
  }
  const preparedUserCode = rewriteRuntimeImports(compiledCode, runtimeSentinel);
  const runtimeB64 = utf8ToBase64(runtimeEsmSource);
  const userB64 = utf8ToBase64(preparedUserCode);
  const safeSource = JSON.stringify(MESSAGE_SOURCE);
  const safeRunId = Number(runId) || 0;

  return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
</head>
<body>
<script>
window.__e5xPost = function (type, payload) {
  window.parent.postMessage(
    Object.assign({ source: ${safeSource}, runId: ${safeRunId}, type: type }, payload || {}),
    '*'
  );
};
window.addEventListener('error', function (event) {
  var err = event.error;
  window.__e5xReportedError = true;
  window.__e5xPost('runtime-error', {
    name: (err && err.name) || 'Error',
    message: (err && err.message) || event.message || 'Uncaught error',
    stack: (err && err.stack) || '',
    line: event.lineno || null
  });
});
window.addEventListener('unhandledrejection', function (event) {
  var reason = event.reason;
  window.__e5xReportedError = true;
  window.__e5xPost('runtime-error', {
    name: (reason && reason.name) || 'Error',
    message: (reason && reason.message) || String(reason),
    stack: (reason && reason.stack) || ''
  });
});
</script>
<script type="module">
const post = window.__e5xPost;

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
let runtimeUrl = '';
let userUrl = '';

try {
  const runtimeSrc = base64ToUtf8(${JSON.stringify(runtimeB64)});
  runtimeUrl = URL.createObjectURL(new Blob([runtimeSrc], { type: 'text/javascript' }));
  const { XML, XMLList, QName, Namespace } = await import(runtimeUrl);

  function readPrettyOptions() {
    const opts = safeCall(() => XML.settings(), null);
    return {
      prettyPrinting: Boolean(opts && opts.prettyPrinting),
      prettyIndent: opts && Number.isInteger(opts.prettyIndent) ? opts.prettyIndent : 2
    };
  }

  function formatXmlNode(val) {
    try {
      return { xml: val.toXMLString(), needsPretty: false, prettyIndent: 2 };
    } catch (err) {
      const opts = readPrettyOptions();
      if (safeCall(() => val.hasComplexContent(), false)) {
        return {
          xml: safeCall(() => val.toString(), ''),
          needsPretty: opts.prettyPrinting,
          prettyIndent: opts.prettyIndent
        };
      }
      const text = safeCall(() => val.toString(), null);
      if (text !== null) return { xml: text, needsPretty: false, prettyIndent: opts.prettyIndent };
      return {
        xml: '[XML serialization failed: ' + ((err && err.message) || String(err)) + ']',
        needsPretty: false,
        prettyIndent: opts.prettyIndent
      };
    }
  }

  function formatXmlList(val) {
    try {
      return { xml: val.toXMLString(), needsPretty: false, prettyIndent: 2 };
    } catch {
      const opts = readPrettyOptions();
      const items = safeCall(() => val.toArray(), null);
      if (Array.isArray(items)) {
        const parts = items.map((item) => formatXmlNode(item));
        const sep = opts.prettyPrinting ? '\\n' : '';
        return {
          xml: parts.map((part) => part.xml).join(sep),
          needsPretty: opts.prettyPrinting && parts.some((part) => part.needsPretty),
          prettyIndent: opts.prettyIndent
        };
      }
      return {
        xml: safeCall(() => val.toString(), ''),
        needsPretty: false,
        prettyIndent: opts.prettyIndent
      };
    }
  }

  function formatPlain(val, depth, seen) {
    if (val === null) return 'null';
    if (val === undefined) return 'undefined';
    if (typeof val === 'string') return JSON.stringify(val);
    if (typeof val !== 'object') return String(val);
    if (val instanceof XML) return 'XML(' + formatXmlNode(val).xml + ')';
    if (val instanceof XMLList) return 'XMLList[' + safeCall(() => val.length(), 0) + '](' + formatXmlList(val).xml + ')';
    if (val instanceof QName) return 'QName(' + safeCall(() => val.toString(), '') + ')';
    if (val instanceof Namespace) return 'Namespace(' + JSON.stringify(val.prefix) + ', ' + JSON.stringify(val.uri) + ')';
    if (depth > 4) return Array.isArray(val) ? '[...]' : '{...}';
    if (seen.has(val)) return '[Circular]';
    seen.add(val);
    if (Array.isArray(val)) {
      return '[' + val.map((item) => formatPlain(item, depth + 1, seen)).join(', ') + ']';
    }
    const entries = Object.keys(val).map(
      (key) => JSON.stringify(key) + ': ' + formatPlain(val[key], depth + 1, seen)
    );
    return '{ ' + entries.join(', ') + ' }';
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
      const formatted = formatXmlNode(val);
      return {
        kind: 'xml',
        nodeKind: safeCall(() => val.nodeKind(), 'xml'),
        xml: formatted.xml,
        needsPretty: formatted.needsPretty,
        prettyIndent: formatted.prettyIndent,
        text: safeCall(() => val.toString(), '')
      };
    }
    if (val instanceof XMLList) {
      const formatted = formatXmlList(val);
      return {
        kind: 'xmllist',
        length: safeCall(() => val.length(), 0),
        xml: formatted.xml,
        needsPretty: formatted.needsPretty,
        prettyIndent: formatted.prettyIndent,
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
    if (val instanceof Date) return { kind: 'object', text: val.toISOString() };
    if (val instanceof RegExp) return { kind: 'object', text: val.toString() };
    if (depth > 4) return { kind: 'object', text: Array.isArray(val) ? '[Array]' : '[Object]' };
    if (seen.has(val)) return { kind: 'object', text: '[Circular]' };
    try {
      return { kind: 'object', text: formatPlain(val, depth, seen) };
    } catch {
      return { kind: 'object', text: String(val) };
    }
  }

  function emitConsole(level, args) {
    post('console', {
      level,
      args: Array.from(args).map((arg) => serializeValue(arg))
    });
  }

  console.log = (...args) => emitConsole('log', args);
  console.info = (...args) => emitConsole('info', args);
  console.warn = (...args) => emitConsole('warn', args);
  console.error = (...args) => emitConsole('error', args);
  console.clear = () => post('clear', {});

  const userSrc = base64ToUtf8(${JSON.stringify(userB64)}).replaceAll(
    ${JSON.stringify(runtimeSentinel)},
    runtimeUrl
  );
  userUrl = URL.createObjectURL(new Blob([userSrc], { type: 'text/javascript' }));
  await import(userUrl);
  post('done', { durationMs: performance.now() - startedAt, failed: Boolean(window.__e5xReportedError) });
} catch (err) {
  window.__e5xReportedError = true;
  post('runtime-error', {
    name: (err && err.name) || 'Error',
    message: (err && err.message) || String(err),
    stack: (err && err.stack) || ''
  });
  post('done', { durationMs: performance.now() - startedAt, failed: true });
} finally {
  if (userUrl) URL.revokeObjectURL(userUrl);
  if (runtimeUrl) URL.revokeObjectURL(runtimeUrl);
}
</script>
</body>
</html>`;
}
