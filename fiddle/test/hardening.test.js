/**
 * Hardening, AST import rewriting, V3 source-map decoding, sandbox security,
 * serializer edge-case, decompression-limit, and highlighter tests for E5X Fiddle.
 */
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import path from 'node:path';
import { describe, it } from 'node:test';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';

import {
  DEFAULT_MAX_CONSOLE_MESSAGES,
  MESSAGE_SOURCE,
  buildSandboxSrcdoc,
  mapGeneratedLineToSource,
  rewriteRuntimeImports,
  validateSandboxMessage
} from '../src/runner.js';
import { decodeSourceFromHash, encodeSourceToHash } from '../src/share.js';
import { highlightE5x, highlightJs, highlightXml } from '../src/highlight.js';
import { transformWithMap } from '../../packages/syntax/src/transform.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const fiddleDir = path.resolve(__dirname, '..');

describe('AST-based rewriteRuntimeImports', () => {
  const URL = 'blob:null/runtime-url';

  it('rewrites all static, re-export, side-effect, and dynamic import forms', () => {
    const src = [
      "import '@e5x/runtime';",
      "import api from '@e5x/runtime';",
      "import { xml, QName as Q } from '@e5x/runtime';",
      "import * as e5x from '@e5x/runtime';",
      "export { XML } from '@e5x/runtime';",
      "export * from '@e5x/runtime';",
      "const dyn = await import('@e5x/runtime');",
      'void [api, xml, Q, e5x, dyn];'
    ].join('\n');

    const out = rewriteRuntimeImports(src, URL);
    assert.equal((out.match(/blob:null\/runtime-url/g) || []).length, 7);
    assert.ok(!out.includes("'@e5x/runtime'"));
  });

  it('does not rewrite strings, comments, regexes, templates, or other specifiers', () => {
    const src = [
      "import { xml } from '@e5x/runtime';",
      "import other from '@e5x/other';",
      "const s1 = \"import { XML } from '@e5x/runtime'\";",
      'const s2 = `from "@e5x/runtime" ${1}`;',
      "// import { xml } from '@e5x/runtime'",
      "/* import('@e5x/runtime') */",
      'const re = /@e5x\\/runtime/;',
      "const obj = { from: '@e5x/runtime', import: '@e5x/runtime' };",
      'void [xml, other, s1, s2, re, obj];'
    ].join('\n');

    const out = rewriteRuntimeImports(src, URL);
    assert.equal((out.match(/blob:null\/runtime-url/g) || []).length, 1);
    assert.ok(out.includes("import other from '@e5x/other';"));
    assert.ok(out.includes("const s1 = \"import { XML } from '@e5x/runtime'\";"));
    assert.ok(out.includes('const s2 = `from "@e5x/runtime" ${1}`;'));
    assert.ok(out.includes("// import { xml } from '@e5x/runtime'"));
    assert.ok(out.includes("/* import('@e5x/runtime') */"));
    assert.ok(out.includes("const obj = { from: '@e5x/runtime', import: '@e5x/runtime' };"));
  });

  it('returns input unchanged if code is not syntactically valid JS', () => {
    const broken = "import { from '@e5x/runtime'";
    assert.equal(rewriteRuntimeImports(broken, URL), broken);
  });
});

describe('V3 source-map line mapping (mapGeneratedLineToSource)', () => {
  it('maps lines accurately across injected imports, multiline XML, default namespace, and for each', () => {
    const source = [
      "default xml namespace = 'urn:demo';", // line 1
      'function build() {',                  // line 2
      "  default xml namespace = 'urn:in';", // line 3
      '  const doc = <order>',               // line 4
      '    <item>Tea</item>',                // line 5
      '  </order>;',                         // line 6
      '  for each (const n in doc) {',       // line 7
      '    throw new Error(n.localName());', // line 8
      '  }',                                 // line 9
      '}',                                   // line 10
      'build();'                             // line 11
    ].join('\n');

    const { code, map } = transformWithMap(source, 'fiddle.e5x.js');
    const genLines = code.split('\n');
    const throwLine = genLines.findIndex((line) => line.includes('throw new Error')) + 1;
    const callLine = genLines.findIndex((line) => line.trim() === 'build();') + 1;

    assert.ok(throwLine > 8, `expected injected import to shift throw line past 8, got ${throwLine}`);
    assert.equal(mapGeneratedLineToSource(map, throwLine), 8);
    assert.equal(mapGeneratedLineToSource(map, callLine), 11);
  });

  it('handles null, invalid, and out-of-range inputs safely', () => {
    assert.equal(mapGeneratedLineToSource(null, 1), null);
    assert.equal(mapGeneratedLineToSource({}, 1), null);
    assert.equal(mapGeneratedLineToSource({ mappings: 'AAAA' }, 0), null);
    assert.equal(mapGeneratedLineToSource({ mappings: 'AAAA' }, -3), null);
    assert.equal(mapGeneratedLineToSource({ mappings: 'AAAA' }, 99), null);
    assert.equal(mapGeneratedLineToSource({ mappings: 'AAAA' }, 1, 1), 1);
  });
});

describe('validateSandboxMessage', () => {
  it('accepts valid payloads for matching runId and rejects malformed or foreign ones', () => {
    assert.deepEqual(
      validateSandboxMessage(
        { source: MESSAGE_SOURCE, runId: 3, type: 'console', level: 'warn', args: [{ kind: 'string', text: 'hi' }] },
        3
      ),
      { type: 'console', level: 'warn', args: [{ kind: 'string', text: 'hi' }] }
    );
    assert.deepEqual(
      validateSandboxMessage({ source: MESSAGE_SOURCE, runId: 3, type: 'clear' }, 3),
      { type: 'clear' }
    );
    assert.deepEqual(
      validateSandboxMessage(
        { source: MESSAGE_SOURCE, runId: 3, type: 'runtime-error', name: 'TypeError', message: 'bad', line: 4, column: 2 },
        3
      ),
      { type: 'runtime-error', name: 'TypeError', message: 'bad', stack: '', line: 4, column: 2 }
    );
    assert.deepEqual(
      validateSandboxMessage({ source: MESSAGE_SOURCE, runId: 3, type: 'done', durationMs: 12.5, failed: false }, 3),
      { type: 'done', durationMs: 12.5, failed: false }
    );

    // Reject foreign / stale / malformed payloads
    assert.equal(validateSandboxMessage(null, 3), null);
    assert.equal(validateSandboxMessage('string', 3), null);
    assert.equal(validateSandboxMessage({ source: 'other', runId: 3, type: 'clear' }, 3), null);
    assert.equal(validateSandboxMessage({ source: MESSAGE_SOURCE, runId: 2, type: 'clear' }, 3), null);
    assert.equal(validateSandboxMessage({ source: MESSAGE_SOURCE, runId: 3, type: 'eval' }, 3), null);
    assert.equal(validateSandboxMessage({ source: MESSAGE_SOURCE, runId: 3, type: 'console', args: 'not-array' }, 3), null);

    // Unknown console level falls back safely to 'log'; malformed arg items are stripped
    assert.deepEqual(
      validateSandboxMessage(
        { source: MESSAGE_SOURCE, runId: 3, type: 'console', level: 'evil', args: [null, 42, { kind: 'number', text: '1' }] },
        3
      ),
      { type: 'console', level: 'log', args: [{ kind: 'number', text: '1' }] }
    );
  });
});

describe('sandbox srcdoc security, flood cap, URL lifecycle, and serializer edge cases', () => {
  it('enforces flood cap and defers runtimeUrl revocation to pagehide/unload', () => {
    const html = buildSandboxSrcdoc({
      compiledCode: 'console.log(1);',
      runtimeEsmSource: 'export const XML = class {};',
      runId: 1,
      maxMessages: 25
    });

    assert.ok(html.includes('const MAX_MESSAGES = 25;'));
    assert.ok(html.includes("window.addEventListener('pagehide', cleanupUrls);"));
    assert.ok(html.includes('Console output truncated after'));
    assert.ok(!html.includes('window.__e5xPost'));
    assert.ok(!html.includes('window.__e5xReportedError'));

    // Default flood cap is applied when maxMessages is omitted
    const defaultHtml = buildSandboxSrcdoc({
      compiledCode: 'console.log(1);',
      runtimeEsmSource: 'export const XML = class {};',
      runId: 2
    });
    assert.ok(defaultHtml.includes(`const MAX_MESSAGES = ${DEFAULT_MAX_CONSOLE_MESSAGES};`));
  });

  it('serializes DAGs, circular objects, null-prototype objects, Invalid Date, -0, BigInt, Symbol, and Error', () => {
    const html = buildSandboxSrcdoc({
      compiledCode: '',
      runtimeEsmSource: '',
      runId: 1
    });
    const safeStart = html.indexOf('function safeCall(');
    const safeEnd = html.indexOf('const startedAt =');
    const serStart = html.indexOf('function formatXmlNode(');
    const serEnd = html.indexOf('function emitConsole(');
    assert.ok(safeStart > 0 && safeEnd > safeStart && serStart > 0 && serEnd > serStart);

    const snippet = `(() => {
      class XML {}
      class XMLList {}
      class QName {}
      class Namespace {}
      ${html.slice(safeStart, safeEnd)}
      ${html.slice(serStart, serEnd)}
      return { serializeValue, formatPlain };
    })()`;
    const { serializeValue } = vm.runInThisContext(snippet);

    // Shared DAG reference must NOT be mislabeled as [Circular]
    const shared = { x: 1 };
    const dag = { a: shared, b: shared };
    assert.equal(serializeValue(dag).text, '{ "a": { "x": 1 }, "b": { "x": 1 } }');

    // True cycle must be labeled [Circular]
    const cyclic = { name: 'self' };
    cyclic.self = cyclic;
    assert.equal(serializeValue(cyclic).text, '{ "name": "self", "self": [Circular] }');

    // Null-prototype object
    const nullProto = Object.assign(Object.create(null), { k: 'v' });
    assert.equal(serializeValue(nullProto).text, '{ "k": "v" }');

    // Invalid Date, valid Date, RegExp, Error (top-level and nested)
    assert.deepEqual(serializeValue(new Date(NaN)), { kind: 'object', text: 'Invalid Date' });
    assert.deepEqual(serializeValue(new Date('2026-01-02T03:04:05.000Z')), {
      kind: 'object',
      text: '2026-01-02T03:04:05.000Z'
    });
    assert.deepEqual(serializeValue(/foo/gi), { kind: 'object', text: '/foo/gi' });
    const errRes = serializeValue(new TypeError('boom'));
    assert.equal(errRes.kind, 'error');
    assert.equal(errRes.name, 'TypeError');
    assert.equal(errRes.message, 'boom');

    // Nested Date / RegExp / Error / -0 / BigInt inside an object
    const nested = { d: new Date(NaN), r: /ab/, e: new RangeError('oob'), z: -0, b: 12n };
    assert.equal(
      serializeValue(nested).text,
      '{ "d": Invalid Date, "r": /ab/, "e": RangeError: oob, "z": -0, "b": 12n }'
    );

    // Primitives
    assert.deepEqual(serializeValue(-0), { kind: 'number', text: '-0' });
    assert.deepEqual(serializeValue(99n), { kind: 'bigint', text: '99n' });
    assert.deepEqual(serializeValue(Symbol('s')), { kind: 'symbol', text: 'Symbol(s)' });
  });
});

describe('share.js decompression limit', () => {
  it('rejects compressed payloads that inflate beyond 512 KB', async () => {
    const oversized = 'A'.repeat(600 * 1024);
    const hash = await encodeSourceToHash(oversized);
    assert.ok(hash.startsWith('#code='), 'repetitive 600 KB payload should compress to #code=');
    const decoded = await decodeSourceFromHash(hash);
    assert.equal(decoded, null, 'payload inflating beyond 512 KB must be rejected');
  });
});

describe('highlight.js edge cases', () => {
  it('handles comments, CDATA, PIs, nested holes, templates, and regex vs division safely', () => {
    const sample = [
      'const doc = <root><!-- <tag> -->',
      '  <![CDATA[a < b & c]]>',
      '  <?pi attr="1"?>',
      '  <val>{a / b + /re/.source + `tpl ${1}`}</val>',
      '</root>;'
    ].join('\n');

    const html = highlightE5x(sample);
    assert.ok(!html.includes('<root>'), 'raw XML tags must be escaped');
    assert.ok(!html.includes('<tag>'), 'XML comment contents must be escaped');
    assert.ok(html.includes('&lt;![CDATA[a &lt; b &amp; c]]&gt;'));
    assert.ok(html.includes('&lt;?pi attr="1"?&gt;'));
    assert.ok(html.includes('tok-comment'));
    assert.ok(html.includes('tok-string'));

    const js = highlightJs('const s = "a & b"; const x = 10 / 2; /* note */');
    assert.ok(js.includes('tok-keyword'));
    assert.ok(js.includes('tok-string'));
    assert.ok(js.includes('&amp;'));
    assert.ok(js.includes('tok-number'));
    assert.ok(js.includes('tok-comment'));

    const xml = highlightXml('<a k="1 &amp; 2"><!-- c --><![CDATA[x]]></a>');
    assert.ok(!xml.includes('<a '), 'XML must be escaped');
    assert.ok(xml.includes('tok-comment'));
  });
});

describe('offline-first HTML, CSS, and modern Web APIs', () => {
  it('has no external font CDN links, no deprecated execCommand/navigator.platform, and no dead .log-null', () => {
    const html = readFileSync(path.join(fiddleDir, 'index.html'), 'utf8');
    assert.ok(!html.includes('fonts.googleapis.com'), 'index.html must not load external Google Fonts');
    assert.ok(!html.includes('fonts.gstatic.com'), 'index.html must not preconnect to gstatic');
    assert.ok(html.includes('id="stop-btn"'), 'index.html should include Stop button');

    const mainSrc = readFileSync(path.join(fiddleDir, 'src', 'main.js'), 'utf8');
    const editorSrc = readFileSync(path.join(fiddleDir, 'src', 'editor.js'), 'utf8');
    assert.ok(!mainSrc.includes('navigator.platform'), 'main.js must not use deprecated navigator.platform');
    assert.ok(!editorSrc.includes('execCommand'), 'editor.js must not use deprecated document.execCommand');

    const css = readFileSync(path.join(fiddleDir, 'src', 'styles.css'), 'utf8');
    assert.ok(!css.includes('.log-null'), 'styles.css must not keep dead .log-null selector');
    assert.ok(!css.includes('#ffffff'), 'styles.css must use theme CSS variables instead of hardcoded #ffffff');
  });
});
