import test from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readdirSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

import { buildRuntimeEsmSource, RUNTIME_EXPORTS, repoRoot } from '../lib/runtime-bundle.mjs';
import {
  buildSandboxSrcdoc,
  hintForRuntimeError,
  mapGeneratedLineToSource,
  rewriteRuntimeImports,
  utf8ToBase64
} from '../src/runner.js';
import { encodeSourceToHash, decodeSourceFromHash } from '../src/share.js';
import { highlightE5x, highlightJs, highlightXml } from '../src/highlight.js';
import { PRESETS, SYNTAX_REFERENCE } from '../src/presets.js';
import { transform, transformWithMap } from '../../packages/syntax/src/transform.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const fiddleDir = path.resolve(__dirname, '..');

test('runtime ESM bundle exposes all public @e5x/runtime exports without Node-only imports', () => {
  const esm = buildRuntimeEsmSource();
  assert.ok(esm.length > 10_000, 'expected non-trivial runtime ESM bundle');
  assert.ok(!esm.includes("require('linkedom')"), 'browser bundle must not include linkedom');
  for (const name of RUNTIME_EXPORTS) {
    assert.ok(esm.includes(name), `missing export ${name}`);
  }
  assert.ok(esm.includes('export default _e5xApi;'));
});

test('sandbox srcdoc encodes runtime and user code safely for Blob ES module execution', () => {
  const runtimeEsm = 'export const xml = () => null;';
  const userCode = "import { xml } from '@e5x/runtime';\nconst s = '</script> — 茶';\nconsole.log(s);";
  const expectedPrepared = rewriteRuntimeImports(userCode, '__E5X_RUNTIME_MODULE_URL__');
  const html = buildSandboxSrcdoc({
    compiledCode: userCode,
    runtimeEsmSource: runtimeEsm,
    runId: 7
  });

  assert.ok(html.includes('runId: 7'));
  assert.ok(html.includes(utf8ToBase64(runtimeEsm)));
  assert.ok(html.includes(utf8ToBase64(expectedPrepared)));
  assert.ok(html.includes('URL.createObjectURL'));
  assert.ok(!html.includes('rewriteRuntimeImports('), 'sandbox must not call a minifiable host function name');
  assert.ok(!html.includes('window.__e5xPost'), 'sandbox must not expose mutable window.__e5xPost hook');
  assert.ok(!html.includes('window.__e5xReportedError'), 'sandbox must not expose mutable window.__e5xReportedError flag');
  // Ensure raw </script> from user code never appears unencoded in the HTML shell
  const scriptCloseMatches = html.match(/<\/script>/g) || [];
  assert.equal(scriptCloseMatches.length, 1, 'single closure-private module script tag');

  // Sentinel must avoid colliding with user source text
  const collidingCode = "import { xml } from '@e5x/runtime';\nconsole.log('__E5X_RUNTIME_MODULE_URL__');";
  const collidingHtml = buildSandboxSrcdoc({
    compiledCode: collidingCode,
    runtimeEsmSource: runtimeEsm,
    runId: 8
  });
  const expectedExtended = rewriteRuntimeImports(collidingCode, '__E5X_RUNTIME_MODULE_URL___');
  assert.ok(collidingHtml.includes(utf8ToBase64(expectedExtended)));
  assert.ok(collidingHtml.includes('"__E5X_RUNTIME_MODULE_URL___"'));

  const rewritten = rewriteRuntimeImports(
    "import { xml, QName } from '@e5x/runtime';\nconst m = await import(\"@e5x/runtime\");",
    'blob:null/1234'
  );
  assert.ok(rewritten.includes('from "blob:null/1234"'));
  assert.ok(rewritten.includes('import("blob:null/1234")'));

  const multiline = rewriteRuntimeImports(
    "import {\n  xml,\n  QName\n} from '@e5x/runtime';\nconsole.log(\"import { XML } from '@e5x/runtime'\");",
    'blob:null/1234'
  );
  assert.ok(multiline.includes('} from "blob:null/1234";'));
  assert.ok(multiline.includes("console.log(\"import { XML } from '@e5x/runtime'\");"));
});

test('runner helpers map generated lines via V3 source maps and provide missing-import hints', () => {
  const { map } = transformWithMap('const doc = <a/>;\nthrow new Error("x");\n', 'fiddle.e5x.js');
  // Line 1 is injected `import { xml } from '@e5x/runtime';`, line 2 is `const doc = ...`, line 3 is `throw ...`.
  assert.equal(mapGeneratedLineToSource(map, 2), 1);
  assert.equal(mapGeneratedLineToSource(map, 3), 2);

  const hint = hintForRuntimeError('QName is not defined');
  assert.ok(hint && hint.includes("import { QName } from '@e5x/runtime'"));
  assert.equal(hintForRuntimeError('fooBar is not defined'), null);
});

test('URL hash sharing round-trips ASCII, Unicode, and multiline E5X snippets', async () => {
  const samples = [
    '',
    'const x = <a/>;',
    PRESETS[0].code,
    PRESETS[PRESETS.length - 1].code,
    '// Unicode: 茶 → €51.75\nconst t = <tea>Assam</tea>;'
  ];

  for (const sample of samples) {
    const hash = await encodeSourceToHash(sample);
    assert.ok(hash.startsWith('#code=') || hash.startsWith('#raw='), `unexpected hash prefix: ${hash}`);
    const decoded = await decodeSourceFromHash(hash);
    assert.equal(decoded, sample);
  }

  assert.equal(await decodeSourceFromHash(''), null);
  assert.equal(await decodeSourceFromHash('#unknown=abc'), null);
  assert.equal(await decodeSourceFromHash('#code=!!!not-valid-base64!!!'), null);
});

test('E5X, JS, and XML highlighters escape HTML and classify key E4X tokens', () => {
  const e5x = `default xml namespace = 'urn:t';\nconst o = <order id="1">{name}</order>;\nfor each (const x in o..ns::item.(@inStock == 'yes' && price <= 25)) console.log(x.@*, null::a);`;
  const html = highlightE5x(e5x);
  assert.ok(!html.includes('<order'), 'raw XML tags must be HTML-escaped');
  assert.ok(html.includes('tok-e4x-keyword'), 'highlights default xml namespace / for each');
  assert.ok(html.includes('tok-xml-tag'), 'highlights XML tag names');
  assert.ok(html.includes('tok-xml-attr'), 'highlights XML attribute names');
  assert.ok(html.includes('tok-e4x-punct'), 'highlights E4X punctuators');
  assert.ok(html.includes('<span class="tok-e4x-punct">@</span>inStock'), 'highlights standalone @ inside filters');

  const jsHtml = highlightJs("import { xml } from '@e5x/runtime';\nconst n = 42;");
  assert.ok(jsHtml.includes('tok-keyword'));
  assert.ok(jsHtml.includes('tok-string'));
  assert.ok(jsHtml.includes('tok-number'));

  const xmlHtml = highlightXml('<order id="1"><item>Tea &amp; Cup</item></order>');
  assert.ok(!xmlHtml.includes('<order'), 'XML output tags must be HTML-escaped');
  assert.ok(xmlHtml.includes('tok-xml-tag'));
  assert.ok(xmlHtml.includes('tok-xml-attr'));
});

test('all fiddle presets compile via @e5x/syntax and execute cleanly under @e5x/runtime', async () => {
  assert.ok(PRESETS.length >= 5);
  assert.ok(SYNTAX_REFERENCE.length >= 4);

  const runtimeNode = await import('@e5x/runtime/node');
  const runtimeUrl = pathToFileURL(path.join(repoRoot, 'packages', 'runtime', 'src', 'index.mjs')).href;
  const origLog = console.log;
  const logs = [];
  console.log = (...args) => logs.push(args);

  try {
    for (const preset of PRESETS) {
      logs.length = 0;
      runtimeNode.XML.setSettings();
      runtimeNode.XML.setDefaultNamespace('');

      const compiled = transform(preset.code, `${preset.id}.e5x.js`)
        .replaceAll("'@e5x/runtime'", JSON.stringify(runtimeUrl))
        .replaceAll('"@e5x/runtime"', JSON.stringify(runtimeUrl));

      const dataUrl = `data:text/javascript;base64,${Buffer.from(compiled).toString('base64')}`;
      await import(dataUrl);
      assert.ok(logs.length > 0, `preset ${preset.id} should emit at least one console.log`);
      if (preset.id === 'quick-start') {
        assert.deepEqual(logs[0], ['Order ID:', 'ORD-42']);
        assert.deepEqual(logs[3], ['Item count:', 2]);
        const orderArg = logs[4][0];
        assert.ok(orderArg instanceof runtimeNode.XML, 'quick-start final log should be an XML value');
        const rendered = orderArg.toXMLString();
        assert.ok(rendered.includes('\n  <item>Assam Tea</item>\n'), `expected pretty-printed output, got:\n${rendered}`);
      } else if (preset.id === 'filters-descendants') {
        assert.equal(logs[1][1].length(), 2, 'in-stock <= 25 should match 2 products');
        assert.equal(logs[2][1].length(), 1, 'multi-tag non-discontinued should match Sencha only');
        assert.equal(logs[2][1].toString(), 'Sencha');
        assert.equal(logs[3][1].length(), 3, 'ceremonial or India should match 3 products');
        assert.deepEqual(logs[4], ['Section count:', 2]);
      } else if (preset.id === 'namespaces') {
        const byLabel = new Map(logs.map(([label, val]) => [label, val]));
        assert.equal(byLabel.get('Qualified child (.ns::):'), 'Courier');
        assert.equal(byLabel.get('Wildcard child (.*::):'), 'Courier');
        assert.equal(byLabel.get('Qualified descendants (..ns::):').length(), 2);
        assert.equal(byLabel.get('Wildcard descendants (..*::):').length(), 2);
        assert.equal(byLabel.get('Qualified attributes (.@ns::):').length(), 2);
        assert.equal(byLabel.get('Wildcard attributes (.@*::):').length(), 2);
        assert.equal(byLabel.get('Express note:'), 'Post');
        assert.equal(byLabel.get('Wildcard null::carrier:').uri, null);
        assert.equal(byLabel.get('Qualified via new QName():').toString(), '{urn:example:order}sku');
        assert.equal(byLabel.get('2-arg QName(qname, local):').toString(), '{urn:example:order}sku');
      } else if (preset.id === 'ubl-invoice') {
        assert.deepEqual(logs[0], ['Bulk items (qty >= 5):', 'Assam tea']);
        assert.deepEqual(logs[1], ['Converted PO-2026-014 → INV-2026-014 (51.75 EUR)']);
        assert.ok(logs[2][0] instanceof runtimeNode.XML, 'ubl-invoice final log should be an XML Invoice');
      }
    }
  } finally {
    console.log = origLog;
    runtimeNode.XML.setSettings();
    runtimeNode.XML.setDefaultNamespace('');
  }
});

test('fiddle transform lowers += of an XML literal via addXml and preserves attributes', async () => {
  const runtimeNode = await import('@e5x/runtime/node');
  const runtimeUrl = pathToFileURL(path.join(repoRoot, 'packages', 'runtime', 'src', 'index.mjs')).href;
  const origLog = console.log;
  const logs = [];
  console.log = (...args) => logs.push(args);

  try {
    runtimeNode.XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
    runtimeNode.XML.setDefaultNamespace('');
    const source = `
      default xml namespace = 'urn:example:catalog';
      let catalog = <catalog>
        <section><product><name>Darjeeling</name></product></section>
      </catalog>;
      catalog.product += <product a="b" />;
      console.log(catalog.toXMLString());
    `;
    const compiled = transform(source, 'plus-assign.e5x.js')
      .replaceAll("'@e5x/runtime'", JSON.stringify(runtimeUrl))
      .replaceAll('"@e5x/runtime"', JSON.stringify(runtimeUrl));
    assert.ok(compiled.includes('addXml('), 'compiled output should lower += to addXml()');
    const dataUrl = `data:text/javascript;base64,${Buffer.from(compiled).toString('base64')}`;
    await import(dataUrl);
    assert.equal(logs.length, 1);
    assert.ok(logs[0][0].includes('<product a="b"/>'), `expected <product a="b"/> in:\n${logs[0][0]}`);
  } finally {
    console.log = origLog;
    runtimeNode.XML.setSettings();
    runtimeNode.XML.setDefaultNamespace('');
  }
});

test('Vite builds the static fiddle site cleanly into fiddle/dist', () => {
  const viteBin = path.join(repoRoot, 'node_modules', 'vite', 'bin', 'vite.js');
  execFileSync(process.execPath, [viteBin, 'build', '--config', path.join(fiddleDir, 'vite.config.js')], {
    cwd: repoRoot,
    stdio: 'pipe'
  });
  assert.ok(existsSync(path.join(fiddleDir, 'dist', 'index.html')), 'fiddle/dist/index.html should exist');

  const assetsDir = path.join(fiddleDir, 'dist', 'assets');
  const jsAssets = readdirSync(assetsDir).filter((name) => name.endsWith('.js'));
  assert.ok(jsAssets.length > 0, 'fiddle/dist/assets should contain a JS bundle');
  for (const name of jsAssets) {
    const bundle = readFileSync(path.join(assetsDir, name), 'utf8');
    assert.ok(
      !bundle.includes('rewriteRuntimeImports('),
      `minified bundle ${name} must not reference unminified rewriteRuntimeImports() inside sandbox HTML`
    );
  }
});
