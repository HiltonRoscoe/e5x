/**
 * Unit and integration tests for @e5x/syntax entry points (index.js, loader.js,
 * vite.js), qualified property access rejection, and single-evaluation += LHS.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import { describe, it } from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';

import { transform, transformWithMap, e5x } from '../src/index.js';
import { load } from '../src/loader.js';
import { e5x as e5xDirect } from '../src/vite.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.resolve(here, '..', '..', '..');

function makeTempDir(prefix) {
  const dir = mkdtempSync(path.join(tmpdir(), prefix));
  symlinkSync(path.join(repo, 'node_modules'), path.join(dir, 'node_modules'), 'dir');
  return dir;
}

describe('@e5x/syntax index exports', () => {
  it('re-exports transform, transformWithMap, and e5x', () => {
    assert.strictEqual(typeof transform, 'function');
    assert.strictEqual(typeof transformWithMap, 'function');
    assert.strictEqual(typeof e5x, 'function');
    assert.strictEqual(e5x, e5xDirect);

    const out = transform('const doc = <ok/>;');
    assert.match(out, /xml`<ok\/>`/);

    const { code, map } = transformWithMap('const doc = <ok/>;', 'sample.e5x.js');
    assert.strictEqual(code, out);
    assert.strictEqual(map.version, 3);
    assert.deepStrictEqual(map.sources, ['sample.e5x.js']);
  });
});

describe('@e5x/syntax Vite plugin', () => {
  it('configures plugin metadata and ignores non-.e5x.js modules', () => {
    const plugin = e5x();
    assert.strictEqual(plugin.name, '@e5x/syntax');
    assert.strictEqual(plugin.enforce, 'pre');
    assert.strictEqual(plugin.transform('const x = 1;', '/app/main.js'), null);
    assert.strictEqual(plugin.transform('const x = 1;', '/app/main.ts'), null);
    assert.strictEqual(plugin.transform('body {}', '/app/styles.css'), null);
    assert.strictEqual(plugin.transform('const x = 1;', '/app/file.e5x.jsx'), null);
  });

  it('transforms .e5x.js files with and without query strings and returns a source map', () => {
    const plugin = e5x();
    const res1 = plugin.transform('const el = <item id="1"/>;', '/app/view.e5x.js');
    assert.ok(res1);
    assert.match(res1.code, /xml`<item id="1"\/>`/);
    assert.strictEqual(res1.map.version, 3);
    assert.deepStrictEqual(res1.map.sources, ['/app/view.e5x.js']);

    const res2 = plugin.transform('const el = <item/>;', '/app/view.e5x.js?import&t=12345');
    assert.ok(res2);
    assert.match(res2.code, /xml`<item\/>`/);
    assert.deepStrictEqual(res2.map.sources, ['/app/view.e5x.js']);
  });
});

describe('@e5x/syntax Node loader', () => {
  it('delegates non-.e5x.js and non-file URLs to nextLoad', async () => {
    const calls = [];
    const nextLoad = async (url, context) => {
      calls.push({ url, context });
      return { format: 'module', source: 'export const x = 1;' };
    };

    const r1 = await load('file:///tmp/plain.js', { format: null }, nextLoad);
    assert.strictEqual(r1.source, 'export const x = 1;');

    const r2 = await load('node:fs', { format: null }, nextLoad);
    assert.strictEqual(r2.source, 'export const x = 1;');

    const r3 = await load('data:text/javascript,export default 1', {}, nextLoad);
    assert.strictEqual(r3.source, 'export const x = 1;');

    assert.strictEqual(calls.length, 3);
  });

  it('transforms .e5x.js files and appends a valid inline V3 base64 source map', async () => {
    const dir = makeTempDir('e5x-loader-');
    const file = path.join(dir, 'sample.e5x.js');
    writeFileSync(file, 'const doc = <order><item>Tea</item></order>;\nexport default doc;\n');
    try {
      let nextCalled = false;
      const result = await load(pathToFileURL(file).href, {}, async () => {
        nextCalled = true;
        return {};
      });
      assert.strictEqual(nextCalled, false);
      assert.strictEqual(result.format, 'module');
      assert.strictEqual(result.shortCircuit, true);
      assert.match(result.source, /xml`<order><item>Tea<\/item><\/order>`/);

      const match = result.source.match(/\/\/# sourceMappingURL=data:application\/json;charset=utf-8;base64,([A-Za-z0-9+/=]+)/);
      assert.ok(match, 'expected inline base64 sourceMappingURL');
      const map = JSON.parse(Buffer.from(match[1], 'base64').toString('utf8'));
      assert.strictEqual(map.version, 3);
      assert.deepStrictEqual(map.sources, [file]);
      assert.ok(typeof map.mappings === 'string' && map.mappings.length > 0);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  it('maps runtime stack frames back to the original .e5x.js line under --enable-source-maps', () => {
    const dir = makeTempDir('e5x-sourcemap-');
    const file = path.join(dir, 'boom.e5x.js');
    writeFileSync(file, [
      "import '@e5x/runtime/node';",
      'const doc = <order>',
      '  <item>Tea</item>',
      '</order>;',
      'function failHere() {',
      "  throw new Error('mapped boom');",
      '}',
      'void doc;',
      'failHere();',
      ''
    ].join('\n'));
    try {
      const run = spawnSync(process.execPath, [
        '--enable-source-maps',
        '--import',
        './packages/syntax/src/register.js',
        file
      ], { encoding: 'utf8', cwd: repo });
      assert.notStrictEqual(run.status, 0);
      // Line 6 in boom.e5x.js is `throw new Error('mapped boom');`
      // (after import injection, generated code shifts by 1 line to line 7,
      // so seeing :6 proves the inline source map was applied by Node).
      assert.match(run.stderr, /boom\.e5x\.js:6:/);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
});

describe('@e5x/syntax qualified property access (§11.2.1 / §11.1.2)', () => {
  it('lowers unparenthesized .ns::name and .*::name to .child(new QName(...))', () => {
    assert.match(transform('const x = obj.ns::item;'), /obj\.child\(new QName\(ns, "item"\)\)/);
    assert.match(transform('const x = obj.ns::*;'), /obj\.child\(new QName\(ns, "\*"\)\)/);
    assert.match(transform('const x = a.b.ns::item;'), /a\.b\.child\(new QName\(ns, "item"\)\)/);
    assert.match(transform('const x = (obj).ns::item;'), /\(obj\)\.child\(new QName\(ns, "item"\)\)/);
    assert.match(transform('const x = obj.*::item;'), /obj\.child\(new QName\(null, "item"\)\)/);
    assert.match(transform('const x = obj.*::*;'), /obj\.child\(new QName\(null, "\*"\)\)/);
  });

  it('still allows parenthesized (obj.ns)::item and computed obj[k]::item as QName expressions', () => {
    const paren = transform('const q = (obj.ns)::item;');
    assert.match(paren, /new QName\(\(obj\.ns\), "item"\)/);

    const computed = transform('const q = obj[k]::item;');
    assert.match(computed, /new QName\(obj\[k\], "item"\)/);
  });
});

describe('@e5x/syntax single-evaluation += LHS', () => {
  it('evaluates side-effecting base and computed key expressions exactly once at runtime', () => {
    const dir = makeTempDir('e5x-plusassign-sideeffect-');
    const file = path.join(dir, 'sideeffect.e5x.js');
    writeFileSync(file, [
      "import '@e5x/runtime/node';",
      "import { XML } from '@e5x/runtime';",
      'XML.setSettings({ prettyPrinting: false });',
      'const holders = [<box><item>A</item></box>, <box><item>B</item></box>];',
      'let objCalls = 0;',
      'function getBox() {',
      '  objCalls++;',
      '  return holders[0];',
      '}',
      'const res1 = (getBox().item += <item>C</item>);',
      '',
      'let idx = 0;',
      'const arr = [<a/>, <b/>];',
      'const res2 = (arr[idx++] += <c/>);',
      '',
      'let keyCalls = 0;',
      'function nextKey() {',
      '  keyCalls++;',
      '  return 1;',
      '}',
      'let arrCalls = 0;',
      'function getArr() {',
      '  arrCalls++;',
      '  return arr;',
      '}',
      'getArr()[nextKey()] += (<><d/><e/></>);',
      '',
      'let pickCalls = 0;',
      'function pick() { pickCalls++; return holders[1]; }',
      '(null || pick()).item += <item>Z</item>;',
      '',
      'console.log(JSON.stringify({',
      '  objCalls,',
      '  idx,',
      '  keyCalls,',
      '  arrCalls,',
      '  pickCalls,',
      '  box0: holders[0].toXMLString(),',
      '  box1: holders[1].toXMLString(),',
      '  res1Len: res1.length(),',
      '  res2: res2.toXMLString(),',
      '  arr0: arr[0].toXMLString(),',
      '  arr1: arr[1].toXMLString()',
      '}));',
      ''
    ].join('\n'));
    try {
      const run = spawnSync(process.execPath, [
        '--import',
        './packages/syntax/src/register.js',
        file
      ], { encoding: 'utf8', cwd: repo });
      assert.strictEqual(run.status, 0, run.stderr || run.stdout);
      const out = JSON.parse(run.stdout);
      assert.strictEqual(out.objCalls, 1);
      assert.strictEqual(out.idx, 1);
      assert.strictEqual(out.keyCalls, 1);
      assert.strictEqual(out.arrCalls, 1);
      assert.strictEqual(out.pickCalls, 1);
      assert.strictEqual(out.box0, '<box><item>A</item><item>C</item></box>');
      assert.strictEqual(out.box1, '<box><item>B</item><item>Z</item></box>');
      assert.strictEqual(out.res1Len, 2);
      assert.strictEqual(out.res2, '<a/><c/>');
      assert.strictEqual(out.arr0, '<a/><c/>');
      assert.strictEqual(out.arr1, '<b/><d/><e/>');
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
});
