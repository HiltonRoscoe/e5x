/**
 * A/B performance benchmark comparing:
 *   A: handwritten DOM runtime (`packages/runtime`)
 *   B: compiled Dafny oracle (`oracle/e4x-core.js`)
 *
 * Measures bundle sizes (raw & gzip), cold `require()` startup times and heap
 * deltas, JS<->Dafny string marshalling overhead, pure leaf functions, parsing,
 * querying/filtering, serialisation, heap mutations, and an end-to-end pipeline.
 *
 * Usage:
 *   npm run bench:ab
 *   node ./scripts/bench-dafny-vs-runtime.mjs --quick
 */

import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createRequire } from 'node:module';
import { fileURLToPath } from 'node:url';
import { performance } from 'node:perf_hooks';

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const require = createRequire(import.meta.url);
const quick = process.argv.includes('--quick');

const BigNumber = require('bignumber.js');
const { parseHTML } = require('linkedom');
const oracle = require(path.join(repoRoot, 'oracle/e4x-core.js'));
const h = require(path.join(repoRoot, 'oracle/test/helpers.js'));
const { XML } = require(path.join(repoRoot, 'packages/runtime/src/node.js'));
const { isNCName } = require(path.join(repoRoot, 'packages/runtime/src/xmlname.js'));
const { escapeElementValue, toXMLStringSpec } = require(path.join(repoRoot, 'packages/runtime/src/specstring.js'));
const { parsePropertyKey } = require(path.join(repoRoot, 'packages/runtime/src/XML.js'));
const { xmlNodeFromString } = require(path.join(repoRoot, 'packages/runtime/src/fromString.js'));

const {
  _dafny, E4XTypes, E4XSettings, E4XXmlNames, E4XSerialise,
  E4XToXml, E4XCore, E4XInternal, E4XAccessors, E4XScope,
  E4XHeap, E4XHeapMut, E4XConvert
} = oracle;

const ds = s => _dafny.Seq.UnicodeFromString(s);
const bn = n => new BigNumber(n);
const some = v => E4XTypes.Option.create_Some(v);

function median(arr) {
  const s = [...arr].sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return s.length % 2 ? s[mid] : (s[mid - 1] + s[mid]) / 2;
}

function p95(arr) {
  const s = [...arr].sort((a, b) => a - b);
  return s[Math.min(s.length - 1, Math.floor(s.length * 0.95))];
}

function bench(fn, { warmupMs = quick ? 25 : 60, targetSampleMs = quick ? 15 : 35, samples = quick ? 5 : 7 } = {}) {
  const p0 = performance.now();
  let sink = fn();
  const probeMs = performance.now() - p0;

  if (probeMs >= 400) {
    const perOp = [];
    const n = quick ? 2 : 3;
    for (let s = 0; s < n; s++) {
      const t0 = performance.now();
      sink = fn();
      perOp.push(performance.now() - t0);
    }
    if (sink === Symbol('never')) console.log(sink);
    return { medianMs: median(perOp), minMs: Math.min(...perOp), p95Ms: p95(perOp), itersPerSample: 1 };
  }

  const wEnd = performance.now() + warmupMs;
  let wCount = 0;
  while (performance.now() < wEnd && wCount < 50000) {
    sink = fn();
    wCount++;
  }

  let iters = probeMs > 0 ? Math.max(1, Math.min(200000, Math.floor(targetSampleMs / probeMs))) : 1;
  if (iters === 1 && probeMs < targetSampleMs) {
    while (true) {
      const t0 = performance.now();
      for (let i = 0; i < iters; i++) sink = fn();
      const dt = performance.now() - t0;
      if (dt >= targetSampleMs || iters >= 200000) break;
      iters = Math.min(200000, iters * 4);
    }
  }

  const sampleCount = probeMs >= 50 ? Math.min(samples, 5) : samples;
  const perOp = [];
  for (let s = 0; s < sampleCount; s++) {
    const t0 = performance.now();
    for (let i = 0; i < iters; i++) sink = fn();
    const dt = performance.now() - t0;
    perOp.push(dt / iters);
  }
  if (sink === Symbol('never')) console.log(sink);
  return { medianMs: median(perOp), minMs: Math.min(...perOp), p95Ms: p95(perOp), itersPerSample: iters };
}

function measureSizes() {
  const rtDir = path.join(repoRoot, 'packages/runtime/src');
  const rtFiles = fs.readdirSync(rtDir).filter(f => f.endsWith('.js')).sort();
  const rtBufs = rtFiles.map(f => fs.readFileSync(path.join(rtDir, f)));
  const rtRaw = rtBufs.reduce((a, b) => a + b.length, 0);
  const rtGzip = zlib.gzipSync(Buffer.concat(rtBufs)).length;

  const oracleBuf = fs.readFileSync(path.join(repoRoot, 'oracle/e4x-core.js'));
  const bnBuf = fs.readFileSync(require.resolve('bignumber.js'));

  return {
    runtimeJs: { raw: rtRaw, gzip: rtGzip, files: rtFiles.length },
    dafnyOracle: { raw: oracleBuf.length, gzip: zlib.gzipSync(oracleBuf).length },
    bignumber: { raw: bnBuf.length, gzip: zlib.gzipSync(bnBuf).length },
    dafnyTotal: {
      raw: oracleBuf.length + bnBuf.length,
      gzip: zlib.gzipSync(oracleBuf).length + zlib.gzipSync(bnBuf).length
    }
  };
}

function measureColdLoad(code, runs = quick ? 5 : 15) {
  const times = [];
  const heapDeltas = [];
  for (let i = 0; i < runs; i++) {
    const out = execFileSync(process.execPath, ['-e', `
      const { performance } = require('node:perf_hooks');
      const h0 = process.memoryUsage().heapUsed;
      const t0 = performance.now();
      ${code}
      const dt = performance.now() - t0;
      const h1 = process.memoryUsage().heapUsed;
      process.stdout.write(JSON.stringify({ dt, heapKB: (h1 - h0) / 1024 }));
    `], { cwd: repoRoot, encoding: 'utf8' });
    const parsed = JSON.parse(out);
    times.push(parsed.dt);
    heapDeltas.push(parsed.heapKB);
  }
  return {
    medianMs: +median(times).toFixed(3),
    p95Ms: +p95(times).toFixed(3),
    heapMedianKB: +median(heapDeltas).toFixed(1)
  };
}

function makeCatalogXml(n) {
  let s = '<catalog>';
  for (let i = 0; i < n; i++) {
    const active = i % 2 === 0 ? 'true' : 'false';
    const price = (i * 17) % 120;
    s += `<item id="${i}" active="${active}"><name>Item #${i}</name><price>${price}</price><tag>t${i % 5}</tag></item>`;
  }
  return s + '</catalog>';
}

console.log('=== 1. Bundle / File Size ===');
console.log(JSON.stringify(measureSizes(), null, 2));

console.log('\n=== 2. Cold Load / require() Time ===');
console.log(JSON.stringify({
  noop: measureColdLoad(''),
  runtimeBrowserLike: measureColdLoad("require('./packages/runtime/src/index.js');"),
  runtimeNodeWithLinkedom: measureColdLoad("require('./packages/runtime/src/node.js');"),
  dafnyOracleWithBigNumber: measureColdLoad("require('./oracle/e4x-core.js');")
}, null, 2));

console.log('\n=== 3. String Marshalling (JS string <-> Dafny Seq<char>) ===');
const marshalling = {};
for (const size of [16, 1024, 10240]) {
  const str = 'a'.repeat(size);
  const toD = bench(() => ds(str));
  const seq = ds(str);
  const fromD = bench(() => h.dafnyStr(seq));
  marshalling[`${size}B`] = {
    jsToDafnyMs: +toD.medianMs.toFixed(5),
    dafnyToJsMs: +fromD.medianMs.toFixed(5),
    roundTripMs: +(toD.medianMs + fromD.medianMs).toFixed(5)
  };
}
console.log(JSON.stringify(marshalling, null, 2));

const rows = [];
function record(category, name, aRes, bRes) {
  rows.push({
    category,
    name,
    runtimeMs: +aRes.medianMs.toFixed(5),
    dafnyMs: +bRes.medianMs.toFixed(5),
    slowdownX: +(bRes.medianMs / aRes.medianMs).toFixed(1)
  });
}

// Leaf functions
{
  const names = ['item', '_order_1', 'a-b.c', 'bad:name', '123bad', '', 'café', 'αβγ', '日本語_1', 'a b'];
  for (const nm of names) assert.strictEqual(isNCName(nm), E4XXmlNames.__default.NCName(ds(nm)));
  record(
    'Leaf',
    'isNCName (10 names)',
    bench(() => names.filter(isNCName).length),
    bench(() => names.filter(nm => E4XXmlNames.__default.NCName(ds(nm))).length)
  );

  for (const [label, str] of [
    ['escapeElementValue (40 B)', 'Hello <world> & "friends" > all & more!'],
    ...(quick ? [] : [['escapeElementValue (4 KB)', 'Hello <world> & "friends" > all & more!\n'.repeat(100)]])
  ]) {
    assert.strictEqual(escapeElementValue(str), h.dafnyStr(E4XSerialise.__default.EscapeElementValue(ds(str))));
    record(
      'Leaf',
      label,
      bench(() => escapeElementValue(str)),
      bench(() => h.dafnyStr(E4XSerialise.__default.EscapeElementValue(ds(str))))
    );
  }

  const keys = ['0', '42', '4294967295', '4294967296', 'item', '@id', '@*', '*', '1.0', '0x10'];
  const dChain = _dafny.Seq.of(
    E4XScope.ScopeFrame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds(''), some(ds(''))))
  );
  record(
    'Leaf',
    'ParsePropertyKey / ToXMLNameString (10 keys)',
    bench(() => keys.map(k => parsePropertyKey(k).kind).length),
    bench(() => keys.map(k => E4XConvert.__default.ToXMLNameString(ds(k), dChain)).length)
  );
}

// Parse, Query, Serialise, EndToEnd
const compactDafny = E4XSettings.XMLSettings.create_XMLSettings(true, true, true, false, bn(2));
const rtSettings = {
  ignoreComments: true, ignoreProcessingInstructions: true, ignoreWhitespace: true,
  prettyPrinting: false, prettyIndent: 2
};
const savedSettings = XML.settings();
XML.setSettings(rtSettings);

try {
  const sizes = quick ? [1, 10] : [1, 10, 50];
  const parsed = {};
  for (const n of sizes) {
    const xmlStr = makeCatalogXml(n);
    const rNode = new XML(xmlNodeFromString(xmlStr));
    const dOut = E4XToXml.__default.ToXMLFromString(ds(xmlStr), ds(''), compactDafny);
    assert.strictEqual(dOut.is_ToXmlNode, true);
    assert.strictEqual(rNode.children().length(), dOut.node.children.length);
    parsed[n] = { xmlStr, rNode, dNode: dOut.node };

    record(
      'Parse',
      `ToXMLFromString (${n} items, ${(xmlStr.length / 1024).toFixed(1)} KB)`,
      bench(() => new XML(xmlNodeFromString(xmlStr))),
      bench(() => E4XToXml.__default.ToXMLFromString(ds(xmlStr), ds(''), compactDafny))
    );
  }

  const childKey = E4XTypes.XMLPropertyKey.create_ChildQuery(ds('item'), some(ds('')));
  const priceKey = E4XTypes.XMLPropertyKey.create_ChildQuery(ds('price'), some(ds('')));
  const dChain = _dafny.Seq.of(
    E4XScope.ScopeFrame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds(''), some(ds(''))))
  );
  const FB = E4XAccessors.FilterBase;
  const FE = E4XAccessors.FilterExpr;
  const FS = E4XAccessors.FilterStep;
  const RO = E4XAccessors.RelOp;
  const dExpr = FE.create_FAnd(
    FE.create_FPathEqString(_dafny.Seq.of(FS.create_StepAttr(ds('active'), some(ds('')))), ds('true')),
    FE.create_FPathCmpInt(_dafny.Seq.of(FS.create_StepChild(ds('price'), some(ds('')))), RO.create_RelGt(), bn(50))
  );
  const rExpr = {
    and: [
      { attr: 'active', equals: 'true' },
      { path: [{ child: 'price' }], op: '>', value: 50 }
    ]
  };

  for (const n of sizes.filter(x => x >= 10)) {
    const { rNode, dNode, xmlStr } = parsed[n];
    assert.strictEqual(rNode.child('item').length(), E4XCore.__default.Get(dNode, childKey).length);
    record('Query', `[[Get]]("item") (${n} items)`, bench(() => rNode.child('item')), bench(() => E4XCore.__default.Get(dNode, childKey)));

    assert.strictEqual(rNode.descendants('price').length(), E4XInternal.__default.Descendants(dNode, priceKey).length);
    record('Query', `descendants("price") (${n} items)`, bench(() => rNode.descendants('price')), bench(() => E4XInternal.__default.Descendants(dNode, priceKey)));

    const rItems = rNode.children();
    const dBase = FB.create_FilterList(dNode.children);
    assert.strictEqual(rItems.filter(rExpr).length(), E4XAccessors.__default.FilterAccessorExpr(dChain, dBase, dExpr).items.length);
    record('Query', `FilterExpr (${n} items)`, bench(() => rItems.filter(rExpr)), bench(() => E4XAccessors.__default.FilterAccessorExpr(dChain, dBase, dExpr)));

    const rSer = toXMLStringSpec(rNode.domNode, [], 0, rtSettings);
    const dSer = h.dafnyStr(E4XSerialise.__default.ToXMLStringSpec(dNode, _dafny.Seq.of(), bn(0), compactDafny));
    assert.strictEqual(rSer, dSer);
    record(
      'Serialise',
      `ToXMLStringSpec compact (${n} items)`,
      bench(() => toXMLStringSpec(rNode.domNode, [], 0, rtSettings)),
      bench(() => h.dafnyStr(E4XSerialise.__default.ToXMLStringSpec(dNode, _dafny.Seq.of(), bn(0), compactDafny)))
    );

    const runA = () => new XML(xmlNodeFromString(xmlStr)).children().filter(rExpr).toXMLString();
    const runB = () => {
      const p = E4XToXml.__default.ToXMLFromString(ds(xmlStr), ds(''), compactDafny);
      const hits = E4XAccessors.__default.FilterAccessorExpr(dChain, FB.create_FilterList(p.node.children), dExpr);
      return h.dafnyStr(E4XSerialise.__default.ToXMLStringList(hits.items, _dafny.Seq.of(), compactDafny));
    };
    assert.strictEqual(runA(), runB());
    record('EndToEnd', `Parse -> Filter -> Serialise (${n} items)`, bench(runA), bench(runB));
  }

  // Mutations
  const { document } = parseHTML('<!DOCTYPE html><html></html>');
  const Hd = E4XHeap.__default;
  const Hm = E4XHeapMut.__default;
  const H = E4XHeap;
  const mutSizes = quick ? [10, 50] : [10, 50, 150];
  for (const n of mutSizes) {
    record(
      'Mutate',
      `appendChild loop (${n} elements)`,
      bench(() => {
        const root = new XML(document.createElement('list'));
        for (let i = 0; i < n; i++) root.appendChild(new XML(document.createElement('item')));
        return root.children().length();
      }),
      bench(() => {
        let [store, rootId] = Hd.AddElement(Hd.EmptyStore(), some(ds('')), ds('list'));
        for (let i = 0; i < n; i++) {
          let itemId;
          [store, itemId] = Hd.AddElement(store, some(ds('')), ds('item'));
          store = Hm.AppendChild(store, rootId, H.HValue.create_VXml(itemId)).store;
        }
        return store[rootId.toNumber()].childIds.length;
      })
    );
  }
} finally {
  XML.setSettings(savedSettings);
}

console.log('\n=== 4. Execution A/B Summary ===');
console.table(rows);
