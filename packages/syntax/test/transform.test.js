/**
 * @e5x/syntax lowering.
 *
 * ECMA-357 2nd Edition (December 2005).
 * Each row of the syntax-host table, the rejected filter, and `for each`.
 * `for each` lowers onto for-of over the §12.3 value sequence.
 * break and continue in that body stay the host loop.
 * setName is left as written. XML.prototype.setName runs that call.
 */
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createServer } from 'node:http';
import { existsSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { readFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { describe, it } from 'node:test';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { transform, transformWithMap } from '../src/transform.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.resolve(here, '..', '..', '..');

function makeTempE5xDir(prefix) {
  const dir = mkdtempSync(path.join(tmpdir(), prefix));
  symlinkSync(path.join(repo, 'node_modules'), path.join(dir, 'node_modules'), 'dir');
  return dir;
}

function code(source) {
  return transform(source);
}

describe('§11.1.4 XML initialiser', () => {
  it('emits an xml template and leaves the hole', () => {
    const out = code('const order = <order id="1"><item>{name}</item></order>');
    assert.match(out, /xml`<order id="1"><item>\$\{name\}<\/item><\/order>`/);
    assert.match(out, /import \{ xml \} from '@e5x\/runtime'/);
  });

  it('keeps an unquoted attribute hole', () => {
    const out = code('const el = <order id={name}/>');
    assert.match(out, /xml`<order id=\$\{name\}\/>`/);
    assert.doesNotMatch(out, /id="\$\{/);
  });

  it('leaves a comparison and a quoted string alone', () => {
    const out = code("const n = a < b;\nconst s = '<order>';\n");
    assert.match(out, /a < b/);
    assert.match(out, /'<order>'/);
    assert.doesNotMatch(out, /xml`/);
  });
});

describe('§11.1.5 XMLList initialiser', () => {
  it('emits an xmlList template', () => {
    const out = code('const list = <>{name}<b/></>');
    assert.match(out, /xmlList`<>\$\{name\}<b\/><\/>`/);
    assert.match(out, /import \{ xmlList \} from '@e5x\/runtime'/);
  });
});

describe('§11.1.1 attribute identifier', () => {
  it('lowers @name and @*', () => {
    const out = code('const id = base.@name;\nconst all = base.@*;\n');
    assert.match(out, /base\.attribute\("name"\)/);
    assert.match(out, /base\.attributes\(\)/);
  });
});

describe('§11.2.3 descendant accessor', () => {
  it('lowers ..name and ..* to descendants calls', () => {
    const out = code('const items = base..name;\nconst all = base..*;\n');
    assert.match(out, /base\.descendants\("name"\)/);
    assert.match(out, /base\.descendants\("\*"\)/);
    assert.doesNotMatch(out, /new QName/);
  });

  it('lowers ..@id to the proved attribute name', () => {
    const out = code('const id = base..@id;\n');
    assert.match(out, /base\.descendants\("@id"\)/);
  });
});

describe('§11.1.2 qualified identifier', () => {
  it('wraps a Namespace in the proved QName constructor', () => {
    const out = code('const q = new Namespace("urn")::item;\n');
    assert.match(out, /new QName\(new Namespace\("urn"\), "item"\)/);
  });

  it('wraps a QName expression that has a uri', () => {
    const out = code('const q = new QName(ns, "soap")::Body;\n');
    assert.match(out, /new QName\(new Namespace\(new QName\(ns, "soap"\)\), "Body"\)/);
  });

  it('passes an identifier namespace to new QName', () => {
    const out = code('const q = ns::local;\n');
    assert.match(out, /new QName\(ns, "local"\)/);
  });

  it('rewrites a string literal through NamespaceFromUriString', () => {
    const out = code('const q = "urn"::item;\nconst e = \'\'::item;\n');
    assert.match(out, /new QName\(new Namespace\("urn"\), "item"\)/);
    assert.match(out, /new QName\(new Namespace\(''\), "item"\)/);
    assert.match(out, /import \{ QName, Namespace \} from '@e5x\/runtime'/);
  });

  it('rewrites a null-uri QName through new Namespace', () => {
    const out = code('const a = new QName(null, "x")::y;\nconst b = new QName("*")::y;\n');
    assert.match(out, /new QName\(new Namespace\(new QName\(null, "x"\)\), "y"\)/);
    assert.match(out, /new QName\(new Namespace\(new QName\("\*"\)\), "y"\)/);
  });

  it('rewrites *::local as a null namespace', () => {
    const out = code('const q = *::local;\nconst n = a * b;\nconst m = a * *::b;\n');
    assert.match(out, /new QName\(null, "local"\)/);
    assert.match(out, /a \* b/);
    assert.match(out, /a \* new QName\(null, "b"\)/);
    assert.doesNotMatch(out, /\*::/);
  });

  it('rewrites null::local, new QName()::local, and new QName(name)::local, and rejects new QName(null)::local', () => {
    assert.match(code('const q = null::item;\n'), /new QName\(null, "item"\)/);
    assert.match(code('const q = (null)::x;\n'), /new QName\(\(null\), "x"\)/);
    assert.match(code('const q = new QName()::y;\n'), /new QName\(new Namespace\(new QName\(\)\), "y"\)/);
    assert.match(code('const q = new QName("local")::y;\n'), /new QName\(new Namespace\(new QName\("local"\)\), "y"\)/);
    assert.throws(() => code('const q = new QName(null)::y;\n'), /not rewritten/);
  });

  it('lowers qualified descendant, attribute, and child accessors (..ns::name, .@ns::name, .ns::name, .*::name)', () => {
    assert.match(code('const a = obj..ns::item;\n'), /obj\.descendants\(new QName\(ns, "item"\)\)/);
    assert.match(code('const b = obj..*::item;\n'), /obj\.descendants\(new QName\(null, "item"\)\)/);
    assert.match(code('const c = obj.@ns::id;\n'), /obj\.attribute\(new QName\(ns, "id"\)\)/);
    assert.match(code('const d = obj.@*::id;\n'), /obj\.attribute\(new QName\(null, "id"\)\)/);
    assert.match(code('const e = obj.ns::item;\n'), /obj\.child\(new QName\(ns, "item"\)\)/);
    assert.match(code('const f = obj.*::item;\n'), /obj\.child\(new QName\(null, "item"\)\)/);
  });

  it('runs strings, variables, null::, new QName()::, qualified accessors, and *', () => {
    const dir = makeTempE5xDir('.e5x-qual-');
    const file = path.join(dir, 'qual.e5x.js');
    writeFileSync(file, [
      "import '@e5x/runtime/node';",
      'const ns = "urn:order";',
      'const nsObj = new Namespace("urn:order");',
      'const fromLit = "urn:order"::item;',
      'const fromVar = ns::item;',
      'const fromEmpty = ""::item;',
      'const fromNull = new QName(null, "x")::y;',
      'const fromNullLit = null::item;',
      'const fromStar = new QName("*")::y;',
      'const fromAny = *::local;',
      'const fromNamed = new QName("urn:order", "soap")::Body;',
      'const fromDefaultEmpty = new QName()::y;',
      'const fromDefaultLocal = new QName("local")::y;',
      'const doc = <root xmlns:o="urn:order" o:code="42"><o:item>Tea</o:item><item>Plain</item></root>;',
      'const fields = (q) => [q.uri, q.localName];',
      'console.log(JSON.stringify({',
      '  lit: fields(fromLit),',
      '  variable: fields(fromVar),',
      '  empty: fields(fromEmpty),',
      '  nullQName: fields(fromNull),',
      '  nullLit: fields(fromNullLit),',
      '  starQName: fields(fromStar),',
      '  any: fields(fromAny),',
      '  named: fields(fromNamed),',
      '  defEmpty: fields(fromDefaultEmpty),',
      '  defLocal: fields(fromDefaultLocal),',
      '  qChild: doc.nsObj::item.toString(),',
      '  anyChildCount: doc.*::item.length(),',
      '  qDesc: doc..nsObj::item.toString(),',
      '  qAttr: doc.@nsObj::code.toString()',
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
      assert.deepStrictEqual(JSON.parse(run.stdout), {
        lit: ['urn:order', 'item'],
        variable: ['urn:order', 'item'],
        empty: ['', 'item'],
        nullQName: ['null', 'y'],
        nullLit: [null, 'item'],
        starQName: ['null', 'y'],
        any: [null, 'local'],
        named: ['urn:order', 'Body'],
        defEmpty: ['', 'y'],
        defLocal: ['', 'y'],
        qChild: 'Tea',
        anyChildCount: 2,
        qDesc: 'Tea',
        qAttr: '42'
      });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  it('leaves new QName("local") and setName as written', () => {
    // The constructor walks the chain. setName is not rewritten into a method.
    const out = code('new QName("local");\nsetName("a");\n');
    assert.match(out, /new QName\("local"\)/);
    assert.match(out, /setName\("a"\)/);
    assert.doesNotMatch(out, /setDefaultNamespace/);
  });
});

describe('§11.2.4 filtering predicate', () => {
  it('lowers the four closed tests', () => {
    const out = code([
      'base.(localName == "item")',
      'base.(localName == \'item\')',
      'base.(nodeKind == "element")',
      'base.(true)',
      'base.(false)'
    ].join('\n'));
    assert.match(out, /base\.filter\(\{ localName: "item" \}\)/);
    assert.match(out, /base\.filter\(\{ kind: "element" \}\)/);
    assert.match(out, /base\.filter\(\{ true: true \}\)/);
    assert.match(out, /base\.filter\(\{ false: true \}\)/);
  });

  it('lowers child, attribute, nested path, numeric, length(), hasOwnProperty, and boolean filters', () => {
    const out = code([
      'order.(item == "Tea")',
      "list.(item == 'Tea')",
      'base.(* == "Tea")',
      'order.( item == "Tea" )',
      'order.("Tea" == item)',
      'order.(@id == "1")',
      'order.(@id != "1")',
      'order.(price > 10)',
      'order.(10 < price)',
      'order.(meta.@code == "A" && !hasOwnProperty("@hidden"))',
      'order.(tag.length() >= 2 || localName != "skip")',
      'order.(@ns::id == "1" && ns::price <= 50)'
    ].join('\n'));
    assert.match(out, /order\.filter\(\{ child: "item", equals: "Tea" \}\)/);
    assert.match(out, /list\.filter\(\{ child: "item", equals: "Tea" \}\)/);
    assert.match(out, /base\.filter\(\{ child: "\*", equals: "Tea" \}\)/);
    assert.match(out, /order\.filter\(\{ attr: "id", equals: "1" \}\)/);
    assert.match(out, /order\.filter\(\{ path: \[\{ attr: "id" \}\], op: "!=", value: "1" \}\)/);
    assert.match(out, /order\.filter\(\{ path: \[\{ child: "price" \}\], op: ">", value: 10 \}\)/);
    assert.match(out, /and: \[\{ path: \[\{ child: "meta" \}, \{ attr: "code" \}\], op: "==", value: "A" \}, \{ not: \{ hasOwn: "@hidden" \} \}\]/);
    assert.match(out, /or: \[\{ path: \[\{ child: "tag" \}\], lengthOp: ">=", value: 2 \}, \{ not: \{ localName: "skip" \} \}\]/);
    assert.match(out, /attr: new QName\(ns, "id"\)/);
    assert.match(out, /child: new QName\(ns, "price"\)/);
    assert.doesNotMatch(out, /\bwith\b/);
  });

  it('runs compositional FilterExpr predicates end-to-end under the Node loader', () => {
    const dir = makeTempE5xDir('.e5x-filter-');
    const file = path.join(dir, 'filter.e5x.js');
    writeFileSync(file, [
      "import '@e5x/runtime/node';",
      "import { Namespace } from '@e5x/runtime';",
      'const p = new Namespace("urn:p");',
      'const catalog = <catalog xmlns:p="urn:p">',
      '  <item id="1" active="true" p:tier="gold"><name>Tea</name><price>15</price><meta code="A"/></item>',
      '  <item id="2" active="false"><name>Coffee</name><price>8</price><meta code="B"/></item>',
      '  <item id="3" active="true"><name>Juice</name><price>-2</price><tag>x</tag><tag>y</tag></item>',
      '  <item id="4"><name>Gift</name><price>free</price></item>',
      '</catalog>;',
      'const items = catalog.children();',
      'const ids = (l) => l.toArray().map(n => n.@id.toString());',
      'console.log(JSON.stringify({',
      '  byAttr: ids(items.(@id == "2")),',
      '  byAnd: ids(items.(@active == "true" && price > 0)),',
      '  byFlipped: ids(items.(10 > price)),',
      '  byOrLen: ids(items.(meta.@code == "B" || tag.length() >= 2)),',
      '  byNotHasOwn: ids(items.(!hasOwnProperty("@active"))),',
      '  byQual: ids(items.(@p::tier == "gold"))',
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
      assert.deepStrictEqual(JSON.parse(run.stdout), {
        byAttr: ['2'],
        byAnd: ['1'],
        byFlipped: ['2', '3'],
        byOrLen: ['2', '3'],
        byNotHasOwn: ['4'],
        byQual: ['1']
      });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });

  it('rejects unsupported filter expressions and points at for...of', () => {
    for (const src of [
      'order.(item > "Tea")',
      'order.(foo())',
      'order.(price > 1.5)',
      'order.(a + b == 3)',
      'order.(item === "Tea")'
    ]) {
      assert.throws(() => code(src), (err) => {
        assert.ok(err instanceof SyntaxError);
        assert.match(err.message, /filter/);
        assert.match(err.message, /for\.\.\.of/);
        return true;
      });
    }
  });
});

describe('§11.6.3 compound assignment (+=)', () => {
  it('lowers identifier, member, and computed-member += with XML literals to addXml', () => {
    const ident = code('let x = <list/>; x += <item a="1"/>;');
    assert.match(ident, /import \{ xml, addXml \} from '@e5x\/runtime'/);
    assert.match(ident, /x = addXml\(x, xml`<item a="1"\/>`\);/);
    assert.doesNotMatch(ident, /\+=/);

    const member = code('catalog.product += <product a="b" />;');
    assert.match(member, /catalog\.product = addXml\(catalog\.product, xml`<product a="b" \/>`\);/);

    const computed = code('employees.employee[0] += <title role={r}/>;');
    assert.match(
      computed,
      /employees\.employee\[0\] = addXml\(employees\.employee\[0\], xml`<title role=\$\{r\}\/>`\);/
    );
  });

  it('lowers XMLList fragments and unwraps parentheses around the literal', () => {
    const frag = code('catalog.product += <><product a="1"/><product a="2"/></>;');
    assert.match(frag, /import \{ xmlList, addXml \} from '@e5x\/runtime'/);
    assert.match(
      frag,
      /catalog\.product = addXml\(catalog\.product, xmlList`<><product a="1"\/><product a="2"\/><\/>`\);/
    );

    const parens = code('x += ((/* keep */ <item a="b"/>));');
    assert.match(parens, /x = addXml\(x, xml`<item a="b"\/>`\);/);
    assert.doesNotMatch(parens, /\+=/);
  });

  it('handles control-flow headers, ASI, ternary branches, and comments around +=', () => {
    const ctrl = code([
      'if (ok) catalog.product += <product a="b"/>;',
      'for (const s of sections) s.product += <product c="d"/>;',
      'const y = ok ? catalog.product += <product e="f"/> : null;'
    ].join('\n'));
    assert.match(ctrl, /if \(ok\) catalog\.product = addXml\(catalog\.product, xml`<product a="b"\/>`\);/);
    assert.match(ctrl, /for \(const s of sections\) s\.product = addXml\(s\.product, xml`<product c="d"\/>`\);/);
    assert.match(ctrl, /ok \? catalog\.product = addXml\(catalog\.product, xml`<product e="f"\/>`\) : null;/);

    const asi = code([
      'const catalog = <catalog/>',
      '/* add */ catalog.product += <product a="b"/>',
      'console.log(catalog)'
    ].join('\n'));
    assert.match(asi, /\/\* add \*\/ catalog\.product = addXml\(catalog\.product, xml`<product a="b"\/>`\)/);
    assert.doesNotMatch(asi, /\+=/);
  });

  it('leaves ordinary +=, other compound operators, and compound XML RHS untouched', () => {
    for (const src of [
      'let n = 0; n += 1;',
      "let s = ''; s += 'a';",
      'let x = <a/>; x += y;',
      'let x = <list/>; x *= <item/>;',
      'let x = <list/>; x = x + <item/>;',
      'x += <a/> + <b/>;',
      'x += (<a/> + <b/>);',
      'x += (<a/>).toString();',
      'x += <a/>\n  + <b/>;'
    ]) {
      const out = code(src);
      assert.doesNotMatch(out, /\baddXml\b/, `unexpected addXml in:\n${out}`);
    }
  });

  it('preserves attributes and appends nodes at runtime under the Node loader', () => {
    const dir = makeTempE5xDir('.e5x-plusassign-');
    const file = path.join(dir, 'plusassign.e5x.js');
    writeFileSync(file, [
      "import '@e5x/runtime/node';",
      "import { XML } from '@e5x/runtime';",
      "default xml namespace = 'urn:example:catalog';",
      'XML.setSettings({ prettyPrinting: false });',
      'let catalog = <catalog>',
      '  <section>',
      '    <product><name>Darjeeling</name></product>',
      '  </section>',
      '</catalog>;',
      'catalog.product += <product a="b" />;',
      'catalog.section[0].product += <product c="d"/>;',
      'catalog.product += <><product e="f"/><product g="h"/></>;',
      'let total = 0;',
      'total += 2;',
      'let list = <a/>;',
      'list += <b id="2"/>;',
      'console.log(JSON.stringify({',
      '  catalog: catalog.toXMLString(),',
      '  attr: catalog.product[0].@a.toString(),',
      '  sectionProducts: catalog.section[0].product.length(),',
      '  list: list.toXMLString(),',
      '  total',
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
      const res = JSON.parse(run.stdout);
      assert.strictEqual(res.attr, 'b');
      assert.strictEqual(res.sectionProducts, 2);
      assert.strictEqual(res.total, 2);
      assert.match(res.catalog, /<product a="b"\/>/);
      assert.match(res.catalog, /<product c="d"\/>/);
      assert.match(res.catalog, /<product e="f"\/><product g="h"\/>/);
      assert.match(res.list, /<b id="2" xmlns="urn:example:catalog"\/>/);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
});

describe('§12.1 default xml namespace', () => {
  it('calls XML.setDefaultNamespace', () => {
    const src = "import { xml } from '@e5x/runtime'\ndefault xml namespace = 'urn:order'\n";
    const out = code(src);
    assert.match(out, /XML\.setDefaultNamespace\('urn:order'\)/);
    assert.match(out, /import \{ xml, XML \} from '@e5x\/runtime'/);
    assert.doesNotMatch(out, /enterFunctionContainingDefault/);
  });

  it('pushes and pops a frame around a function that contains the statement', () => {
    const out = code([
      'function outer() {',
      '  default xml namespace = "urn:outer";',
      '  function inner() {',
      '    default xml namespace = "urn:inner";',
      '  }',
      '}',
      'function plain() { const x = 1; }',
      'function holder() {',
      '  function inner() { default xml namespace = "urn:inner"; }',
      '}',
      'const arrow = () => { default xml namespace = "urn:arrow"; };',
      ''
    ].join('\n'));
    assert.match(out, /function outer\(\) \{ enterFunctionContainingDefault\(\); try \{/);
    assert.match(out, /function inner\(\) \{ enterFunctionContainingDefault\(\); try \{/);
    assert.match(out, /finally \{ popScopeFrame\(\); \}/);
    assert.match(out, /function plain\(\) \{ const x = 1; \}/);
    assert.doesNotMatch(out, /function holder\(\) \{ enterFunctionContainingDefault/);
    assert.match(out, /const arrow = \(\) => \{ enterFunctionContainingDefault\(\); try \{/);
    assert.match(out, /import \{ XML, enterFunctionContainingDefault, popScopeFrame \} from '@e5x\/runtime'/);
    assert.doesNotMatch(out, /\bwith\b/);
  });

  it('restores the outer uri after the nested function returns', () => {
    const dir = makeTempE5xDir('.e5x-scope-');
    const file = path.join(dir, 'scope.e5x.js');
    writeFileSync(file, [
      "import '@e5x/runtime/node';",
      "import { QName } from '@e5x/runtime';",
      "default xml namespace = 'urn:outer';",
      'function inner() {',
      "  default xml namespace = 'urn:inner';",
      '  const node = <item/>;',
      '  return { uri: node.namespace().uri, q: new QName("item").uri };',
      '}',
      'function plain() {',
      '  return <item/>.namespace().uri;',
      '}',
      'let threw = false;',
      'function boom() {',
      "  default xml namespace = 'urn:boom';",
      "  throw new Error('x');",
      '}',
      'try { boom(); } catch (e) { threw = e instanceof Error; }',
      'const after = <item/>;',
      'const seen = inner();',
      'console.log(JSON.stringify({',
      '  seen, plain: plain(), after: after.namespace().uri, threw,',
      '  q: new QName("item").uri',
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
      assert.deepStrictEqual(JSON.parse(run.stdout), {
        seen: { uri: 'urn:inner', q: 'urn:inner' },
        plain: 'urn:outer',
        after: 'urn:outer',
        threw: true,
        q: 'urn:outer'
      });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
});

describe('§12.3 for each', () => {
  it('lowers both spellings onto for-of over the value sequence', () => {
    const inn = code('for each (const x in list) { if (x) break; }');
    assert.match(inn, /for \(const x of forEachValues\(list\)\) \{ if \(x\) break; \}/);
    assert.match(inn, /import \{ forEachValues \} from '@e5x\/runtime'/);
    assert.doesNotMatch(inn, /for each/);

    const ofEach = code('for each (let item of order..item) {}');
    assert.match(ofEach, /for \(let item of forEachValues\(order\.descendants\("item"\)\)\)/);

    const bare = code('for each (var x in <order/>) {}');
    assert.match(bare, /for \(var x of forEachValues\(xml`<order\/>`\)\)/);
    assert.match(bare, /import \{ xml, forEachValues \} from '@e5x\/runtime'/);

    const nested = code('for each (const node in order.(localName == "item")) {}');
    assert.match(nested, /for \(const node of forEachValues\(order\.filter\(\{ localName: "item" \}\)\)\)/);

    const quoted = code('for each (const x in `a)b`) {}');
    assert.match(quoted, /for \(const x of forEachValues\(`a\)b`\)\)/);

    const commented = code('for each (const x /*)*/ in list) {}');
    assert.match(commented, /for \(const x \/\*\)\*\/ of forEachValues\(list\)\)/);
  });

  it('rejects a header that is not (lhs in expr) or (lhs of expr)', () => {
    assert.throws(() => code('for each (const x) {}'), (err) => {
      assert.match(err.message, /for each expects \(lhs in expr\) or \(lhs of expr\)/);
      return true;
    });
  });

  it('does not fire inside a string, a comment, or for...of', () => {
    const out = code("const s = 'for each';\n// for each\nfor (const x of list) {}\n");
    assert.match(out, /for each/);
    assert.match(out, /for \(const x of list\)/);
    assert.doesNotMatch(out, /forEachValues/);
  });

  it('runs the value sequence, not the children', () => {
    const dir = makeTempE5xDir('.e5x-each-');
    const file = path.join(dir, 'each.e5x.js');
    writeFileSync(file, [
      "import '@e5x/runtime/node';",
      'const order = <order><item>Tea</item><item>Cake</item></order>;',
      'const names = [];',
      'for each (const node in order) names.push(node.localName());',
      'const texts = [];',
      'for each (const node of order.children()) texts.push(node.toString());',
      'let threw = false;',
      'try { for each (const node in 1) names.push("no"); } catch (e) { threw = e instanceof TypeError; }',
      'console.log(JSON.stringify({ names, texts, threw }));',
      ''
    ].join('\n'));
    try {
      const run = spawnSync(process.execPath, [
        '--import',
        './packages/syntax/src/register.js',
        file
      ], { encoding: 'utf8', cwd: repo });
      assert.strictEqual(run.status, 0, run.stderr || run.stdout);
      assert.deepStrictEqual(JSON.parse(run.stdout), {
        names: ['order'],
        texts: ['Tea', 'Cake'],
        threw: true
      });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
});

describe('order example', () => {
  it('runs under the Node loader without --experimental-strip-types', () => {
    const run = spawnSync(process.execPath, [
      '--import',
      './packages/syntax/src/register.js',
      './examples/node/order.e5x.js'
    ], { encoding: 'utf8', cwd: repo });
    assert.strictEqual(run.status, 0, run.stderr || run.stdout);
    assert.match(run.stdout, /Tea/);
    assert.match(run.stdout, /urn:order/);
    assert.match(run.stdout, /\n {2}<item>Tea<\/item>\n/);
    assert.match(run.stdout, /John/);
    assert.doesNotMatch(run.stdout, /<title/);
    assert.doesNotMatch(run.stderr, /experimental-strip-types/);
  });
});

const edge = 'C:\\Program Files (x86)\\Microsoft\\Edge\\Application\\msedge.exe';

function buildBrowser() {
  return spawnSync(process.execPath, [
    path.join(repo, 'node_modules', 'vite', 'bin', 'vite.js'),
    'build',
    '--config',
    'examples/browser/vite.config.js'
  ], { encoding: 'utf8', cwd: repo });
}

describe('Vite browser example', () => {
  it('builds examples/browser from an .e5x.js module', () => {
    const built = buildBrowser();
    assert.strictEqual(built.status, 0, built.stderr || built.stdout);
  });

  it('the built page shows Tea', { skip: existsSync(edge) ? false : 'Headless Edge is not installed' }, async () => {
    const built = buildBrowser();
    assert.strictEqual(built.status, 0, built.stderr || built.stdout);

    const dist = path.join(repo, 'examples', 'browser', 'dist');
    const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css' };
    const server = createServer(async (req, res) => {
      try {
        const url = new URL(req.url, 'http://127.0.0.1');
        const rel = decodeURIComponent(url.pathname);
        const file = path.join(dist, rel === '/' ? 'order.html' : rel);
        const body = await readFile(file);
        res.setHeader('Content-Type', types[path.extname(file)] || 'application/octet-stream');
        res.end(body);
      } catch {
        res.statusCode = 404;
        res.end('missing');
      }
    });
    await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
    const { port } = server.address();
    try {
      // spawn, not spawnSync: the server has to answer while Edge loads the page.
      const dump = await new Promise((resolve) => {
        const child = spawn(edge, [
          '--headless=old',
          '--disable-gpu',
          '--dump-dom',
          '--virtual-time-budget=8000',
          `http://127.0.0.1:${port}/order.html`
        ]);
        let stdout = '';
        let stderr = '';
        child.stdout.setEncoding('utf8');
        child.stderr.setEncoding('utf8');
        child.stdout.on('data', (chunk) => { stdout += chunk; });
        child.stderr.on('data', (chunk) => { stderr += chunk; });
        child.on('close', (status) => resolve({ status, stdout, stderr }));
      });
      assert.strictEqual(dump.status, 0, dump.stderr);
      assert.match(dump.stdout, /id="out">Tea</);
      assert.match(dump.stdout, /xmlns="urn:order"/);
      assert.match(dump.stdout, /item&gt;Tea&lt;\/item&gt;/);
    } finally {
      await new Promise((resolve) => server.close(resolve));
    }
  });
});

describe('error positions in nested scans', () => {
  it('reports editor-absolute lines inside XML holes and default namespace', () => {
    assert.throws(() => transform('a;\nb;\nc;\nconst x = <a>{\n  y.(\n}</a>;'), (e) => e.line === 5);
    assert.throws(() => transform('\n\n\ndefault xml namespace = y.('), (e) => e.line === 4);
  });

  it('produces a valid V3 source map via transformWithMap', () => {
    const { code: out, map } = transformWithMap(
      'const order = <order id="1"/>;\nconsole.log(order.@id);\n',
      'sample.e5x.js'
    );
    assert.match(out, /order\.attribute\("id"\)/);
    assert.strictEqual(map.version, 3);
    assert.deepStrictEqual(map.sources, ['sample.e5x.js']);
    assert.ok(typeof map.mappings === 'string' && map.mappings.length > 0);
  });
});

describe('ES2025 integration, import hygiene, and edge cases', () => {
  it('escapes backslashes, backticks, and ${ in static XML text and handles nested holes', () => {
    const escaped = code('const el = <p a="${x}">a\\b `c` ${d}</p>;');
    assert.match(escaped, /xml`<p a="\\\$\{x\}">a\\\\b \\`c\\` \$\$\{d\}<\/p>`/);

    const nested = code('const el = <a>{ /* } */ <b>{`v=${({ k: 1 }).k}`}</b>}</a>;');
    assert.match(nested, /xml`<a>\$\{ \/\* \} \*\/ xml`<b>\$\{`v=\$\{\(\{ k: 1 \}\)\.k\}`\}<\/b>`\}<\/a>`/);

    const markup = code('const x = <a><!-- {notHole} `bt` --><![CDATA[${raw}\\]]><?pi a="1"?></a>;');
    assert.match(markup, /xml`<a><!-- \{notHole\} \\`bt\\` --><!\[CDATA\[\\\$\{raw\}\\\\\]\]><\?pi a="1"\?><\/a>`/);
  });

  it('keeps spread (...), 1..toString(), and tight < comparisons intact', () => {
    const out = code('const a = [...xs];\nconst s = 1..toString();\nconst b = a<b && arr[0]<c && f()<g() && x++<y;\n');
    assert.match(out, /\[\.\.\.xs\]/);
    assert.match(out, /1\.\.toString\(\)/);
    assert.doesNotMatch(out, /xml`/);
  });

  it('wraps functions with default xml namespace despite XML apostrophes, regex /{/, and modern method forms', () => {
    const xmlApos = code([
      'function greet() {',
      "  const msg = <p>don't panic</p>;",
      '  default xml namespace = "urn:test";',
      '  return msg;',
      '}'
    ].join('\n'));
    assert.match(xmlApos, /function greet\(\) \{ enterFunctionContainingDefault\(\); try \{/);
    assert.match(xmlApos, /finally \{ popScopeFrame\(\); \}/);

    const regexBrace = code([
      'function hasBrace(s) {',
      '  if (/{/.test(s)) return null;',
      '  default xml namespace = "urn:test";',
      '  return <ok/>;',
      '}'
    ].join('\n'));
    assert.match(regexBrace, /function hasBrace\(s\) \{ enterFunctionContainingDefault\(\); try \{/);

    const methods = code([
      'const sym = Symbol("m");',
      'class C {',
      '  get item() { default xml namespace = "urn:g"; return <a/>; }',
      '  *gen() { default xml namespace = "urn:gen"; yield <b/>; }',
      '  [sym]() { default xml namespace = "urn:sym"; return <c/>; }',
      '  nextLine()',
      '  { default xml namespace = "urn:nl"; return <d/>; }',
      '}'
    ].join('\n'));
    assert.strictEqual((methods.match(/enterFunctionContainingDefault\(\)/g) || []).length, 4);

    const tmplRhs = code('default xml namespace = `urn:${(() => { const a = 1; return a; })()}`;');
    assert.match(tmplRhs, /XML\.setDefaultNamespace\(`urn:\$\{\(\(\) => \{ const a = 1; return a; \}\)\(\)\}`\);/);

    const propsAndFields = code([
      'const obj = { el: <item/>, attr: x.@id };',
      'class Box { root = <box/>; }'
    ].join('\n'));
    assert.match(propsAndFields, /el: xml`<item\/>`, attr: x\.attribute\("id"\)/);
    assert.match(propsAndFields, /root = xml`<box\/>`;/);
  });

  it('handles default xml namespace inside switch case and default clauses', async () => {
    const runtimeNode = await import('@e5x/runtime/node');
    const runtimeUrl = pathToFileURL(path.join(repo, 'packages', 'runtime', 'src', 'index.mjs')).href;

    const src = [
      'export function pick(kind) {',
      '  switch (kind) {',
      "    case 'a':",
      "      default xml namespace = 'urn:a';",
      '      return <x/>.namespace().uri;',
      '    default:',
      "      default xml namespace = 'urn:default';",
      '      return <x/>.namespace().uri;',
      '  }',
      '}'
    ].join('\n');

    const out = code(src);
    assert.match(out, /function pick\(kind\) \{ enterFunctionContainingDefault\(\); try \{/);
    assert.match(out, /XML\.setDefaultNamespace\('urn:a'\);/);
    assert.match(out, /XML\.setDefaultNamespace\('urn:default'\);/);

    const runnable = out.replaceAll("'@e5x/runtime'", JSON.stringify(runtimeUrl));
    const mod = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString('base64')}`);
    runtimeNode.XML.setDefaultNamespace('urn:outer');
    assert.strictEqual(mod.pick('a'), 'urn:a');
    assert.strictEqual(mod.pick('other'), 'urn:default');
    assert.strictEqual(new runtimeNode.QName('x').uri, 'urn:outer');
    runtimeNode.XML.setDefaultNamespace('');
  });

  it('handles export default with XML literals and scoped functions', () => {
    assert.match(code('export default <order/>;'), /export default xml`<order\/>`;/);
    const fn = code("export default function () { default xml namespace = 'urn:e'; return <a/>; }");
    assert.match(fn, /export default function \(\) \{ enterFunctionContainingDefault\(\); try \{/);
    assert.match(fn, /XML\.setDefaultNamespace\('urn:e'\);/);
  });

  it('avoids identifier collisions when user code declares or shadows runtime helpers', async () => {
    const runtimeNode = await import('@e5x/runtime/node');
    const runtimeUrl = pathToFileURL(path.join(repo, 'packages', 'runtime', 'src', 'index.mjs')).href;

    const src = [
      "const xml = 'raw-text';",
      'const _e5x_xml = 42;',
      'function build(QName) {',
      '  const q = "urn:t"::item;',
      '  return { el: <item>{xml}</item>, q, param: QName, extra: _e5x_xml };',
      '}',
      'export const result = build("shadowed");'
    ].join('\n');

    const out = code(src);
    assert.match(out, /import \{ xml as _e5x_xml1, QName as _e5x_QName, Namespace \} from '@e5x\/runtime';/);
    assert.match(out, /_e5x_xml1`<item>\$\{xml\}<\/item>`/);
    assert.match(out, /new _e5x_QName\(new Namespace\("urn:t"\), "item"\)/);

    const runnable = out.replaceAll("'@e5x/runtime'", JSON.stringify(runtimeUrl));
    const mod = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString('base64')}`);
    assert.strictEqual(mod.result.el.toString(), 'raw-text');
    assert.strictEqual(mod.result.q.uri, 'urn:t');
    assert.strictEqual(mod.result.q.localName, 'item');
    assert.strictEqual(mod.result.param, 'shadowed');
    assert.strictEqual(mod.result.extra, 42);
    void runtimeNode;
  });

  it('reuses aliased @e5x/runtime imports, ignores fake imports, and preserves BOM/shebang', () => {
    const aliased = code("import { xml as makeXml } from '@e5x/runtime';\nconst el = <item/>;\n");
    assert.match(aliased, /makeXml`<item\/>`/);
    assert.doesNotMatch(aliased, /import \{ xml \}/);

    const innerShadow = code([
      "import { xml } from '@e5x/runtime';",
      'function f() {',
      '  const xml = "local";',
      '  return <item>{xml}</item>;',
      '}'
    ].join('\n'));
    assert.match(innerShadow, /import \{ xml, xml as _e5x_xml \} from '@e5x\/runtime';/);
    assert.match(innerShadow, /return _e5x_xml`<item>\$\{xml\}<\/item>`;/);

    const defaultPlusNamed = code("import e5x, { XML } from '@e5x/runtime';\nconst el = <item/>;\n");
    assert.match(defaultPlusNamed, /import e5x, \{ XML, xml \} from '@e5x\/runtime';/);

    const fakeImport = code([
      "// import { xml } from '@e5x/runtime'",
      'const doc = "import { xml } from \'@e5x/runtime\'";',
      'const el = <item/>;'
    ].join('\n'));
    assert.ok(fakeImport.startsWith("import { xml } from '@e5x/runtime';\n"));

    assert.ok(code('#!/usr/bin/env node\nconst el = <item/>;\n')
      .startsWith("#!/usr/bin/env node\nimport { xml } from '@e5x/runtime';\n"));
    assert.ok(code('\uFEFFconst el = <item/>;\n')
      .startsWith("\uFEFFimport { xml } from '@e5x/runtime';\n"));
    assert.ok(code('\uFEFF#!/usr/bin/env node\r\nconst el = <item/>;\r\n')
      .startsWith("\uFEFF#!/usr/bin/env node\r\nimport { xml } from '@e5x/runtime';\n"));
  });

  it('handles comments before +=, E5X LHS +=, escaped filter quotes, chained accessors, and for-each forms', () => {
    assert.match(code('x /* += */ += <item/>;'), /x \/\* \+= \*\/ = addXml\(x, xml`<item\/>`\);/);
    assert.match(
      code('order..section[0] += <item/>;'),
      /order\.descendants\("section"\)\[0\] = addXml\(order\.descendants\("section"\)\[0\], xml`<item\/>`\);/
    );
    assert.match(
      code('const x = order.(item == "Tea \\"Oolong\\"");'),
      /order\.filter\(\{ child: "item", equals: "Tea \\"Oolong\\"" \}\)/
    );
    assert.match(
      code('const x = <root id="1"><a/></root>..a.(localName == "a")[0].@id;'),
      /xml`<root id="1"><a\/><\/root>`\.descendants\("a"\)\.filter\(\{ localName: "a" \}\)\[0\]\.attribute\("id"\)/
    );
    assert.match(
      code('const q = ok ? *::* : (ns)::item;'),
      /ok \? new QName\(null, "\*"\) : new QName\(\(ns\), "item"\)/
    );
    assert.match(
      code('for each (const x in list) <item>{x}</item>;'),
      /for \(const x of forEachValues\(list\)\) xml`<item>\$\{x\}<\/item>`;/
    );
    assert.match(
      code('outer: for each (const { localName } in order..item) { continue outer; }'),
      /outer: for \(const \{ localName \} of forEachValues\(order\.descendants\("item"\)\)\)/
    );
    assert.doesNotMatch(code('async function run(s) { for await (const x of s) {} }'), /forEachValues/);
    assert.doesNotMatch(code('const each = 3; for (let i = 0; i < each; i++) {}'), /forEachValues/);

    assert.throws(() => code('const x = <a>{'), /unclosed hole/);
    assert.throws(() => code('for each (let x = 1 in list) {}'), /for each expects/);
    assert.throws(() => code('for each (const a, b in list) {}'), /for each expects/);
    assert.throws(() => code('for each () {}'), /for each expects/);
    assert.throws(() => code('for each (const x in) {}'), /for each expects/);
    assert.throws(() => code('order.()'), /filter/);
    assert.match(code('order.(@* == "1")'), /order\.filter\(\{ attr: "\*", equals: "1" \}\)/);
    assert.throws(() => code('order.(item === "Tea")'), /filter/);
    assert.match(code('const q = (null)::x;'), /new QName\(\(null\), "x"\)/);
    assert.throws(() => code('const q = new QName(null)::y;'), /not rewritten/);
    assert.match(code('obj..ns::item;'), /obj\.descendants\(new QName\(ns, "item"\)\)/);
    assert.match(code('obj.@ns::attr;'), /obj\.attribute\(new QName\(ns, "attr"\)\)/);
    assert.throws(() => code('obj..@ns::attr;'), /qualified attribute descendant/);
  });

  it('handles parenthesized default xml namespace, commented runtime imports, StaticBlock, default-param shadowing, and for-each sequences', () => {
    const parenNs = code('default xml namespace = ("urn:a");\n');
    assert.match(parenNs, /XML\.setDefaultNamespace\(\("urn:a"\)\);/);

    const lineCommentImport = code("import {\n  XML // keep\n} from '@e5x/runtime';\nconst x = <a/>;\n");
    assert.match(lineCommentImport, /XML, xml \/\/ keep/);

    const blockCommentImport = code("import /* { */ { XML } /* } */ from '@e5x/runtime';\nconst x = <a/>;\n");
    assert.match(blockCommentImport, /\{ XML, xml \}/);

    const staticBlock = code('class C { static { default xml namespace = "urn:s"; } }\n');
    assert.match(staticBlock, /enterFunctionContainingDefault\(\); try \{/);
    assert.match(staticBlock, /finally \{ popScopeFrame\(\); \}/);

    const shadowedDefault = code('function f(a = (() => { const xml = 1; return <x/>; })()) { return a; }\n');
    assert.match(shadowedDefault, /xml as _e5x_xml/);

    const seqForEach = code('for each (const x in a, b) { console.log(x); }\n');
    assert.match(seqForEach, /forEachValues\(\(a, b\)\)/);

    const nbspAttr = code('foo.\u00a0@id;\n');
    assert.match(nbspAttr, /foo\.attribute\("id"\)/);

    assert.throws(() => code('order.(foo());'), (err) => {
      assert.ok(err.loc && typeof err.loc.line === 'number' && typeof err.loc.column === 'number');
      return true;
    });
  });
});

describe('UBL order-invoice example', () => {
  it('runs ubl-order-invoice.e5x.js under the Node loader', () => {
    const run = spawnSync(process.execPath, [
      '--import',
      './packages/syntax/src/register.js',
      './examples/node/ubl-order-invoice.e5x.js'
    ], { encoding: 'utf8', cwd: repo });
    assert.strictEqual(run.status, 0, run.stderr || run.stdout);
    assert.match(run.stdout, /Invoice/);
  });
});
