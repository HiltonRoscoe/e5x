'use strict';

/**
 * Tagged templates and string constructors against Initialiser.dfy and ToXml.dfy.
 *
 * @proof dafny/Initialiser.dfy#AssembleXml
 * @proof dafny/Initialiser.dfy#AssembleXmlList
 * @proof dafny/Initialiser.dfy#XmlInitialiser
 * @proof dafny/ToXml.dfy#ToXMLFromString
 * @proof dafny/ToXml.dfy#ToXMLListFromString
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const path = require('node:path');
const { DOMParser } = require('linkedom');
const oracle = require('../../../oracle/e4x-core.js');
const h = require('../../../oracle/test/helpers');
const { assembleXml, assembleXmlList } = require('../src/assemble');
const {
  xml, xmlList, XML, XMLList, setDOMParser, serialiseNode
} = require('../src/index');

const { _dafny, E4XInitialiser, E4XToXml, E4XSerialise, E4XSettings } = oracle;
const Init = E4XInitialiser.__default;
const ToXml = E4XToXml.__default;
const S = E4XSerialise.__default;
const HV = E4XInitialiser.HoleValue;
const ds = (s) => _dafny.Seq.UnicodeFromString(s);

function holeStr(s) {
  return HV.create_HoleString(ds(s));
}

function asmText(source, holes) {
  const r = Init.AssembleXml(ds(source), _dafny.Seq.of(...holes));
  assert.strictEqual(r.is_AsmOk, true, source);
  return h.dafnyStr(r.text);
}

function asmListText(source, holes) {
  const r = Init.AssembleXmlList(ds(source), _dafny.Seq.of(...holes));
  assert.strictEqual(r.is_AsmOk, true, source);
  return h.dafnyStr(r.text);
}

function oracleXmlString(source) {
  const r = ToXml.ToXMLFromString(ds(source), ds(''), E4XSettings.__default.DefaultSettings());
  assert.strictEqual(r.is_ToXmlNode, true, source);
  return h.dafnyStr(S.ToXMLString(r.node));
}

describe('XML literals', () => {
  before(() => {
    setDOMParser(DOMParser);
    XML.setDefaultNamespace('');
    XML.setSettings();
  });

  it('assembles the order fixture the way AssembleXml does', () => {
    const source = '<order id="1"><item>{}</item></order>';
    assert.strictEqual(assembleXml(source, ['Tea']), asmText(source, [holeStr('Tea')]));
  });

  it('prints Tea from the order template', () => {
    const name = 'Tea';
    const order = xml`<order id="1"><item>${name}</item></order>`;
    assert.strictEqual(order.item.toString(), 'Tea');
    assert.strictEqual(serialiseNode(order.domNode), oracleXmlString('<order id="1"><item>Tea</item></order>'));
    assert.ok(order instanceof XML);
  });

  it('parses the same document from a string', () => {
    const order = new XML('<order id="1"><item>Tea</item></order>');
    assert.strictEqual(order.item.toString(), 'Tea');
    assert.strictEqual(serialiseNode(order.domNode), '<order id="1"><item>Tea</item></order>');
  });

  it('quotes an attribute hole and escapes its value', () => {
    const source = '<order id={}/>';
    assert.strictEqual(assembleXml(source, ['a&b']), asmText(source, [holeStr('a&b')]));
    const order = xml`<order id=${'a&b'}/>`;
    assert.strictEqual(serialiseNode(order.domNode), oracleXmlString(assembleXml(source, ['a&b'])));
  });

  it('keeps a backslash in raw template text', () => {
    const node = xml`<a>\n</a>`;
    assert.strictEqual(node.toString(), '\\n');
  });

  it('drops a comment under the default settings and returns one element', () => {
    const node = xml`<a><!--c--><b/></a>`;
    assert.strictEqual(serialiseNode(node.domNode), oracleXmlString('<a><!--c--><b/></a>'));
  });

  it('rejects a hole that is not a string, XML, or XMLList', () => {
    assert.throws(() => xml`<a>${1}</a>`, TypeError, 'string, XML, or XMLList');
    assert.throws(() => xml`<a>${true}</a>`, TypeError);
    assert.throws(() => xml`<a>${{}}</a>`, TypeError);
  });

  it('rejects a non-well-formed literal and a quoted attribute hole', () => {
    assert.throws(() => xml`<a>`, TypeError, 'not well-formed');
    assert.throws(() => xml`<a id="${'x'}"/>`, TypeError, 'without quotes');
  });

  it('embeds an XML hole by its toXMLString', () => {
    const item = xml`<item>${'Tea'}</item>`;
    const order = xml`<order>${item}</order>`;
    assert.strictEqual(order.item.toString(), 'Tea');
    assert.strictEqual(serialiseNode(order.domNode), '<order><item>Tea</item></order>');
  });

  it('builds an XMLList from <>...</>', () => {
    const source = '<>{}</>';
    assert.strictEqual(assembleXmlList(source, ['Tea']), asmListText(source, [holeStr('Tea')]));
    const list = xmlList`<>${'Tea'}<b/></>`;
    assert.ok(list instanceof XMLList);
    assert.strictEqual(list.length(), 2);
    assert.strictEqual(list[0].toString(), 'Tea');
    assert.strictEqual(serialiseNode(list.item(1).domNode), '<b></b>');
  });

  it('treats null and undefined as the empty string', () => {
    assert.strictEqual(new XML(null).nodeKind(), 'text');
    assert.strictEqual(new XML(undefined).toString(), '');
    assert.strictEqual(new XMLList(null).length(), 0);
    assert.throws(() => new XML('<a/><b/>'), TypeError, 'not well-formed');
    const many = new XMLList('<a/><b/>');
    assert.strictEqual(many.length(), 2);
  });

  it('runs the Node example and prints Tea', () => {
    const script = path.join(__dirname, '..', '..', '..', 'examples', 'node', 'order.mjs');
    const run = spawnSync(process.execPath, [script], { encoding: 'utf8' });
    assert.strictEqual(run.status, 0, run.stderr);
    assert.ok(run.stdout.includes('Tea'), run.stdout);
    assert.ok(run.stdout.includes('urn:order'), run.stdout);
    assert.ok(run.stdout.includes('\n  <item>Tea</item>\n'), run.stdout);
    assert.ok(run.stdout.includes('John'), run.stdout);
    assert.ok(!run.stdout.includes('<title'), run.stdout);
  });

  it('runs the browser page script against the bundled runtime', () => {
    const repo = path.join(__dirname, '..', '..', '..');
    const built = spawnSync(process.execPath, [path.join(repo, 'scripts', 'bundle-browser-example.mjs')], {
      encoding: 'utf8',
      cwd: repo
    });
    assert.strictEqual(built.status, 0, built.stderr);
    const { parseHTML } = require('linkedom');
    const { readFileSync } = require('node:fs');
    const vm = require('node:vm');
    const html = readFileSync(path.join(repo, 'examples', 'browser', 'index.html'), 'utf8');
    const { document } = parseHTML(html);
    const previousParser = globalThis.DOMParser;
    const previousDocument = globalThis.document;
    globalThis.DOMParser = DOMParser;
    globalThis.document = document;
    try {
      vm.runInThisContext(readFileSync(path.join(repo, 'examples', 'browser', 'e5x.js'), 'utf8'));
      const inline = html.split('<script>')[1].split('</script>')[0];
      vm.runInThisContext(inline);
      assert.strictEqual(document.getElementById('out').textContent, 'Tea');
      const printed = document.getElementById('doc').textContent;
      assert.ok(printed.includes('urn:order'), printed);
      assert.ok(printed.includes('Tea'), printed);
      const edited = document.getElementById('edit').textContent;
      assert.ok(edited.includes('John'), edited);
      assert.ok(edited.includes('urn:order'), edited);
      assert.ok(!edited.includes('<title'), edited);
    } finally {
      globalThis.DOMParser = previousParser;
      globalThis.document = previousDocument;
      delete globalThis.E5X;
      XML.setDefaultNamespace('');
      XML.setSettings();
    }
  });

  it('preserves namespaces on interpolated XML holes', () => {
    XML.setDefaultNamespace('urn:child');
    const inner = xml`<item>Tea</item>`;
    XML.setDefaultNamespace('');
    const outer = xml`<order>${inner}</order>`;
    assert.strictEqual(outer.children().item(0).name().uri, 'urn:child');
  });

  it('stamps empty namespace uri in createElement so toXMLString works without XHTML leak', () => {
    const { createElement, setOwnerDocument } = require('../src/index');
    const { parseHTML } = require('linkedom');
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    setOwnerDocument(document);
    const el = createElement('foo', { id: '1' }, 'hi');
    assert.strictEqual(el.toXMLString(), '<foo id="1">hi</foo>');
  });

  it('rejects ill-formed quotes in default xml namespace and guards root popScopeFrame', () => {
    const { popScopeFrame } = require('../src/index');
    XML.setDefaultNamespace("urn:a'b");
    try {
      assert.throws(() => xml`<a/>`, TypeError);
    } finally {
      XML.setDefaultNamespace('');
    }
    assert.throws(() => popScopeFrame(), TypeError);
    assert.strictEqual(XML.getDefaultNamespace().uri, '');
  });
});

