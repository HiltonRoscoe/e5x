'use strict';

/**
 * Settings, the default-namespace cell, spec toXMLString, valueOf, and the
 * namespace methods. Strings are compared with the oracle serialiser.
 *
 * @proof dafny/Settings.dfy#DefaultSettings
 * @proof dafny/Settings.dfy#Settings
 * @proof dafny/Settings.dfy#SetSettings
 * @proof dafny/Statements.dfy#DefaultXmlNamespace
 * @proof dafny/Serialise.dfy#ToXMLStringSpec
 * @proof dafny/Serialise.dfy#ToXMLStringList
 * @proof dafny/Names.dfy#IsXmlName
 * @proof dafny/Names.dfy#QNameConstruct
 * @proof dafny/Names.dfy#NamespaceZero
 * @proof dafny/Heap.dfy#NamespaceOfOmitted
 * @proof dafny/Heap.dfy#NamespaceDeclarationsOf
 * @proof dafny/Heap.dfy#InScopeNamespacesOf
 * @proof dafny/Names.dfy#SetNamespace
 * @proof dafny/Names.dfy#SetLocalName
 * @proof dafny/Names.dfy#RemoveNamespace
 * @proof dafny/E4XListPrototype.dfy#valueOf
 */

const { describe, it, before, afterEach } = require('node:test');
const assert = require('node:assert/strict');
const BigNumber = require('bignumber.js');
const { parseHTML, DOMParser } = require('linkedom');
const oracle = require('../../../oracle/e4x-core.js');
const h = require('../../../oracle/test/helpers');
const {
  xml, XML, XMLList, QName, Namespace,
  setDOMParser, setOwnerDocument, isXMLName, serialiseNode
} = require('../src/index');

const { _dafny, E4XSettings, E4XToXml, E4XSerialise } = oracle;
const ToXml = E4XToXml.__default;
const S = E4XSerialise.__default;
const ds = (s) => _dafny.Seq.UnicodeFromString(s);
const bn = (n) => new BigNumber(n);

function oracleSettings(record) {
  return E4XSettings.XMLSettings.create_XMLSettings(
    record.ignoreComments,
    record.ignoreProcessingInstructions,
    record.ignoreWhitespace,
    record.prettyPrinting,
    bn(record.prettyIndent)
  );
}

function oracleXml(source, namespace, record) {
  const parsed = ToXml.ToXMLFromString(ds(source), ds(namespace), oracleSettings(record));
  assert.strictEqual(parsed.is_ToXmlNode, true, source);
  return h.dafnyStr(S.ToXMLStringSpec(
    parsed.node,
    _dafny.Seq.of(),
    bn(0),
    oracleSettings(record)
  ));
}

function oracleList(source, namespace, record) {
  const parsed = ToXml.ToXMLListFromString(ds(source), ds(namespace), oracleSettings(record));
  assert.strictEqual(parsed.$tag, 0, source);
  return h.dafnyStr(S.ToXMLStringList(
    parsed.nodes,
    _dafny.Seq.of(),
    oracleSettings(record)
  ));
}

describe('settings and spec serialisation', () => {
  before(() => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    setOwnerDocument(document);
    setDOMParser(DOMParser);
  });

  afterEach(() => {
    XML.setDefaultNamespace('');
    XML.setSettings();
  });

  it('starts from DefaultSettings and copies only matching properties', () => {
    assert.deepStrictEqual(XML.settings(), {
      ignoreComments: true,
      ignoreProcessingInstructions: true,
      ignoreWhitespace: true,
      prettyPrinting: true,
      prettyIndent: 2
    });
    assert.deepStrictEqual(XML.defaultSettings(), XML.settings());

    XML.setSettings({ prettyPrinting: false, prettyIndent: 4, ignoreComments: 'no' });
    assert.strictEqual(XML.settings().prettyPrinting, false);
    assert.strictEqual(XML.settings().prettyIndent, 4);
    assert.strictEqual(XML.settings().ignoreComments, true);

    assert.throws(() => XML.setSettings({ prettyPrinting: true, prettyIndent: 1.5 }), TypeError);
    assert.strictEqual(XML.settings().prettyPrinting, false);
    assert.strictEqual(XML.settings().prettyIndent, 4);

    XML.setSettings(1);
    XML.setSettings(function () {});
    assert.strictEqual(XML.settings().prettyIndent, 4);

    XML.setSettings({ prettyIndent: -1 });
    assert.strictEqual(XML.settings().prettyIndent, -1);

    XML.setSettings(null);
    assert.deepStrictEqual(XML.settings(), XML.defaultSettings());
    XML.setSettings();
    assert.deepStrictEqual(XML.settings(), XML.defaultSettings());
  });

  it('writes the innermost carrying frame and walks it', () => {
    const { enterFunctionContainingDefault, popScopeFrame } = require('../src/index');
    const empty = XML.setDefaultNamespace('');
    assert.strictEqual(XML.getDefaultNamespace(), empty);
    assert.strictEqual(empty.uri, '');
    assert.strictEqual(empty.prefix, '');

    const named = XML.setDefaultNamespace('urn:order');
    assert.strictEqual(XML.getDefaultNamespace(), named);
    assert.strictEqual(named.uri, 'urn:order');
    assert.strictEqual(named.prefix, null);
    assert.throws(() => XML.setDefaultNamespace(null), TypeError);

    enterFunctionContainingDefault();
    try {
      assert.strictEqual(XML.getDefaultNamespace().uri, '');
      assert.strictEqual(XML.getDefaultNamespace().prefix, '');
      const inner = XML.setDefaultNamespace('urn:inner');
      assert.strictEqual(XML.getDefaultNamespace(), inner);
      assert.strictEqual(inner.uri, 'urn:inner');
      assert.strictEqual(inner.prefix, null);
    } finally {
      popScopeFrame();
    }
    assert.strictEqual(XML.getDefaultNamespace().uri, 'urn:order');
    assert.strictEqual(XML.getDefaultNamespace().prefix, null);
  });

  it('accepts the proved QName and Namespace shapes and isXMLName', () => {
    XML.setDefaultNamespace('');
    const omitted = new QName();
    assert.strictEqual(omitted.localName, '');
    assert.strictEqual(omitted.uri, '');
    const walked = new QName('item');
    assert.strictEqual(walked.localName, 'item');
    assert.strictEqual(walked.uri, '');
    XML.setDefaultNamespace('urn:order');
    assert.strictEqual(new QName('item').uri, 'urn:order');
    assert.strictEqual(new QName().uri, 'urn:order');
    assert.strictEqual(new QName('urn:order', 'item').uri, 'urn:order');
    assert.strictEqual(new QName('urn:order', 'item').localName, 'item');
    assert.strictEqual(new QName('', 'item').uri, '');
    const star = new QName('*');
    assert.strictEqual(star.uri, null);
    assert.strictEqual(star.localName, '*');
    const item = new QName(null, 'item');
    assert.strictEqual(item.uri, null);
    assert.strictEqual(item.localName, 'item');
    const copied = new QName(item);
    assert.strictEqual(copied.localName, 'item');
    const ns = new Namespace('urn:order');
    assert.strictEqual(new QName(ns, 'item').uri, 'urn:order');

    assert.throws(() => new Namespace('p', ''), TypeError);
    const nullUri = new Namespace(new QName(null, 'item'));
    assert.strictEqual(nullUri.uri, 'null');
    assert.strictEqual(nullUri.prefix, null);
    const starNs = new Namespace(new QName('*'));
    assert.strictEqual(starNs.uri, 'null');
    assert.strictEqual(starNs.prefix, null);
    assert.strictEqual(new Namespace().prefix, '');
    assert.strictEqual(new Namespace('p', 'urn:x').prefix, 'p');

    assert.strictEqual(isXMLName('item'), true);
    assert.strictEqual(isXMLName('*'), false);
    assert.strictEqual(isXMLName('a:b'), false);
    assert.strictEqual(isXMLName(item), true);
    assert.strictEqual(isXMLName(star), false);
    assert.throws(() => isXMLName(1), TypeError);
  });

  it('prints the order with the oracle settings and returns the node from valueOf', () => {
    XML.setDefaultNamespace('urn:order');
    XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
    const order = xml`<order><item>${'Tea'}</item></order>`;
    const printed = order.toXMLString();
    assert.strictEqual(
      printed,
      oracleXml('<order><item>Tea</item></order>', 'urn:order', XML.settings())
    );
    assert.strictEqual(order.valueOf(), order);
    assert.strictEqual(order.namespace().uri, 'urn:order');
    assert.ok(order.namespaceDeclarations().some((ns) => ns.uri === 'urn:order'));
    assert.ok(order.inScopeNamespaces().some((ns) => ns.uri === 'urn:order'));
    const item = order.child('0').item(0);
    assert.strictEqual(item.namespace().uri, 'urn:order');
    assert.ok(printed.includes('urn:order'));
    assert.ok(printed.includes('\n  <item>Tea</item>\n'));
  });

  it('serialises unnamespaced XML and unqualified attributes with oracle parity, and rejects a genuine null uri', () => {
    XML.setDefaultNamespace('');
    XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
    const teaSrc = '<order id="ORD-42"><item>Assam Tea</item><item>Stoneware Cup</item><quantity>2</quantity></order>';
    const tea = new XML(teaSrc);
    assert.strictEqual(tea.toXMLString(), oracleXml(teaSrc, '', XML.settings()));
    assert.strictEqual(tea.namespace().uri, '');
    assert.ok(tea.toXMLString().includes('\n  <item>Assam Tea</item>\n'));

    XML.setSettings({ prettyPrinting: false });
    assert.strictEqual(tea.toXMLString(), oracleXml(teaSrc, '', XML.settings()));
    assert.ok(!tea.toXMLString().includes('\n'));

    XML.setSettings({ prettyPrinting: true, prettyIndent: 4 });
    assert.strictEqual(tea.toXMLString(), oracleXml(teaSrc, '', XML.settings()));
    assert.ok(tea.toXMLString().includes('\n    <item>Assam Tea</item>\n'));

    XML.setSettings({ prettyPrinting: false });
    XML.setDefaultNamespace('urn:order');
    const withAttr = xml`<order id="1"/>`;
    assert.strictEqual(withAttr.toXMLString(), oracleXml('<order id="1"/>', 'urn:order', XML.settings()));
    assert.strictEqual(withAttr.toXMLString(), '<order id="1" xmlns="urn:order"/>');

    const nestedClear = xml`<a xmlns="urn:e"><b xmlns=""><c/></b></a>`;
    assert.strictEqual(
      nestedClear.toXMLString(),
      oracleXml('<a xmlns="urn:e"><b xmlns=""><c/></b></a>', 'urn:order', XML.settings())
    );
    assert.strictEqual(nestedClear.toXMLString(), '<a xmlns="urn:e"><b xmlns=""><c/></b></a>');

    // A genuine null uri (from setName('*')) still violates §13.3.5.4 step 1.
    const wildcard = xml`<order/>`;
    wildcard.setName('*');
    assert.throws(() => wildcard.toXMLString(), TypeError);
  });

  it('keeps a comment when ignoreComments is false and matches ToXMLStringList', () => {
    XML.setDefaultNamespace('urn:order');
    XML.setSettings({ ignoreComments: false });
    const list = new XMLList('<a/><!--c-->');
    assert.strictEqual(list.length(), 2);
    assert.strictEqual(list.valueOf(), list);
    assert.strictEqual(
      list.toXMLString(),
      oracleList('<a/><!--c-->', 'urn:order', XML.settings())
    );
    XML.setSettings({ ignoreComments: true });
    assert.strictEqual(new XMLList('<a/><!--c-->').length(), 1);
  });

  it('applies setNamespace and setLocalName, and removeNamespace drops an unused binding', () => {
    XML.setDefaultNamespace('');
    XML.setSettings({ prettyPrinting: false });
    const renamed = xml`<a/>`;
    assert.strictEqual(renamed.setNamespace(new Namespace('http://e')), renamed);
    assert.strictEqual(
      renamed.toXMLString(),
      oracleXml('<a/>', 'http://e', XML.settings())
    );

    XML.setDefaultNamespace('urn:order');
    XML.setSettings({ prettyPrinting: false });
    const element = xml`<a/>`;
    element.setLocalName('item');
    assert.strictEqual(element.localName(), 'item');
    assert.strictEqual(element.namespace().uri, 'urn:order');
    element.addNamespace(new Namespace('p', 'urn:x'));
    assert.ok(element.namespaceDeclarations().some((ns) => ns.prefix === 'p' && ns.uri === 'urn:x'));
    element.removeNamespace(new Namespace('urn:order'));
    assert.ok(element.namespaceDeclarations().some((ns) => ns.uri === 'urn:order'));
    element.removeNamespace('urn:x');
    assert.ok(!element.namespaceDeclarations().some((ns) => ns.uri === 'urn:x'));

    const withId = xml`<a id="1"/>`;
    const attr = withId.attributes().item(0);
    attr.setNamespace(new Namespace('http://a'));
    assert.strictEqual(attr.toXMLString(), '1');
    assert.strictEqual(attr.namespace().uri, 'http://a');
    assert.ok(!withId.inScopeNamespaces().some((ns) => ns.uri === 'http://a'));
    assert.strictEqual(serialiseNode(element.domNode).includes('item'), true);
  });

  it('serialises with a negative prettyIndent', () => {
    XML.setDefaultNamespace('urn:order');
    XML.setSettings({ prettyPrinting: true, prettyIndent: -1 });
    const order = xml`<order><item>Tea</item></order>`;
    assert.strictEqual(
      order.toXMLString(),
      oracleXml('<order><item>Tea</item></order>', 'urn:order', XML.settings())
    );
  });

  it('stamps a prefixed element with that prefix and queries it by QName', () => {
    XML.setDefaultNamespace('urn:order');
    XML.setSettings({ prettyPrinting: false });
    const cac = 'urn:cac';
    const cbc = 'urn:cbc';
    const doc = xml`<Order xmlns:cac=${cac} xmlns:cbc=${cbc}><cac:LineItem><cbc:ID>1</cbc:ID></cac:LineItem></Order>`;
    const lines = doc.descendants(new QName(new Namespace('cac', cac), 'LineItem'));
    assert.strictEqual(lines.length(), 1);
    const line = lines.item(0);
    assert.strictEqual(line.localName(), 'LineItem');
    assert.strictEqual(line.namespace().uri, cac);
    assert.strictEqual(line.ID.toString(), '1');
    assert.strictEqual(line.ID.item(0).namespace().uri, cbc);
    assert.strictEqual(
      doc.toXMLString(),
      '<Order xmlns="urn:order" xmlns:cac="' + cac + '" xmlns:cbc="' + cbc +
        '"><cac:LineItem><cbc:ID>1</cbc:ID></cac:LineItem></Order>'
    );
  });

  it('rejects an unbound namespace prefix', () => {
    XML.setDefaultNamespace('urn:order');
    assert.throws(() => xml`<Order><cac:LineItem/></Order>`, /unbound namespace prefix/);
  });
});
