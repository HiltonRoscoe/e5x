'use strict';

/**
 * Navigation methods against the proved accessors, internal methods, and for-in.
 *
 * @proof dafny/Accessors.dfy#DescendantsByIdent
 * @proof dafny/Accessors.dfy#FilterAccessor
 * @proof dafny/Internal.dfy#ChildIndex
 * @proof dafny/Internal.dfy#Contains
 * @proof dafny/Internal.dfy#Copy
 * @proof dafny/Prototype.dfy#attribute
 * @proof dafny/Heap.dfy#ChildIndex
 * @proof dafny/Heap.dfy#ParentOf
 * @proof dafny/Heap.dfy#ListParent
 * @proof dafny/Statements.dfy#ForIn
 * @proof dafny/Statements.dfy#ForEach
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const { parseHTML, DOMParser } = require('linkedom');
const oracle = require('../../../oracle/e4x-core.js');
const h = require('../../../oracle/test/helpers');
const {
  xml, XML, XMLList, QName, Namespace,
  setDOMParser, setOwnerDocument, createElement, serialiseNode, forEachValues
} = require('../src/index');

const {
  _dafny, E4XTypes, E4XToXml, E4XSettings, E4XInternal, E4XPrototype,
  E4XAccessors, E4XConvert, E4XStatements, E4XSerialise
} = oracle;
const ToXml = E4XToXml.__default;
const I = E4XInternal.__default;
const P = E4XPrototype.__default;
const Acc = E4XAccessors.__default;
const Stmt = E4XStatements.__default;
const S = E4XSerialise.__default;
const DX = E4XAccessors.DescBase;
const FT = E4XAccessors.FilterTest;
const FB = E4XAccessors.FilterBase;
const EB = E4XStatements.EnumBase;
const NI = E4XConvert.NameInput;
const Arg = E4XInternal.ContainsArg;
const ds = (s) => _dafny.Seq.UnicodeFromString(s);
const none = () => E4XTypes.Option.create_None();
const some = (v) => E4XTypes.Option.create_Some(v);
const KINDS = ['element', 'attribute', 'text', 'comment', 'processing-instruction'];

const SOURCE = '<order id="1"><item>Tea</item></order>';

function oracleNode(source) {
  const parsed = ToXml.ToXMLFromString(ds(source), ds(''), E4XSettings.__default.DefaultSettings());
  assert.strictEqual(parsed.is_ToXmlNode, true, source);
  return parsed.node;
}

function qname(uri, local) {
  const u = uri === null ? none() : some(ds(uri));
  return E4XTypes.QName.create_QName(u, ds(local));
}

function fingerOracle(node) {
  const name = h.dafnyQNameOption(node.name);
  return {
    kind: KINDS[node.kind['$tag']],
    local: name ? name.localName : null,
    value: h.dafnyStr(node.value)
  };
}

function localOfOracle(node) {
  const name = h.dafnyQNameOption(node.name);
  return name ? name.localName : null;
}

function fingerRuntime(xmlNode) {
  const kind = xmlNode.nodeKind();
  return {
    kind,
    local: xmlNode.localName(),
    value: kind === 'element' ? '' : xmlNode.toString()
  };
}

function oracleDescendants(node, ident, chain = Stmt.InitialScopeChain()) {
  const outcome = Acc.DescendantsByIdent(DX.create_DescXml(node), ds(ident), chain);
  assert.strictEqual(outcome.is_DescNodes, true, ident);
  return [...outcome.items].map(fingerOracle);
}

describe('navigation', () => {
  before(() => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    setOwnerDocument(document);
    setDOMParser(DOMParser);
    XML.setDefaultNamespace('');
    XML.setSettings();
  });

  it('matches the oracle descendant, attribute, and child walks', () => {
    const order = xml`<order id="1"><item>Tea</item></order>`;
    const node = oracleNode(SOURCE);

    assert.deepStrictEqual(
      order.descendants().toArray().map(fingerRuntime),
      oracleDescendants(node, '*')
    );
    assert.deepStrictEqual(
      order.descendants('*').toArray().map(fingerRuntime),
      oracleDescendants(node, '*')
    );
    assert.deepStrictEqual(
      order.descendants('@id').toArray().map(fingerRuntime),
      oracleDescendants(node, '@id')
    );
    assert.deepStrictEqual(
      order.descendants(new QName(null, 'item')).toArray().map(fingerRuntime),
      [...Acc.DescendantsByProperty(
        DX.create_DescXml(node),
        NI.create_QNameName(qname(null, 'item'))
      ).items].map(fingerOracle)
    );

    const attrs = P.attribute(node, ds('id'));
    assert.strictEqual(order.attribute('id').length(), attrs.length);
    assert.strictEqual(order.attributes().toString(), '1');

    const at0 = I.ChildIndex(node, ds('0'));
    assert.strictEqual(order.child('0').length(), at0.length);
    assert.strictEqual(order.child('0').item(0).localName(), h.dafnyQNameOption(at0[0].name).localName);
    assert.strictEqual(order.child('1').length(), I.ChildIndex(node, ds('3')).length);
  });

  it('resolves plain names and non-canonical numeric spellings through the walked uri (§10.6.1)', () => {
    XML.setDefaultNamespace('');
    const order = new XML(SOURCE);
    assert.strictEqual(order.descendants('item').toString(), 'Tea');
    assert.strictEqual(order.descendants('item').item(0).name().uri, '');
    assert.strictEqual(order.attribute('id').toString(), '1');
    assert.strictEqual(order.descendants('00').length(), 0);
    assert.strictEqual(order.descendants('').length(), 0);
    assert.throws(() => order.descendants('0'), TypeError, 'canonical integer');
    assert.strictEqual(order.descendants('1.0').length(), 0);
    assert.strictEqual(order.descendants('0x10').length(), 0);
    assert.strictEqual(order.descendants('1e2').length(), 0);
    assert.throws(() => order.descendants(true), TypeError);
    assert.strictEqual(order.child('item').toString(), 'Tea');
    assert.strictEqual(order.child('*').length(), 1);
    assert.strictEqual(order.child('@id').toString(), '1');
    assert.strictEqual(order.child('01').length(), 0);
    assert.strictEqual(order.child('1.0').length(), 0);
    assert.strictEqual(order.elements('1.0').length(), 0);
    assert.strictEqual(order.processingInstructions('1.0').length(), 0);
    assert.strictEqual(order.hasOwnProperty('1.0'), false);
    assert.throws(() => order.attribute(1), TypeError, 'string or QName attribute name');

    // §13.3.2 step 7.a: 2-arg QName accepts a QName as namespace operand
    const qBase = new QName('urn:order', 'soap');
    const qFromQ = new QName(qBase, 'Body');
    assert.strictEqual(qFromQ.uri, 'urn:order');
    assert.strictEqual(qFromQ.localName, 'Body');
    const qFromNullQ = new QName(new QName(null, 'x'), 'y');
    assert.strictEqual(qFromNullQ.uri, 'null');
    assert.strictEqual(qFromNullQ.localName, 'y');

    XML.setDefaultNamespace('urn:order');
    try {
      const named = new XML(SOURCE);
      assert.strictEqual(named.descendants('item').toString(), 'Tea');
      assert.strictEqual(named.descendants('item').item(0).name().uri, 'urn:order');
      assert.strictEqual(named.descendants('element').length(), 0);
      const list = new XMLList([named]);
      assert.strictEqual(list.descendants('item').toString(), 'Tea');
    } finally {
      XML.setDefaultNamespace('');
    }
  });

  it('finds the item by descendants and by filter', () => {
    const order = new XML(SOURCE);
    assert.strictEqual(order.descendants(new QName(null, 'item')).toString(), 'Tea');
    assert.strictEqual(order.children().filter({ localName: 'item' }).toString(), 'Tea');
    assert.strictEqual(order.filter({ localName: 'item' }).length(), 0);
    assert.strictEqual(order.filter({ localName: 'order' }).length(), 1);
    assert.strictEqual(order.children().filter({ kind: 'element' }).length(), 1);
    assert.strictEqual(order.children().filter({ true: true }).length(), 1);
    assert.strictEqual(order.filter({ attr: 'id', equals: '1' }).length(), 1);
    assert.strictEqual(order.filter({ not: { attr: 'id', equals: '2' } }).length(), 1);
    assert.strictEqual(order.filter({ hasOwn: '@id' }).length(), 1);
    assert.strictEqual(order.filter({ path: [{ child: 'item' }], lengthOp: '==', value: 1 }).length(), 1);
    assert.strictEqual(order.children().filter({ false: true }).length(), 0);
    assert.throws(() => order.filter((node) => node), TypeError, 'for...of');
    assert.strictEqual(order.filter({ child: 'item', equals: 'Tea' }).length(), 1);
    assert.strictEqual(order.filter({ child: 'item', equals: 'Tea' }).item(0).localName(), 'order');
    assert.strictEqual(order.filter({ child: 'item', equals: 'Coffee' }).length(), 0);

    const two = new XML('<order><item>Tea</item><item>Tea</item></order>');
    assert.strictEqual(two.filter({ child: 'item', equals: 'Tea' }).length(), 0);
    const nested = new XML('<order><item><b>Tea</b></item></order>');
    assert.strictEqual(nested.filter({ child: 'item', equals: 'Tea' }).length(), 0);
    const item = order.children().item(0);
    assert.strictEqual(item.filter({ child: '*', equals: 'Tea' }).length(), 1);

    const tea = new XML('<order><item>Tea</item></order>');
    const coffee = new XML('<order><item>Coffee</item></order>');
    const orders = new XMLList([tea, coffee]);
    const matched = orders.filter({ child: 'item', equals: 'Tea' });
    assert.strictEqual(matched.length(), 1);
    assert.strictEqual(matched.item(0).children().toString(), 'Tea');

    assert.throws(() => order.filter({ child: '0', equals: 'Tea' }), TypeError);
    assert.throws(() => order.filter({ child: '@id', equals: '1' }), TypeError);
    assert.throws(() => order.filter({ child: 'item', equals: 'Tea', extra: true }), TypeError);

    const node = oracleNode(SOURCE);
    const oracleFilter = Acc.FilterAccessor(
      Stmt.InitialScopeChain(),
      FB.create_FilterXml(node),
      FT.create_FilterLocalName(ds('order'))
    );
    assert.strictEqual(oracleFilter.items.length, order.filter({ localName: 'order' }).length());
  });

  it('reports parent, childIndex, and list disagreement', () => {
    const order = new XML(SOURCE);
    const item = order.child('0').item(0);
    const text = item.child('0').item(0);
    const id = order.attributes().item(0);

    assert.strictEqual(order.parent(), null);
    assert.strictEqual(order.childIndex(), -1);
    assert.strictEqual(item.parent().localName(), 'order');
    assert.strictEqual(item.childIndex(), 0);
    assert.strictEqual(text.parent().localName(), 'item');
    assert.strictEqual(id.parent().localName(), 'order');
    assert.strictEqual(id.childIndex(), -1);

    assert.strictEqual(order.item.parent().localName(), 'order');
    assert.strictEqual(new XMLList().parent(), undefined);
    assert.strictEqual(new XMLList('<a/><b/>').parent(), null);
    const mixed = new XMLList([order, item]);
    assert.strictEqual(mixed.parent(), undefined);
  });

  it('compares contains with the oracle for a string, an XML value, and a list', () => {
    const order = new XML(SOURCE);
    const item = order.child('0').item(0);
    const text = item.child('0').item(0);
    const node = oracleNode('<item>Tea</item>');

    assert.strictEqual(item.contains('Tea'), I.Contains(node, Arg.create_ArgString(ds('Tea'))));
    assert.strictEqual(item.contains('no'), I.Contains(node, Arg.create_ArgString(ds('no'))));
    assert.strictEqual(order.contains('Tea'), false);
    assert.strictEqual(text.contains(item), true);
    assert.strictEqual(item.contains(text), true);
    assert.strictEqual(item.contains(order.item), true);
    assert.strictEqual(order.contains(order.item), false);
    assert.strictEqual(order.item.contains('Tea'), true);
    assert.strictEqual(order.item.contains(item), true);
    assert.strictEqual(new XMLList().contains(item), false);
    assert.throws(() => item.contains(1), TypeError, 'string');
  });

  it('copies a parented node into a template and into createElement', () => {
    const order = new XML(SOURCE);
    const item = order.child('0').item(0);
    item.addNamespace(new Namespace('p', 'urn:x'));

    const copied = item.copy();
    const node = oracleNode('<item>Tea</item>');
    assert.strictEqual(serialiseNode(copied.domNode), h.dafnyStr(S.ToXMLString(I.Copy(node))));
    assert.strictEqual(copied.parent(), null);
    assert.notStrictEqual(copied.domNode, item.domNode);
    assert.strictEqual(item.parent().localName(), 'order');
    assert.strictEqual(copied.inScopeNamespaces()[0].uri, 'urn:x');
    assert.strictEqual(item.inScopeNamespaces()[0].uri, 'urn:x');

    const boxed = xml`<box>${item}</box>`;
    assert.strictEqual(item.parent().localName(), 'order');
    assert.strictEqual(boxed.child('0').toString(), 'Tea');
    assert.notStrictEqual(boxed.child('0').item(0).domNode, item.domNode);

    const built = createElement('box', null, item);
    assert.strictEqual(item.parent().localName(), 'order');
    assert.strictEqual(built.child('0').toString(), 'Tea');
    assert.notStrictEqual(built.child('0').item(0).domNode, item.domNode);

    const listCopy = order.item.copy();
    assert.strictEqual(listCopy.toString(), 'Tea');
    assert.strictEqual(listCopy.item(0).parent(), null);
  });

  it('enumerates for-in names and the proved property tests', () => {
    const order = new XML(SOURCE);
    const node = oracleNode(SOURCE);
    const names = Stmt.ForIn(EB.create_EnumXml(node));
    assert.deepStrictEqual(
      order.propertyNames(),
      [...names.names].map((s) => h.dafnyStr(s))
    );
    assert.deepStrictEqual(order.item.propertyNames(), ['0']);
    assert.deepStrictEqual(new XMLList('<a/><b/>').propertyNames(), ['0', '1']);
    assert.deepStrictEqual(new XMLList().propertyNames(), []);

    assert.strictEqual(order.propertyIsEnumerable('0'), I.PropertyIsEnumerable(E4XTypes.__default.ParsePropertyKey(ds('0'))));
    assert.strictEqual(order.propertyIsEnumerable('1'), false);
    assert.strictEqual(order.propertyIsEnumerable('item'), false);
    assert.strictEqual(order.hasOwnProperty('item'), I.HasOwnPropertyInstance(node, E4XTypes.__default.ParsePropertyKey(ds('item'))));
    assert.strictEqual(order.hasOwnProperty('missing'), false);
    assert.strictEqual(order.hasOwnProperty('0'), true);
    assert.strictEqual(new XMLList('<a/><b/>').propertyIsEnumerable('1'), true);
    assert.strictEqual(new XMLList('<a/><b/>').propertyIsEnumerable('2'), false);
    assert.strictEqual(new XMLList('<a/><b/>').propertyIsEnumerable('title'), false);
    assert.strictEqual(order.propertyIsEnumerable(0), true);
    assert.strictEqual(order.propertyIsEnumerable(1), false);
    assert.strictEqual(new XMLList('<a/><b/>').propertyIsEnumerable(1), true);
    assert.throws(() => order.propertyIsEnumerable(true), TypeError);
  });

  it('enumerates for-each values, not children', () => {
    const order = new XML(SOURCE);
    const node = oracleNode(SOURCE);
    const values = Stmt.ForEach(EB.create_EnumXml(node));
    assert.strictEqual(values.is_EnumValues, true);
    const seq = forEachValues(order);
    assert.deepStrictEqual(seq.map(fingerRuntime), [...values.items].map(fingerOracle));
    assert.strictEqual(seq.length, 1);
    assert.strictEqual(seq[0].localName(), 'order');
    assert.strictEqual(seq[0].children().toString(), 'Tea');

    const parsed = ToXml.ToXMLListFromString(
      ds('<a/><b/>'),
      ds(''),
      E4XSettings.__default.DefaultSettings()
    );
    assert.strictEqual(parsed.is_ToXmlList, true);
    const listed = Stmt.ForEach(EB.create_EnumList(parsed.nodes));
    assert.strictEqual(listed.is_EnumValues, true);
    assert.deepStrictEqual(
      [...listed.items].map(localOfOracle),
      forEachValues(new XMLList('<a/><b/>')).map((item) => item.localName())
    );
    assert.deepStrictEqual(forEachValues(new XMLList()).map((item) => item.localName()), []);
    assert.strictEqual(Stmt.ForEach(EB.create_EnumList(_dafny.Seq.of())).items.length, 0);
    assert.strictEqual(Stmt.ForEach(EB.create_EnumOther()).is_EnumTypeError, true);

    assert.throws(() => forEachValues(1), TypeError);
    assert.throws(() => forEachValues('Tea'), TypeError);
    assert.throws(() => forEachValues(null), TypeError);
    assert.throws(() => forEachValues([]), TypeError);
    assert.throws(() => forEachValues(new QName(null, 'item')), TypeError);
  });

  it('does not append list items when those items are the named descendants', () => {
    const list = new XMLList('<item>Tea</item><item>Cake</item>');
    assert.strictEqual(list.descendants(new QName(null, 'item')).length(), 0);
    assert.strictEqual(list.descendants().length(), 2);
    assert.strictEqual(list.attribute('id').length(), 0);
    assert.strictEqual(list.child('0').toString(), 'TeaCake');
  });
});
