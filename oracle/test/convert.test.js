'use strict';

/**
 * ECMA-357 2nd Edition §9.4 and the in-scope rows of §10.1, §10.3, §10.4, §10.5, and §10.6.
 *
 * @proof dafny/Convert.dfy#anyname
 * @proof dafny/Convert.dfy#AttributeNameToString
 * @proof dafny/Convert.dfy#ToXMLDispatch
 * @proof dafny/Convert.dfy#ToXMLListDispatch
 * @proof dafny/Convert.dfy#ToAttributeNameDispatch
 * @proof dafny/Convert.dfy#ToXMLName
 * @proof dafny/Convert.dfy#ToXMLNameString
 */

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const oracle = require('../e4x-core.js');
const h = require('./helpers');

const { _dafny, E4XTypes, E4XConvert, E4XScope, E4XStatements } = oracle;
const C = E4XConvert.__default;
const Stmt = E4XStatements.__default;
const Frame = E4XScope.ScopeFrame;
const N = E4XConvert.NameInput;
const Tx = E4XConvert.ToXmlArg;
const Tl = E4XConvert.ToXmlListArg;
const ds = s => _dafny.Seq.UnicodeFromString(s);
const none = () => E4XTypes.Option.create_None();
const some = v => E4XTypes.Option.create_Some(v);

function qname(uri, local) {
  const u = uri === null ? none() : some(ds(uri));
  return E4XTypes.QName.create_QName(u, ds(local));
}

function qUri(q) { return h.dafnyStringOption(q.uri); }
function qLocal(q) { return h.dafnyStr(q.localName); }

describe('§9.4 AnyName and §10.1 AttributeName ToString', () => {
  it('has one anyname value, and AttributeName toString prefixes the QName spelling', () => {
    assert.strictEqual(C.anyname().is_AnyName, true);
    const star = qname(null, '*');
    const empty = qname('', 'id');
    const named = qname('http://e', 'id');
    assert.strictEqual(h.dafnyStr(C.AttributeNameToString(star)), '@*::*');
    assert.strictEqual(h.dafnyStr(C.AttributeNameToString(empty)), '@id');
    assert.strictEqual(h.dafnyStr(C.AttributeNameToString(named)), '@http://e::id');
  });
});

describe('§10.3 ToXML', () => {
  const node = () => h.makeText(oracle, 'z');

  it('returns an XML value and a one-item list, and throws for the other in-scope rows', () => {
    const text = node();
    const xml = C.ToXMLDispatch(Tx.create_ToXmlNode(text));
    assert.strictEqual(xml.is_ToXmlValue, true);
    assert.strictEqual(h.dafnyStr(xml.node.value), 'z');

    const one = C.ToXMLDispatch(Tx.create_ToXmlItems(_dafny.Seq.of(text)));
    assert.strictEqual(one.is_ToXmlValue, true);
    assert.strictEqual(h.dafnyStr(one.node.value), 'z');

    assert.strictEqual(C.ToXMLDispatch(Tx.create_ToXmlItems(_dafny.Seq.of())).is_ToXmlTypeError, true);
    assert.strictEqual(
      C.ToXMLDispatch(Tx.create_ToXmlItems(_dafny.Seq.of(text, h.makeText(oracle, 'y')))).is_ToXmlTypeError,
      true
    );
    assert.strictEqual(C.ToXMLDispatch(Tx.create_ToXmlUndefined()).is_ToXmlTypeError, true);
    assert.strictEqual(C.ToXMLDispatch(Tx.create_ToXmlNull()).is_ToXmlTypeError, true);
    assert.strictEqual(C.ToXMLDispatch(Tx.create_ToXmlOtherObject()).is_ToXmlTypeError, true);
  });
});

describe('§10.4 ToXMLList', () => {
  it('wraps XML in a one-item list, returns an XMLList, and throws otherwise', () => {
    const text = h.makeText(oracle, 'z');
    const wrapped = C.ToXMLListDispatch(Tl.create_ToXmlListXml(text));
    assert.strictEqual(wrapped.is_ToXmlListValue, true);
    assert.strictEqual(wrapped.items.length, 1);
    assert.strictEqual(h.dafnyStr(wrapped.items[0].value), 'z');

    const list = _dafny.Seq.of(text, h.makeComment(oracle, 'c'));
    const same = C.ToXMLListDispatch(Tl.create_ToXmlListItems(list));
    assert.strictEqual(same.is_ToXmlListValue, true);
    assert.strictEqual(same.items.length, 2);
    assert.strictEqual(h.dafnyStr(same.items[1].value), 'c');

    assert.strictEqual(C.ToXMLListDispatch(Tl.create_ToXmlListUndefined()).is_ToXmlListTypeError, true);
    assert.strictEqual(C.ToXMLListDispatch(Tl.create_ToXmlListNull()).is_ToXmlListTypeError, true);
    assert.strictEqual(C.ToXMLListDispatch(Tl.create_ToXmlListOtherObject()).is_ToXmlListTypeError, true);
  });
});

describe('§10.5 ToAttributeName', () => {
  it('throws, copies a QName, and sends AnyName, XML, and XMLList through §10.5.1', () => {
    assert.strictEqual(C.ToAttributeNameDispatch(N.create_UndefinedName()).is_AttrTypeError, true);
    assert.strictEqual(C.ToAttributeNameDispatch(N.create_NullName()).is_AttrTypeError, true);
    assert.strictEqual(C.ToAttributeNameDispatch(N.create_BooleanName()).is_AttrTypeError, true);
    assert.strictEqual(C.ToAttributeNameDispatch(N.create_NumberName()).is_AttrTypeError, true);

    const kept = C.ToAttributeNameDispatch(N.create_QNameName(qname('http://e', 'id')));
    assert.strictEqual(kept.is_AttrValue, true);
    assert.strictEqual(qUri(kept.name), 'http://e');
    assert.strictEqual(qLocal(kept.name), 'id');

    const attr = C.ToAttributeNameDispatch(N.create_AttributeNameValue(qname('', 'id')));
    assert.strictEqual(qUri(attr.name), '');
    assert.strictEqual(qLocal(attr.name), 'id');

    const star = C.ToAttributeNameDispatch(C.anyname());
    assert.strictEqual(qUri(star.name), '');
    assert.strictEqual(qLocal(star.name), '*');

    const fromXml = C.ToAttributeNameDispatch(N.create_XmlName(h.makeText(oracle, 'id')));
    assert.strictEqual(qUri(fromXml.name), '');
    assert.strictEqual(qLocal(fromXml.name), 'id');

    const fromList = C.ToAttributeNameDispatch(
      N.create_ListName(_dafny.Seq.of(h.makeText(oracle, '@'), h.makeText(oracle, 'id')))
    );
    assert.strictEqual(qLocal(fromList.name), '@id');
    assert.strictEqual(qUri(fromList.name), '');
  });
});

describe('§10.6 ToXMLName', () => {
  function chainWith(uri) {
    const prefix = uri === '' ? some(ds('')) : none();
    const ns = E4XTypes.Namespace.create_Namespace(ds(uri), prefix);
    return _dafny.Seq.of(Frame.create_CarriesDefault(ns));
  }

  function fromString(s, chain = Stmt.InitialScopeChain()) {
    return C.ToXMLName(N.create_StringName(ds(s)), chain);
  }

  it('throws on a canonical index, keeps *, and builds an attribute after @', () => {
    const named = chainWith('http://e');
    assert.strictEqual(fromString('0', named).is_XmlNameTypeError, true);
    assert.strictEqual(fromString('1').is_XmlNameTypeError, true);
    assert.strictEqual(C.ToXMLName(N.create_UndefinedName()).is_XmlNameTypeError, true);
    assert.strictEqual(C.ToXMLName(N.create_NullName()).is_XmlNameTypeError, true);
    assert.strictEqual(C.ToXMLName(N.create_BooleanName()).is_XmlNameTypeError, true);
    assert.strictEqual(C.ToXMLName(N.create_NumberName()).is_XmlNameTypeError, true);

    const star = fromString('*', named);
    assert.strictEqual(star.is_XmlNameQName, true);
    assert.strictEqual(qUri(star.q), null);
    assert.strictEqual(qLocal(star.q), '*');

    const any = C.ToXMLName(C.anyname(), named);
    assert.strictEqual(any.is_XmlNameQName, true);
    assert.strictEqual(qUri(any.q), null);
    assert.strictEqual(qLocal(any.q), '*');

    const at = fromString('@id', named);
    assert.strictEqual(at.is_XmlNameAttribute, true);
    assert.strictEqual(qUri(at.name), '');
    assert.strictEqual(qLocal(at.name), 'id');

    const atIndex = fromString('@1');
    assert.strictEqual(atIndex.is_XmlNameAttribute, true);
    assert.strictEqual(qLocal(atIndex.name), '1');
    assert.strictEqual(qUri(atIndex.name), '');
  });

  it('builds new QName(s) from the walked uri, including non-canonical numeric spellings (§10.6.1)', () => {
    const initial = Stmt.InitialScopeChain();
    const foo = fromString('foo', initial);
    assert.strictEqual(foo.is_XmlNameQName, true);
    assert.strictEqual(qLocal(foo.q), 'foo');
    assert.strictEqual(qUri(foo.q), '');

    const empty = fromString('', initial);
    assert.strictEqual(empty.is_XmlNameQName, true);
    assert.strictEqual(qLocal(empty.q), '');
    assert.strictEqual(qUri(empty.q), '');

    const padded = fromString('00', chainWith('http://e'));
    assert.strictEqual(padded.is_XmlNameQName, true);
    assert.strictEqual(qLocal(padded.q), '00');
    assert.strictEqual(qUri(padded.q), 'http://e');

    const inner = fromString('item', _dafny.Seq.of(
      chainWith('http://inner')[0],
      chainWith('http://outer')[0]
    ));
    assert.strictEqual(qUri(inner.q), 'http://inner');
    assert.strictEqual(qLocal(inner.q), 'item');

    const skipped = fromString('item', _dafny.Seq.of(
      Frame.create_NoDefaultNamespace(),
      chainWith('http://outer')[0]
    ));
    assert.strictEqual(qUri(skipped.q), 'http://outer');

    for (const spelling of ['1.0', '0x10', '1e2', '4294967296']) {
      const resolved = fromString(spelling, chainWith('http://e'));
      assert.strictEqual(resolved.is_XmlNameQName, true, spelling);
      assert.strictEqual(qLocal(resolved.q), spelling, spelling);
      assert.strictEqual(qUri(resolved.q), 'http://e', spelling);
    }
    assert.strictEqual(qUri(fromString('element', chainWith('http://e')).q), 'http://e');
  });

  it('converts XML and XMLList by ToString, and returns a QName or AttributeName unchanged', () => {
    const chain = Stmt.InitialScopeChain();
    const star = C.ToXMLName(N.create_XmlName(h.makeText(oracle, '*')), chain);
    assert.strictEqual(star.is_XmlNameQName, true);
    assert.strictEqual(qLocal(star.q), '*');
    assert.strictEqual(qUri(star.q), null);

    const indexed = C.ToXMLName(N.create_XmlName(h.makeText(oracle, '0')), chain);
    assert.strictEqual(indexed.is_XmlNameTypeError, true);

    const named = C.ToXMLName(N.create_XmlName(
      h.makeElement(oracle, 'p', [h.makeText(oracle, '@id')], [])
    ), chain);
    assert.strictEqual(named.is_XmlNameAttribute, true);
    assert.strictEqual(qLocal(named.name), 'id');

    const markup = C.ToXMLName(N.create_XmlName(
      h.makeElement(oracle, 'p', [h.makeElement(oracle, 'c', [], [])], [])
    ), chainWith('http://e'));
    assert.strictEqual(markup.is_XmlNameQName, true);
    assert.strictEqual(qUri(markup.q), 'http://e');
    assert.strictEqual(qLocal(markup.q).startsWith('<'), true);

    const listStar = C.ToXMLName(N.create_ListName(_dafny.Seq.of(h.makeText(oracle, '*'))), chain);
    assert.strictEqual(listStar.is_XmlNameQName, true);
    const listJoin = C.ToXMLName(N.create_ListName(_dafny.Seq.of(
      h.makeText(oracle, 'a'), h.makeText(oracle, 'b')
    )), chain);
    assert.strictEqual(listJoin.is_XmlNameQName, true);
    assert.strictEqual(qLocal(listJoin.q), 'ab');
    assert.strictEqual(qUri(listJoin.q), '');

    const q = C.ToXMLName(N.create_QNameName(qname('http://e', 'id')));
    assert.strictEqual(q.is_XmlNameQName, true);
    assert.strictEqual(qUri(q.q), 'http://e');
    assert.strictEqual(qLocal(q.q), 'id');

    const attr = C.ToXMLName(N.create_AttributeNameValue(qname(null, 'id')));
    assert.strictEqual(attr.is_XmlNameAttribute, true);
    assert.strictEqual(qUri(attr.name), null);
    assert.strictEqual(qLocal(attr.name), 'id');
  });
});

describe('Refinement: Convert.dfy and valueOf against @e5x/runtime', () => {
  const { XML, XMLList, QName, xml, setDefaultNamespace } = require('../../packages/runtime/src/node');
  const { E4XListPrototype } = oracle;
  const LP = E4XListPrototype.__default;

  it('Refinement: XML.prototype.valueOf and XMLList.prototype.valueOf return self', () => {
    const dafnyNode = h.makeElement(oracle, 'item', [h.makeText(oracle, 'v')], []);
    const dafnyList = _dafny.Seq.of(dafnyNode);
    const rtXml = xml`<item>v</item>`;
    const rtList = new XMLList([rtXml]);

    assert.strictEqual(rtXml.valueOf(), rtXml);
    assert.strictEqual(rtList.valueOf(), rtList);
    assert.strictEqual(rtList.valueOf().length(), LP.valueOf(dafnyList).length);
  });

  it('Refinement: ToXML and ToXMLList dispatch agree with new XML / new XMLList', () => {
    const rtXml = xml`<item>z</item>`;
    const rtList = new XMLList([rtXml]);

    const dText = h.makeText(oracle, 'z');
    const dFromXml = C.ToXMLDispatch(Tx.create_ToXmlNode(dText));
    const dFromList = C.ToXMLListDispatch(Tl.create_ToXmlListXml(dText));
    assert.strictEqual(dFromXml.is_ToXmlValue, true);
    assert.strictEqual(dFromList.is_ToXmlListValue, true);
    assert.strictEqual(rtXml.toString(), h.dafnyStr(dFromXml.node.value));
    assert.strictEqual(rtList.length(), dFromList.items.length);

    // Invalid inputs on XMLList throw TypeError; new XML(null) yields empty text per §13.4.2
    assert.strictEqual(C.ToXMLDispatch(Tx.create_ToXmlNull()).is_ToXmlTypeError, true);
    assert.strictEqual(new XML(null).nodeKind(), 'text');
    assert.strictEqual(new XML(null).toString(), '');
    assert.strictEqual(C.ToXMLListDispatch(Tl.create_ToXmlListOtherObject()).is_ToXmlListTypeError, true);
    assert.throws(() => new XMLList(/** @type {any} */ ({})), TypeError);
  });

  it('Refinement: ToXMLName with default namespace matches runtime QName construction', () => {
    setDefaultNamespace('http://e');
    try {
      const ns = E4XTypes.Namespace.create_Namespace(ds('http://e'), none());
      const chain = _dafny.Seq.of(Frame.create_CarriesDefault(ns));
      const dRes = C.ToXMLName(N.create_StringName(ds('item')), chain);
      const rQ = new QName('item');
      assert.strictEqual(dRes.is_XmlNameQName, true);
      assert.strictEqual(rQ.uri, qUri(dRes.q));
      assert.strictEqual(rQ.localName, qLocal(dRes.q));
    } finally {
      setDefaultNamespace('');
    }
  });

  it('Refinement: uint32 index boundary (ECMA-357 §10.6.1 step 1 / ECMA-262 §7.1.7 ToUint32)', () => {
    const chain = Stmt.InitialScopeChain();
    const { parsePropertyKey } = require('../../packages/runtime/src/XML');
    const T = E4XTypes.__default;

    // 2^32 - 1 is a valid uint32 array index (rejected by ToXMLName, accepted as numeric key)
    assert.strictEqual(T.IsNonNegativeIntString(ds('4294967295')), true);
    assert.deepStrictEqual(parsePropertyKey('4294967295'), { kind: 'numeric', index: 4294967295 });
    assert.strictEqual(C.ToXMLName(N.create_StringName(ds('4294967295')), chain).is_XmlNameTypeError, true);

    // 2^32 is NOT a uint32 index (ToString(ToUint32("4294967296")) == "0" != "4294967296")
    assert.strictEqual(T.IsNonNegativeIntString(ds('4294967296')), false);
    assert.deepStrictEqual(parsePropertyKey('4294967296'), { kind: 'child', localName: '4294967296' });
    const over = C.ToXMLName(N.create_StringName(ds('4294967296')), chain);
    assert.strictEqual(over.is_XmlNameQName, true);
    assert.strictEqual(qLocal(over.q), '4294967296');
    assert.strictEqual(qUri(over.q), '');

    // Runtime XML.prototype.replace rejects out-of-range uint32 number 4294967296,
    // treats string "4294967296" as a non-matching QName per §13.4.4.32 step 5 (no-op),
    // and accepts valid uint32 index 4294967295 (appending at length).
    const root = xml`<root><a/></root>`;
    assert.throws(() => root.replace(4294967296, 'x'), TypeError);
    assert.strictEqual(root.replace('4294967296', 'x'), root);
    assert.strictEqual(root.children().length(), 1);
    assert.strictEqual(root.replace(4294967295, 'x'), root);
    assert.strictEqual(root.children().length(), 2);
  });
});

