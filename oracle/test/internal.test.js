'use strict';

/**
 * ECMA-357 2nd Edition internal methods in dafny/Internal.dfy.
 *
 * @proof dafny/Internal.dfy#DeepCopy
 * @proof dafny/Internal.dfy#Descendants
 * @proof dafny/Internal.dfy#ContentEquals
 * @proof dafny/Internal.dfy#XmlEqual
 * @proof dafny/Internal.dfy#DeleteByIndex
 * @proof dafny/Internal.dfy#ListEquals
 * @proof dafny/Internal.dfy#Contains
 * @proof dafny/Internal.dfy#ListContains
 * @proof dafny/Internal.dfy#AppendXml
 * @proof dafny/Internal.dfy#ChildIndex
 * @proof dafny/Internal.dfy#ChildIndexList
 * @proof dafny/Internal.dfy#NormalizeList
 */

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const BigNumber = require('bignumber.js');
const oracle = require('../e4x-core.js');
const h = require('./helpers');

const { _dafny, E4XTypes, E4XPrototype, E4XSerialise, E4XInternal } = oracle;
const T = E4XTypes.__default;
const P = E4XPrototype.__default;
const S = E4XSerialise.__default;
const I = E4XInternal.__default;
const ds = s => _dafny.Seq.UnicodeFromString(s);

function localNameOf(node) {
  return h.dafnyStringOption(P.localName(node));
}

describe('§9.1.1.7 [[DeepCopy]] and §13.4.4.11 copy()', () => {
  it('rebuilding the tree yields the same value', () => {
    const title = h.makeElement(oracle, 'title', [h.makeText(oracle, 'E')], []);
    const book = h.makeElement(oracle, 'book', [title], [h.makeAttr(oracle, 'id', 'a')]);
    const copied = I.DeepCopy(book);
    assert.strictEqual(h.dafnyStr(S.ToXMLString(copied)), h.dafnyStr(S.ToXMLString(book)));
    assert.strictEqual(h.dafnyStr(S.ToXMLString(I.Copy(book))), h.dafnyStr(S.ToXMLString(book)));
  });
});

describe('§9.1.1.8 [[Descendants]] and §13.4.4.12 descendants()', () => {
  const title = () => h.makeElement(oracle, 'title', [h.makeText(oracle, 'E')], []);
  const chapter = () => h.makeElement(oracle, 'chapter', [
    h.makeElement(oracle, 'title', [h.makeText(oracle, 'F')], [])
  ], []);
  const book = () => h.makeElement(oracle, 'book', [title(), chapter()], [
    h.makeAttr(oracle, 'id', 'a')
  ]);

  it('omitted name walks every descendant in document order, not the node itself', () => {
    const list = I.DescendantsMethod(book(), E4XTypes.Option.create_None());
    const names = [...list].map(localNameOf);
    assert.deepStrictEqual(names, ['title', null, 'chapter', 'title', null]);
    assert.strictEqual(list.length, 5);
  });

  it('a named query returns only matching element descendants', () => {
    const list = I.Descendants(book(), T.ParsePropertyKey(ds('title')));
    assert.strictEqual(list.length, 2);
    assert.strictEqual(localNameOf(list[0]), 'title');
    assert.strictEqual(localNameOf(list[1]), 'title');
  });

  it('an attribute name returns matching attributes and does not append elements', () => {
    const list = I.Descendants(book(), T.ParsePropertyKey(ds('@id')));
    assert.strictEqual(list.length, 1);
    assert.strictEqual(localNameOf(list[0]), 'id');
  });

  it('XMLList [[Descendants]] queries element items only', () => {
    const list = _dafny.Seq.of(book(), h.makeText(oracle, 'z'));
    const found = I.ListDescendants(list, T.ParsePropertyKey(ds('chapter')));
    assert.strictEqual(found.length, 1);
    assert.strictEqual(localNameOf(found[0]), 'chapter');
  });
});

describe('§9.1.1.9 [[Equals]] and §11.5.1 step 3.a', () => {
  it('same content is equal and a different text value is not', () => {
    const a = h.makeElement(oracle, 'item', [h.makeText(oracle, 'x')], []);
    const b = h.makeElement(oracle, 'item', [h.makeText(oracle, 'x')], []);
    const c = h.makeElement(oracle, 'item', [h.makeText(oracle, 'y')], []);
    assert.strictEqual(I.ContentEquals(a, b), true);
    assert.strictEqual(I.ContentEquals(a, c), false);
  });

  it('a text node equals a simple element with the same string value', () => {
    const text = h.makeText(oracle, 'hi');
    const leaf = h.makeElement(oracle, 'item', [h.makeText(oracle, 'hi')], []);
    assert.strictEqual(I.XmlEqual(text, leaf), true);
    assert.strictEqual(I.ContentEquals(text, leaf), false);
  });
});

describe('§9.2.1.9 XMLList [[Equals]]', () => {
  it('an empty list equals undefined', () => {
    assert.strictEqual(
      I.ListEquals(_dafny.Seq.of(), E4XInternal.ListCompare.create_CmpUndefined()),
      true
    );
  });

  it('a one-item list equals that XML value', () => {
    const text = h.makeText(oracle, 'hi');
    assert.strictEqual(
      I.ListEquals(_dafny.Seq.of(text), E4XInternal.ListCompare.create_CmpXml(text)),
      true
    );
  });
});

describe('§13.4.4.10 contains and §13.5.4.8 XMLList contains', () => {
  const Arg = E4XInternal.ContainsArg;

  it('compares an XML value, a list, and a string', () => {
    const text = h.makeText(oracle, 'hi');
    const leaf = h.makeElement(oracle, 'item', [h.makeText(oracle, 'hi')], []);
    const complex = h.makeElement(oracle, 'item', [leaf], []);
    assert.strictEqual(I.Contains(text, Arg.create_ArgXml(leaf)), true);
    assert.strictEqual(I.Contains(text, Arg.create_ArgString(ds('hi'))), true);
    assert.strictEqual(I.Contains(text, Arg.create_ArgString(ds('no'))), false);
    assert.strictEqual(I.Contains(complex, Arg.create_ArgString(ds('hi'))), false);
    assert.strictEqual(
      I.Contains(text, Arg.create_ArgList(_dafny.Seq.of(text))),
      true
    );
    assert.strictEqual(I.ListContains(_dafny.Seq.of(text, leaf), Arg.create_ArgString(ds('hi'))), true);
    assert.strictEqual(I.ListContains(_dafny.Seq.of(), Arg.create_ArgXml(text)), false);
    assert.strictEqual(I.Contains(h.makeComment(oracle, 'hi'), Arg.create_ArgString(ds('hi'))), false);
  });
});

describe('§9.1.1.4 [[DeleteByIndex]] and §9.2.1.6 [[Append]]', () => {
  it('index 0 drops the first child and shifts the rest', () => {
    const book = h.makeElement(oracle, 'book', [
      h.makeElement(oracle, 'title', [], []),
      h.makeElement(oracle, 'chapter', [], [])
    ], []);
    const removed = I.DeleteByIndex(book, new BigNumber(0));
    assert.strictEqual(removed.children.length, 1);
    assert.strictEqual(localNameOf(removed.children[0]), 'chapter');
  });

  it('appending XML stores the value at the new index', () => {
    const chapter = h.makeElement(oracle, 'chapter', [], []);
    const book = h.makeElement(oracle, 'book', [
      h.makeElement(oracle, 'title', [], [])
    ], []);
    const next = I.AppendXml(book.children, chapter);
    assert.strictEqual(next.length, 2);
    assert.strictEqual(localNameOf(next[1]), 'chapter');
  });

  it('appending an empty list leaves the list unchanged', () => {
    const kids = _dafny.Seq.of(h.makeText(oracle, 'a'));
    const next = I.AppendList(kids, _dafny.Seq.of());
    assert.strictEqual(next.length, 1);
  });
});

describe('§13.4.4.30 propertyIsEnumerable and §13.4.4.14 hasOwnProperty', () => {
  it('only the index 0 is enumerable on an XML object', () => {
    assert.strictEqual(I.PropertyIsEnumerable(T.ParsePropertyKey(ds('0'))), true);
    assert.strictEqual(I.PropertyIsEnumerable(T.ParsePropertyKey(ds('1'))), false);
    assert.strictEqual(I.PropertyIsEnumerable(T.ParsePropertyKey(ds('title'))), false);
  });

  it('an instance reports [[HasProperty]] and no expando name', () => {
    const book = h.makeElement(oracle, 'book', [
      h.makeElement(oracle, 'title', [], [])
    ], []);
    assert.strictEqual(I.HasOwnPropertyInstance(book, T.ParsePropertyKey(ds('title'))), true);
    assert.strictEqual(I.HasOwnPropertyInstance(book, T.ParsePropertyKey(ds('missing'))), false);
  });
});

describe('§9.2.1.4 [[DefaultValue]] and §9.2.1.7 / §13.5.4.9 list copy', () => {
  it('default value is ToString of the list', () => {
    const list = _dafny.Seq.of(h.makeText(oracle, 'ab'), h.makeText(oracle, 'cd'));
    assert.strictEqual(h.dafnyStr(I.DefaultValueList(list)), 'abcd');
  });

  it('copy is a deep copy of each item', () => {
    const list = _dafny.Seq.of(h.makeElement(oracle, 'a', [], []), h.makeText(oracle, 'z'));
    const copied = I.CopyList(list);
    assert.strictEqual(copied.length, 2);
    assert.strictEqual(h.dafnyStr(S.ToXMLString(copied[0])), '<a></a>');
    assert.strictEqual(h.dafnyStr(S.ToXMLString(I.DeepCopyList(list)[1])), 'z');
  });
});

describe('§11.4.1 addition of XML and XMLList', () => {
  const Add = E4XInternal.XmlAddend;
  const a = () => h.makeElement(oracle, 'a', [], []);
  const b = () => h.makeElement(oracle, 'b', [], []);

  it('appends an XML value, then another XML value', () => {
    const sum = I.XmlAddition(Add.create_AddXml(a()), Add.create_AddXml(b()));
    assert.strictEqual(sum.length, 2);
    assert.strictEqual(h.dafnyStr(S.ToXMLString(sum[0])), '<a></a>');
    assert.strictEqual(h.dafnyStr(S.ToXMLString(sum[1])), '<b></b>');
  });

  it('appends each item of a list, then an XML value', () => {
    const sum = I.XmlAddition(
      Add.create_AddList(_dafny.Seq.of(a(), b())),
      Add.create_AddXml(h.makeText(oracle, 'z'))
    );
    assert.strictEqual(sum.length, 3);
    assert.strictEqual(h.dafnyStr(S.ToXMLString(sum[2])), 'z');
  });

  it('an empty list contributes no items', () => {
    const sum = I.XmlAddition(
      Add.create_AddList(_dafny.Seq.of()),
      Add.create_AddXml(a())
    );
    assert.strictEqual(sum.length, 1);
    assert.strictEqual(h.dafnyStr(S.ToXMLString(sum[0])), '<a></a>');
  });
});

describe('§11.3.2 typeof and §13.4.3.10 [[HasInstance]]', () => {
  const Ty = E4XInternal.TypeofArg;
  const Hi = E4XInternal.HasInstanceArg;
  const node = () => h.makeText(oracle, 'z');

  it('typeof of XML and XMLList is xml', () => {
    assert.strictEqual(h.dafnyStr(I.TypeofE4X(Ty.create_TypeofXml(node()))), 'xml');
    assert.strictEqual(
      h.dafnyStr(I.TypeofE4X(Ty.create_TypeofList(_dafny.Seq.of(node())))),
      'xml'
    );
  });

  it('instanceof XML holds for XML and XMLList and not for another argument', () => {
    assert.strictEqual(I.HasInstance(Hi.create_HiXml(node())), true);
    assert.strictEqual(I.HasInstance(Hi.create_HiList(_dafny.Seq.of())), true);
    assert.strictEqual(I.HasInstance(Hi.create_HiOther()), false);
  });
});

describe('§13.5.4.2 attribute, §13.5.4.12 hasOwnProperty, §13.5.4.19 propertyIsEnumerable', () => {
  const book = () => h.makeElement(
    oracle,
    'book',
    [h.makeElement(oracle, 'title', [], [])],
    [h.makeAttr(oracle, 'id', 'a')]
  );

  it('attribute looks up ToAttributeName through list [[Get]]', () => {
    const plain = E4XTypes.XMLNode.create_XMLNode(
      E4XTypes.NodeKind.create_Attribute(),
      E4XTypes.Option.create_Some(E4XTypes.QName.create_QName(
        E4XTypes.Option.create_Some(ds('')),
        ds('id')
      )),
      ds('a'),
      _dafny.Seq.of(), _dafny.Seq.of(), _dafny.Seq.of()
    );
    const otherNs = E4XTypes.XMLNode.create_XMLNode(
      E4XTypes.NodeKind.create_Attribute(),
      E4XTypes.Option.create_Some(E4XTypes.QName.create_QName(
        E4XTypes.Option.create_Some(ds('http://e')),
        ds('id')
      )),
      ds('w'),
      _dafny.Seq.of(), _dafny.Seq.of(), _dafny.Seq.of()
    );
    const el = T.MakeElement(ds('book'), _dafny.Seq.of(), _dafny.Seq.of(plain, otherNs));
    const list = _dafny.Seq.of(el, h.makeElement(oracle, 'other', [], []));
    const found = I.ListAttribute(list, ds('id'));
    assert.strictEqual(found.length, 1);
    assert.strictEqual(h.dafnyStr(found[0].value), 'a');
    assert.strictEqual(I.ListAttribute(list, ds('missing')).length, 0);
  });

  it('hasOwnProperty is [[HasProperty]]', () => {
    const list = _dafny.Seq.of(book());
    assert.strictEqual(I.HasOwnPropertyList(list, T.ParsePropertyKey(ds('title'))), true);
    assert.strictEqual(I.HasOwnPropertyList(list, T.ParsePropertyKey(ds('missing'))), false);
    assert.strictEqual(I.HasOwnPropertyList(list, T.ParsePropertyKey(ds('0'))), true);
  });

  it('an in-range numeric key is enumerable', () => {
    const list = _dafny.Seq.of(book(), h.makeText(oracle, 'z'));
    assert.strictEqual(I.PropertyIsEnumerableList(list, T.ParsePropertyKey(ds('0'))), true);
    assert.strictEqual(I.PropertyIsEnumerableList(list, T.ParsePropertyKey(ds('1'))), true);
    assert.strictEqual(I.PropertyIsEnumerableList(list, T.ParsePropertyKey(ds('2'))), false);
    assert.strictEqual(I.PropertyIsEnumerableList(list, T.ParsePropertyKey(ds('title'))), false);
    assert.strictEqual(I.PropertyIsEnumerableList(list, T.ParsePropertyKey(ds('@id'))), false);
  });
});

describe('§13.4.4.6 child and §13.5.4.4 XMLList.child', () => {
  it('indexes [[Get]]("*"), not the XML value itself', () => {
    const book = h.makeElement(oracle, 'book', [
      h.makeText(oracle, 'a'),
      h.makeElement(oracle, 'title', [], []),
      h.makeComment(oracle, 'c')
    ], []);
    const first = I.ChildIndex(book, ds('0'));
    assert.strictEqual(first.length, 1);
    assert.strictEqual(first[0].kind['$tag'], 2);
    assert.strictEqual(h.dafnyStr(first[0].value), 'a');
    const second = I.ChildIndex(book, ds('1'));
    assert.strictEqual(second.length, 1);
    assert.strictEqual(localNameOf(second[0]), 'title');
    assert.strictEqual(I.ChildIndex(book, ds('3')).length, 0);
    assert.strictEqual(I.ChildIndex(h.makeText(oracle, 'a'), ds('0')).length, 0);
  });

  it('appends only the non-empty child results', () => {
    const first = h.makeElement(oracle, 'a', [
      h.makeText(oracle, 'a0'),
      h.makeText(oracle, 'a1')
    ], []);
    const second = h.makeElement(oracle, 'b', [h.makeText(oracle, 'b0')], []);
    const list = _dafny.Seq.of(first, h.makeText(oracle, 'z'), second);
    const at0 = I.ChildIndexList(list, ds('0'));
    assert.strictEqual(at0.length, 2);
    assert.strictEqual(h.dafnyStr(at0[0].value), 'a0');
    assert.strictEqual(h.dafnyStr(at0[1].value), 'b0');
    const at1 = I.ChildIndexList(list, ds('1'));
    assert.strictEqual(at1.length, 1);
    assert.strictEqual(h.dafnyStr(at1[0].value), 'a1');
    assert.strictEqual(I.ChildIndexList(list, ds('2')).length, 0);
  });
});

describe('§13.5.4.16 XMLList.normalize', () => {
  it('merges adjacent text in the list and normalizes element items', () => {
    const chapter = h.makeElement(oracle, 'chapter', [
      h.makeText(oracle, ''),
      h.makeText(oracle, 'e')
    ], []);
    const list = _dafny.Seq.of(
      h.makeText(oracle, 'a'),
      h.makeText(oracle, 'b'),
      h.makeText(oracle, ''),
      h.makeComment(oracle, 'c'),
      h.makeText(oracle, 'd'),
      chapter
    );
    const out = I.NormalizeList(list);
    assert.strictEqual(out.length, 4);
    assert.strictEqual(out[0].kind['$tag'], 2);
    assert.strictEqual(h.dafnyStr(out[0].value), 'ab');
    assert.strictEqual(out[1].kind['$tag'], 3);
    assert.strictEqual(h.dafnyStr(out[2].value), 'd');
    assert.strictEqual(out[3].children.length, 1);
    assert.strictEqual(h.dafnyStr(out[3].children[0].value), 'e');
  });

  it('does not merge text across another kind, and drops text that stays empty', () => {
    const split = I.NormalizeList(_dafny.Seq.of(
      h.makeText(oracle, 'a'),
      h.makeComment(oracle, 'c'),
      h.makeText(oracle, 'b')
    ));
    assert.strictEqual(split.length, 3);
    assert.strictEqual(h.dafnyStr(split[0].value), 'a');
    assert.strictEqual(h.dafnyStr(split[2].value), 'b');

    const empty = I.NormalizeList(_dafny.Seq.of(
      h.makeText(oracle, ''),
      h.makeText(oracle, '')
    ));
    assert.strictEqual(empty.length, 0);

    const kept = I.NormalizeList(_dafny.Seq.of(
      h.makeText(oracle, ''),
      h.makeText(oracle, 'a'),
      h.makePI(oracle, 't', 'd')
    ));
    assert.strictEqual(kept.length, 2);
    assert.strictEqual(h.dafnyStr(kept[0].value), 'a');
    assert.strictEqual(kept[1].kind['$tag'], 4);
  });
});

describe('Refinement: Internal.dfy, navigate.js, Accessors, Statements, and addXml against @e5x/runtime', () => {
  const { XMLList, xml, xmlList, addXml } = require('../../packages/runtime/src/node');
  const nav = require('../../packages/runtime/src/navigate');
  const { E4XAccessors, E4XStatements } = oracle;
  const Acc = E4XAccessors.__default;
  const Stmt = E4XStatements.__default;
  const some = v => E4XTypes.Option.create_Some(v);
  const emptyUriAttr = (name, val) => E4XTypes.XMLNode.create_XMLNode(
    E4XTypes.NodeKind.create_Attribute(),
    some(E4XTypes.QName.create_QName(some(ds('')), ds(name))),
    ds(val),
    _dafny.Seq.of(),
    _dafny.Seq.of(),
    _dafny.Seq.of()
  );

  function buildFixture() {
    const dTitle1 = h.makeElement(oracle, 'title', [h.makeText(oracle, 'E')], []);
    const dTitle2 = h.makeElement(oracle, 'title', [h.makeText(oracle, 'F')], []);
    const dChapter = h.makeElement(oracle, 'chapter', [dTitle2], [emptyUriAttr('num', '1')]);
    const dBook = h.makeElement(oracle, 'book', [dTitle1, dChapter], [emptyUriAttr('id', 'a')]);

    const rBook = xml`<book id="a"><title>E</title><chapter num="1"><title>F</title></chapter></book>`;
    return { dBook, rBook, dTitle1, dChapter };
  }

  function dafnyNames(seq) {
    return Array.from(seq).map(n => localNameOf(n));
  }

  function runtimeNames(list) {
    return list.toArray().map(n => n.localName());
  }

  const none = () => E4XTypes.Option.create_None();
  const qname = (uri, local) => E4XTypes.QName.create_QName(uri === null ? none() : some(ds(uri)), ds(local));

  it('Refinement: attribute() on XML and XMLList matches Prototype.dfy#attribute and Accessors.dfy#AttributeByName', () => {
    const { QName } = require('../../packages/runtime/src/node');
    const A = oracle.E4XAccessors.__default;
    const NI = oracle.E4XConvert.NameInput;
    const X = oracle.E4XToXml.__default;
    const St = oracle.E4XSettings.__default;
    const { dBook, dChapter, rBook } = buildFixture();
    const dAttr = P.attribute(dBook, ds('id'));
    const rAttr = rBook.attribute('id');
    assert.deepStrictEqual(runtimeNames(rAttr), dafnyNames(dAttr));
    assert.deepStrictEqual(runtimeNames(nav.attributeByName(rBook, 'id')), dafnyNames(dAttr));

    const dList = _dafny.Seq.of(dBook, dChapter);
    const rList = new XMLList([rBook, rBook.children().item(1)]);
    const dListAttr = I.ListAttribute(dList, ds('num'));
    const rListAttr = rList.attribute('num');
    assert.deepStrictEqual(runtimeNames(rListAttr), dafnyNames(dListAttr));
    assert.deepStrictEqual(runtimeNames(nav.attributeList(rList, 'num')), dafnyNames(dListAttr));

    // §13.4.4.4 / §13.5.4.2 with QName (namespaced and wildcard-uri attributes)
    const dNsParsed = X.ToXMLFromString(ds('<item xmlns:a="urn:a" a:code="9"/>'), ds(''), St.DefaultSettings());
    assert.strictEqual(dNsParsed.is_ToXmlNode, true);
    const dNsEl = dNsParsed.node;
    const rNsEl = xml`<item xmlns:a="urn:a" a:code="9"/>`;
    const dByQ = A.AttributeByName(dNsEl, NI.create_QNameName(qname('urn:a', 'code')));
    assert.strictEqual(dByQ.is_AttrLookupNodes, true);
    assert.deepStrictEqual(runtimeNames(rNsEl.attribute(new QName('urn:a', 'code'))), dafnyNames(dByQ.items));
    assert.strictEqual(rNsEl.attribute(new QName('urn:a', 'code')).toString(), '9');
    assert.strictEqual(rNsEl.attribute('code').length(), 0);

    const dByWild = A.ListAttributeByName(_dafny.Seq.of(dNsEl), NI.create_QNameName(qname(null, 'code')));
    assert.strictEqual(dByWild.is_AttrLookupNodes, true);
    assert.deepStrictEqual(
      runtimeNames(new XMLList([rNsEl]).attribute(new QName(null, 'code'))),
      dafnyNames(dByWild.items)
    );
  });

  it('Refinement: child() on XML and XMLList matches Internal.dfy#ChildIndex and Accessors.dfy#ChildByName', () => {
    const { QName, setDefaultNamespace } = require('../../packages/runtime/src/node');
    const A = oracle.E4XAccessors.__default;
    const NI = oracle.E4XConvert.NameInput;
    const Frame = oracle.E4XScope.ScopeFrame;
    const X = oracle.E4XToXml.__default;
    const St = oracle.E4XSettings.__default;
    const { dBook, dChapter, rBook } = buildFixture();
    assert.deepStrictEqual(
      runtimeNames(rBook.child('0')),
      dafnyNames(I.ChildIndex(dBook, ds('0')))
    );
    assert.deepStrictEqual(
      runtimeNames(nav.childByIndex(rBook, '1')),
      dafnyNames(I.ChildIndex(dBook, ds('1')))
    );

    const dList = _dafny.Seq.of(dBook, dChapter);
    const rList = new XMLList([rBook, rBook.children().item(1)]);
    assert.deepStrictEqual(
      runtimeNames(rList.child('0')),
      dafnyNames(I.ChildIndexList(dList, ds('0')))
    );
    assert.deepStrictEqual(
      runtimeNames(nav.childList(rList, '0')),
      dafnyNames(I.ChildIndexList(dList, ds('0')))
    );

    // §13.4.4.6 / §13.5.4.4 step 2: plain name via default namespace, "*", "@attr", and QName
    const dParsedBook = X.ToXMLFromString(
      ds('<book id="a"><title>E</title><chapter num="1"><title>F</title></chapter></book>'),
      ds(''),
      St.DefaultSettings()
    ).node;
    const dParsedList = _dafny.Seq.of(dParsedBook, dParsedBook.children[1]);
    const dEmptyChain = _dafny.Seq.of(
      Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds(''), some(ds(''))))
    );
    const dNamed = A.ChildByName(dParsedBook, NI.create_StringName(ds('title')), dEmptyChain);
    assert.strictEqual(dNamed.is_ChildNodes, true);
    assert.deepStrictEqual(runtimeNames(rBook.child('title')), dafnyNames(dNamed.items));

    const dStar = A.ChildByName(dParsedBook, NI.create_StringName(ds('*')), dEmptyChain);
    assert.strictEqual(dStar.is_ChildNodes, true);
    assert.deepStrictEqual(runtimeNames(rBook.child('*')), dafnyNames(dStar.items));

    const dAt = A.ChildByName(dParsedBook, NI.create_StringName(ds('@id')), dEmptyChain);
    assert.strictEqual(dAt.is_ChildNodes, true);
    assert.deepStrictEqual(runtimeNames(rBook.child('@id')), dafnyNames(dAt.items));

    const dListNamed = A.ChildListByName(dParsedList, NI.create_StringName(ds('title')), dEmptyChain);
    assert.strictEqual(dListNamed.is_ChildNodes, true);
    assert.deepStrictEqual(runtimeNames(rList.child('title')), dafnyNames(dListNamed.items));

    // Namespaced child lookup via default namespace and QName
    const dNsRoot = X.ToXMLFromString(ds('<root><item>ok</item></root>'), ds('urn:ns'), St.DefaultSettings()).node;
    const dNsChain = _dafny.Seq.of(
      Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds('urn:ns'), none()))
    );
    setDefaultNamespace('urn:ns');
    try {
      const rNsRoot = xml`<root><item>ok</item></root>`;
      const dNsHit = A.ChildByName(dNsRoot, NI.create_StringName(ds('item')), dNsChain);
      assert.strictEqual(dNsHit.is_ChildNodes, true);
      assert.deepStrictEqual(runtimeNames(rNsRoot.child('item')), dafnyNames(dNsHit.items));

      const dNsQ = A.ChildByName(dNsRoot, NI.create_QNameName(qname('urn:ns', 'item')), dEmptyChain);
      assert.strictEqual(dNsQ.is_ChildNodes, true);
      assert.deepStrictEqual(runtimeNames(rNsRoot.child(new QName('urn:ns', 'item'))), dafnyNames(dNsQ.items));
    } finally {
      setDefaultNamespace('');
    }
  });

  it('Refinement: descendants() on XMLList matches Internal.dfy#ListDescendants', () => {
    const { dBook, rBook } = buildFixture();
    const dList = _dafny.Seq.of(dBook);
    const rList = new XMLList([rBook]);
    assert.deepStrictEqual(
      runtimeNames(rList.descendants('title')),
      dafnyNames(I.ListDescendants(dList, T.ParsePropertyKey(ds('title'))))
    );
    assert.deepStrictEqual(
      runtimeNames(nav.descendantsList(rList, 'title')),
      dafnyNames(I.ListDescendants(dList, T.ParsePropertyKey(ds('title'))))
    );
  });

  it('Refinement: contains() on XML and XMLList matches Internal.dfy#Contains and ListContains', () => {
    const { dBook, dTitle1, rBook } = buildFixture();
    const rSame = xml`<book id="a"><title>E</title><chapter num="1"><title>F</title></chapter></book>`;
    const rOther = xml`<book id="b"/>`;
    const cXml = n => E4XInternal.ContainsArg.create_ArgXml(n);
    assert.strictEqual(rBook.contains(rSame), I.Contains(dBook, cXml(dBook)));
    assert.strictEqual(nav.containsValue(rBook, rOther), I.Contains(dBook, cXml(dTitle1)));

    const dList = _dafny.Seq.of(dBook, dTitle1);
    const rList = new XMLList([rBook, rBook.children().item(0)]);
    const rTitleCopy = xml`<title>E</title>`;
    assert.strictEqual(rList.contains(rTitleCopy), I.ListContains(dList, cXml(dTitle1)));
    assert.strictEqual(nav.containsList(rList, rOther), I.ListContains(dList, cXml(h.makeElement(oracle, 'other'))));
  });

  it('Refinement: copy() on XML and XMLList matches Internal.dfy#Copy and CopyList', () => {
    const { dBook, rBook } = buildFixture();
    const rCopy = rBook.copy();
    assert.notStrictEqual(rCopy.domNode, rBook.domNode);
    assert.strictEqual(rCopy.toXMLString(), rBook.toXMLString());
    assert.strictEqual(h.dafnyStr(S.ToXMLString(I.Copy(dBook))), h.dafnyStr(S.ToXMLString(dBook)));
    assert.strictEqual(nav.copyXml(rBook).localName(), localNameOf(I.Copy(dBook)));

    const dList = _dafny.Seq.of(dBook);
    const rList = new XMLList([rBook]);
    const rListCopy = rList.copy();
    assert.strictEqual(rListCopy.length(), I.CopyList(dList).length);
    assert.strictEqual(nav.copyXmlList(rList).length(), I.CopyList(dList).length);
  });

  it('Refinement: hasOwnProperty and propertyIsEnumerable match Internal.dfy on XML and XMLList', () => {
    const { dBook, rBook } = buildFixture();
    for (const key of ['0', '1', 'title', '@id', 'missing']) {
      const pk = T.ParsePropertyKey(ds(key));
      assert.strictEqual(
        rBook.hasOwnProperty(key),
        I.HasOwnPropertyInstance(dBook, pk),
        `XML.hasOwnProperty(${key})`
      );
      assert.strictEqual(
        nav.hasOwnXml(rBook, key),
        I.HasOwnPropertyInstance(dBook, pk)
      );
      assert.strictEqual(
        rBook.propertyIsEnumerable(key),
        I.PropertyIsEnumerable(pk),
        `XML.propertyIsEnumerable(${key})`
      );
      assert.strictEqual(
        nav.enumerableXml(key),
        I.PropertyIsEnumerable(pk)
      );
    }

    const dList = _dafny.Seq.of(dBook, h.makeElement(oracle, 'x'));
    const rList = new XMLList([rBook, xml`<x/>`]);
    for (const key of ['0', '1', '2', 'title', '@id', 'missing']) {
      const pk = T.ParsePropertyKey(ds(key));
      assert.strictEqual(
        rList.hasOwnProperty(key),
        I.HasOwnPropertyList(dList, pk),
        `XMLList.hasOwnProperty(${key})`
      );
      assert.strictEqual(
        nav.hasOwnList(rList, key),
        I.HasOwnPropertyList(dList, pk)
      );
      assert.strictEqual(
        rList.propertyIsEnumerable(key),
        I.PropertyIsEnumerableList(dList, pk),
        `XMLList.propertyIsEnumerable(${key})`
      );
      assert.strictEqual(
        nav.enumerableList(rList, key),
        I.PropertyIsEnumerableList(dList, pk)
      );
    }
  });

  it('Refinement: filter() and propertyNames() match Accessors.dfy#FilterAccessor and Statements.dfy#ForIn', () => {
    const { dBook, dTitle1, dChapter, rBook } = buildFixture();
    const dItems = _dafny.Seq.of(dTitle1, dChapter);
    const dFiltered = Acc.FilterAccessor(
      _dafny.Seq.of(),
      E4XAccessors.FilterBase.create_FilterList(dItems),
      E4XAccessors.FilterTest.create_FilterLocalName(ds('title'))
    );
    assert.strictEqual(dFiltered.is_FilterNodes, true);
    const rList = rBook.children();
    const rFiltered = rList.filter({ localName: 'title' });
    assert.deepStrictEqual(runtimeNames(rFiltered), dafnyNames(dFiltered.items));
    assert.deepStrictEqual(runtimeNames(nav.filterList(rList, { localName: 'title' })), dafnyNames(dFiltered.items));

    const dSingleTrue = Acc.FilterAccessor(
      _dafny.Seq.of(),
      E4XAccessors.FilterBase.create_FilterXml(dBook),
      E4XAccessors.FilterTest.create_FilterTrue()
    );
    const dSingleFalse = Acc.FilterAccessor(
      _dafny.Seq.of(),
      E4XAccessors.FilterBase.create_FilterXml(dBook),
      E4XAccessors.FilterTest.create_FilterFalse()
    );
    assert.deepStrictEqual(runtimeNames(rBook.filter({ true: true })), dafnyNames(dSingleTrue.items));
    assert.deepStrictEqual(runtimeNames(nav.filterXml(rBook, { false: true })), dafnyNames(dSingleFalse.items));

    const dForInSingle = Array.from(
      Stmt.ForIn(E4XStatements.EnumBase.create_EnumXml(dBook)).names
    ).map(h.dafnyStr);
    const dForInTwo = Array.from(
      Stmt.ForIn(E4XStatements.EnumBase.create_EnumList(dItems)).names
    ).map(h.dafnyStr);
    assert.deepStrictEqual(rBook.propertyNames(), dForInSingle);
    assert.deepStrictEqual(nav.propertyNamesXml(rBook), dForInSingle);
    assert.deepStrictEqual(rList.propertyNames(), dForInTwo);
    assert.deepStrictEqual(nav.propertyNamesList(rList), dForInTwo);
  });

  it('Refinement: addXml agrees with Internal.dfy#XmlAddition', () => {
    const dA = h.makeElement(oracle, 'a');
    const dB = h.makeElement(oracle, 'b');
    const dSum = I.XmlAddition(
      E4XInternal.XmlAddend.create_AddXml(dA),
      E4XInternal.XmlAddend.create_AddXml(dB)
    );
    const rSum = addXml(xml`<a/>`, xml`<b/>`);
    assert.strictEqual(rSum instanceof XMLList, true);
    assert.deepStrictEqual(runtimeNames(rSum), dafnyNames(dSum));

    const dListSum = I.XmlAddition(
      E4XInternal.XmlAddend.create_AddList(_dafny.Seq.of(dA)),
      E4XInternal.XmlAddend.create_AddList(_dafny.Seq.of(dB))
    );
    const rListSum = addXml(xmlList`<><a/></>`, xmlList`<><b/></>`);
    assert.deepStrictEqual(runtimeNames(rListSum), dafnyNames(dListSum));
  });

  it('Refinement: normalize() on XML and XMLList matches Internal.dfy#Normalize and NormalizeList (§13.4.4.26 / §13.5.4.16)', () => {
    const { XML } = require('../../packages/runtime/src/node');
    const edit = require('../../packages/runtime/src/edit');

    function summarizeDafny(seq) {
      return Array.from(seq).map(n => ({
        kind: n.kind.is_Element ? 'element' : n.kind.is_Text ? 'text' : n.kind.is_Comment ? 'comment' : 'other',
        text: n.kind.is_Text || n.kind.is_Comment ? h.dafnyStr(n.value) : localNameOf(n)
      }));
    }
    function summarizeRuntime(list) {
      return list.toArray().map(n => ({
        kind: n.nodeKind(),
        text: n.nodeKind() === 'element' ? n.localName() : n.nodeKind() === 'comment' ? n.domNode.data : n.toString()
      }));
    }

    // XML.prototype.normalize: merge adjacent texts, drop empty text, keep comment separator, recurse into child element
    const dInner = h.makeElement(oracle, 'inner', [h.makeText(oracle, 'x'), h.makeText(oracle, ''), h.makeText(oracle, 'y')], []);
    const dRoot = h.makeElement(oracle, 'root', [
      h.makeText(oracle, ''),
      h.makeText(oracle, 'a'),
      h.makeText(oracle, 'b'),
      h.makeComment(oracle, 'sep'),
      h.makeText(oracle, 'c'),
      h.makeText(oracle, 'd'),
      dInner
    ], []);
    const dNorm = I.Normalize(dRoot);

    const rRoot = xml`<root/>`;
    const doc = rRoot.domNode.ownerDocument;
    rRoot.domNode.appendChild(doc.createTextNode(''));
    rRoot.domNode.appendChild(doc.createTextNode('a'));
    rRoot.domNode.appendChild(doc.createTextNode('b'));
    rRoot.domNode.appendChild(doc.createComment('sep'));
    rRoot.domNode.appendChild(doc.createTextNode('c'));
    rRoot.domNode.appendChild(doc.createTextNode('d'));
    const rInner = xml`<inner/>`;
    rInner.domNode.appendChild(doc.createTextNode('x'));
    rInner.domNode.appendChild(doc.createTextNode(''));
    rInner.domNode.appendChild(doc.createTextNode('y'));
    rRoot.appendChild(rInner);

    assert.strictEqual(rRoot.normalize(), rRoot);
    assert.deepStrictEqual(summarizeRuntime(rRoot.children()), summarizeDafny(dNorm.children));
    assert.deepStrictEqual(
      summarizeRuntime(rRoot.children().item(3).children()),
      summarizeDafny(dNorm.children[3].children)
    );
    assert.strictEqual(edit.normalizeXml(rRoot), rRoot);

    // XMLList.prototype.normalize: merges adjacent text items and drops empty text items
    const dList = _dafny.Seq.of(
      h.makeText(oracle, ''),
      h.makeText(oracle, 'hi '),
      h.makeText(oracle, 'there'),
      dInner
    );
    const dNormList = I.NormalizeList(dList);

    const rHost = xml`<host/>`;
    const hDoc = rHost.domNode.ownerDocument;
    const t0 = hDoc.createTextNode('');
    const t1 = hDoc.createTextNode('hi ');
    const t2 = hDoc.createTextNode('there');
    rHost.domNode.appendChild(t0);
    rHost.domNode.appendChild(t1);
    rHost.domNode.appendChild(t2);
    const rInner2 = xml`<inner/>`;
    rInner2.domNode.appendChild(hDoc.createTextNode('x'));
    rInner2.domNode.appendChild(hDoc.createTextNode('y'));
    const rList = new XMLList([new XML(t0), new XML(t1), new XML(t2), rInner2]);

    assert.strictEqual(rList.normalize(), rList);
    assert.deepStrictEqual(summarizeRuntime(rList), summarizeDafny(dNormList));
    assert.strictEqual(rHost.children().length(), 1);
    assert.strictEqual(rHost.children().item(0).toString(), 'hi there');
    assert.strictEqual(rInner2.children().length(), 1);
    assert.strictEqual(edit.normalizeList(rList), rList);
  });

  it('Refinement: elements([name]) matches Accessors.dfy#ElementsByName and ListElementsByName (§13.4.4.13 / §13.5.4.11)', () => {
    const { QName, setDefaultNamespace } = require('../../packages/runtime/src/node');
    const A = oracle.E4XAccessors.__default;
    const NI = oracle.E4XConvert.NameInput;
    const Frame = oracle.E4XScope.ScopeFrame;
    const X = oracle.E4XToXml.__default;
    const St = oracle.E4XSettings.__default;

    const src = '<root xmlns:a="urn:a"><item>plain</item><a:item>ns</a:item>text</root>';
    const dRoot = X.ToXMLFromString(ds(src), ds(''), St.DefaultSettings()).node;
    const rRoot = xml`<root xmlns:a="urn:a"><item>plain</item><a:item>ns</a:item>text</root>`;
    const dEmptyChain = _dafny.Seq.of(
      Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds(''), some(ds(''))))
    );
    const dAChain = _dafny.Seq.of(
      Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds('urn:a'), none()))
    );

    // Wildcard returns all element children (skips text)
    const dAll = A.ElementsByName(dRoot, NI.create_StringName(ds('*')), dEmptyChain);
    assert.strictEqual(dAll.is_ChildNodes, true);
    assert.deepStrictEqual(runtimeNames(rRoot.elements()), dafnyNames(dAll.items));
    assert.strictEqual(rRoot.elements().length(), 2);

    // Plain name uses default namespace
    setDefaultNamespace('urn:a');
    try {
      const dNsHit = A.ElementsByName(dRoot, NI.create_StringName(ds('item')), dAChain);
      assert.strictEqual(dNsHit.is_ChildNodes, true);
      assert.strictEqual(rRoot.elements('item').length(), dNsHit.items.length);
      assert.strictEqual(rRoot.elements('item').toString(), 'ns');
      assert.strictEqual(new XMLList([rRoot]).elements('item').toString(), 'ns');
    } finally {
      setDefaultNamespace('');
    }

    // QName with concrete URI and null wildcard URI
    const dQ = A.ElementsByName(dRoot, NI.create_QNameName(qname('urn:a', 'item')), dEmptyChain);
    assert.strictEqual(rRoot.elements(new QName('urn:a', 'item')).length(), dQ.items.length);
    const dWildQ = A.ListElementsByName(_dafny.Seq.of(dRoot), NI.create_QNameName(qname(null, 'item')), dEmptyChain);
    assert.strictEqual(new XMLList([rRoot]).elements(new QName(null, 'item')).length(), dWildQ.items.length);

    // Attribute name matches no elements; canonical uint32 string throws TypeError
    assert.strictEqual(A.ElementsByName(dRoot, NI.create_StringName(ds('@id')), dEmptyChain).items.length, 0);
    assert.strictEqual(rRoot.elements('@id').length(), 0);
    assert.strictEqual(A.ElementsByName(dRoot, NI.create_StringName(ds('0')), dEmptyChain).is_ChildTypeError, true);
    assert.throws(() => rRoot.elements('0'), TypeError);
    assert.strictEqual(nav.elementsOf(rRoot, '*').length(), 2);
    assert.strictEqual(nav.elementsList(new XMLList([rRoot]), '*').length(), 2);
  });

  it('Refinement: processingInstructions([name]) matches Accessors.dfy#PIsByName and ListPIsByName (§13.4.4.28 / §13.5.4.18)', () => {
    const { XML, QName } = require('../../packages/runtime/src/node');
    const A = oracle.E4XAccessors.__default;
    const NI = oracle.E4XConvert.NameInput;
    const Frame = oracle.E4XScope.ScopeFrame;
    const X = oracle.E4XToXml.__default;
    const keepPIs = oracle.E4XSettings.XMLSettings.create_XMLSettings(true, false, true, false, new (require('bignumber.js'))(2));

    const dEmptyChain = _dafny.Seq.of(
      Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds(''), some(ds(''))))
    );
    const saved = XML.settings();
    try {
      XML.setSettings({ ignoreProcessingInstructions: false });
      const dRoot = X.ToXMLFromString(ds('<root><?foo a?><?bar b?></root>'), ds(''), keepPIs).node;
      const rRoot = new XML(h.mockElement([h.mockPI('foo', 'a'), h.mockPI('bar', 'b')], [], 'root'));
      const rList = new XMLList([rRoot]);

      const dAll = A.PIsByName(dRoot, NI.create_StringName(ds('*')), dEmptyChain);
      assert.strictEqual(rRoot.processingInstructions().length(), dAll.items.length);
      assert.strictEqual(rRoot.processingInstructions().length(), 2);

      const dFoo = A.PIsByName(dRoot, NI.create_QNameName(qname('urn:ignored', 'foo')), dEmptyChain);
      assert.strictEqual(rRoot.processingInstructions(new QName('urn:ignored', 'foo')).length(), dFoo.items.length);
      assert.strictEqual(rRoot.processingInstructions('foo').length(), 1);

      const dListBar = A.ListPIsByName(_dafny.Seq.of(dRoot), NI.create_StringName(ds('bar')), dEmptyChain);
      assert.strictEqual(rList.processingInstructions('bar').length(), dListBar.items.length);

      assert.strictEqual(A.PIsByName(dRoot, NI.create_StringName(ds('@foo')), dEmptyChain).items.length, 0);
      assert.strictEqual(rRoot.processingInstructions('@foo').length(), 0);
      assert.strictEqual(A.PIsByName(dRoot, NI.create_StringName(ds('0')), dEmptyChain).is_ChildTypeError, true);
      assert.throws(() => rRoot.processingInstructions('0'), TypeError);
      assert.strictEqual(nav.processingInstructionsOf(rRoot, 'foo').length(), 1);
      assert.strictEqual(nav.processingInstructionsList(rList, 'bar').length(), 1);
    } finally {
      XML.setSettings(saved);
    }
  });

  it('Refinement: hasOwnProperty and propertyIsEnumerable match Accessors.dfy#HasOwnPropertyByName / HasOwnPropertyListByName (§13.4.4.14 / §13.4.4.30 / §13.5.4.12 / §13.5.4.19)', () => {
    const { XML, QName } = require('../../packages/runtime/src/node');
    const A = oracle.E4XAccessors.__default;
    const NI = oracle.E4XConvert.NameInput;
    const Frame = oracle.E4XScope.ScopeFrame;
    const X = oracle.E4XToXml.__default;
    const compact = oracle.E4XSettings.XMLSettings.create_XMLSettings(true, true, true, false, new (require('bignumber.js'))(2));

    const dEmptyChain = _dafny.Seq.of(
      Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds(''), some(ds(''))))
    );
    const dNsChain = _dafny.Seq.of(
      Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds('urn:a'), some(ds(''))))
    );

    const src = '<root id="1"><item xmlns="urn:a">A</item><plain>B</plain></root>';
    const dRoot = X.ToXMLFromString(ds(src), ds(''), compact).node;
    const rRoot = xml`<root id="1"><item xmlns="urn:a">A</item><plain>B</plain></root>`;
    const dList = _dafny.Seq.of(dRoot);
    const rList = new XMLList([rRoot]);

    // Numeric indices (string and number)
    assert.strictEqual(rRoot.hasOwnProperty(0), A.HasOwnPropertyByName(dRoot, NI.create_StringName(ds('0')), dEmptyChain).ok);
    assert.strictEqual(rRoot.hasOwnProperty(1), A.HasOwnPropertyByName(dRoot, NI.create_StringName(ds('1')), dEmptyChain).ok);
    assert.strictEqual(rList.hasOwnProperty(0), A.HasOwnPropertyListByName(dList, NI.create_StringName(ds('0')), dEmptyChain).ok);
    assert.strictEqual(rList.hasOwnProperty(1), A.HasOwnPropertyListByName(dList, NI.create_StringName(ds('1')), dEmptyChain).ok);
    assert.strictEqual(rRoot.propertyIsEnumerable(0), I.PropertyIsEnumerable(T.ParsePropertyKey(ds('0'))));
    assert.strictEqual(rRoot.propertyIsEnumerable(1), I.PropertyIsEnumerable(T.ParsePropertyKey(ds('1'))));
    assert.strictEqual(rList.propertyIsEnumerable(0), I.PropertyIsEnumerableList(dList, T.ParsePropertyKey(ds('0'))));
    assert.strictEqual(rList.propertyIsEnumerable(1), I.PropertyIsEnumerableList(dList, T.ParsePropertyKey(ds('1'))));

    // QName and @attr
    assert.strictEqual(rRoot.hasOwnProperty(new QName('urn:a', 'item')), A.HasOwnPropertyByName(dRoot, NI.create_QNameName(qname('urn:a', 'item')), dEmptyChain).ok);
    assert.strictEqual(rRoot.hasOwnProperty(new QName('urn:b', 'item')), A.HasOwnPropertyByName(dRoot, NI.create_QNameName(qname('urn:b', 'item')), dEmptyChain).ok);
    assert.strictEqual(rRoot.hasOwnProperty('@id'), A.HasOwnPropertyByName(dRoot, NI.create_StringName(ds('@id')), dEmptyChain).ok);
    assert.strictEqual(rList.hasOwnProperty(new QName('urn:a', 'item')), A.HasOwnPropertyListByName(dList, NI.create_QNameName(qname('urn:a', 'item')), dEmptyChain).ok);

    // Plain string resolved through default xml namespace
    XML.setDefaultNamespace('urn:a');
    try {
      assert.strictEqual(rRoot.hasOwnProperty('item'), A.HasOwnPropertyByName(dRoot, NI.create_StringName(ds('item')), dNsChain).ok);
      assert.strictEqual(rRoot.hasOwnProperty('plain'), A.HasOwnPropertyByName(dRoot, NI.create_StringName(ds('plain')), dNsChain).ok);
      assert.strictEqual(rList.hasOwnProperty('item'), A.HasOwnPropertyListByName(dList, NI.create_StringName(ds('item')), dNsChain).ok);
    } finally {
      XML.setDefaultNamespace('');
    }
  });

  it('Refinement: filter() matches Accessors.dfy#FilterAccessorExpr on compositional FilterExpr (§11.2.4)', () => {
    const BigNumber = require('bignumber.js');
    const { QName } = require('../../packages/runtime/src/node');
    const A = oracle.E4XAccessors.__default;
    const FB = oracle.E4XAccessors.FilterBase;
    const FE = oracle.E4XAccessors.FilterExpr;
    const FS = oracle.E4XAccessors.FilterStep;
    const RO = oracle.E4XAccessors.RelOp;
    const Frame = oracle.E4XScope.ScopeFrame;
    const X = oracle.E4XToXml.__default;
    const compact = oracle.E4XSettings.XMLSettings.create_XMLSettings(true, true, true, false, new BigNumber(2));
    const dChain = _dafny.Seq.of(
      Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds(''), some(ds(''))))
    );

    const src =
      '<catalog>' +
        '<item id="1" active="true"><name>Tea</name><price>15</price><meta code="A"/></item>' +
        '<item id="2" active="false"><name>Coffee</name><price> 8 </price><meta code="B"/></item>' +
        '<item id="3" active="true"><name>Juice</name><price>-2</price><tag>x</tag><tag>y</tag></item>' +
        '<item id="4"><name>Gift</name><price>free</price></item>' +
      '</catalog>';
    const dRoot = X.ToXMLFromString(ds(src), ds(''), compact).node;
    const rRoot = xml`<catalog><item id="1" active="true"><name>Tea</name><price>15</price><meta code="A"/></item><item id="2" active="false"><name>Coffee</name><price> 8 </price><meta code="B"/></item><item id="3" active="true"><name>Juice</name><price>-2</price><tag>x</tag><tag>y</tag></item><item id="4"><name>Gift</name><price>free</price></item></catalog>`;

    const dItems = dRoot.children;
    const rItems = rRoot.children();
    const dBase = FB.create_FilterList(dItems);

    const bn = n => new BigNumber(n);
    const stepChild = (ln, uri = null) => FS.create_StepChild(ds(ln), uri === null ? none() : some(ds(uri)));
    const stepAttr = (ln, uri = '') => FS.create_StepAttr(ds(ln), uri === null ? none() : some(ds(uri)));
    const seq = (...xs) => _dafny.Seq.of(...xs);

    const idsOfDafny = outcome => {
      assert.strictEqual(outcome.is_FilterNodes, true);
      const out = [];
      for (let i = 0; i < outcome.items.length; i++) {
        const n = outcome.items[i];
        let id = '';
        for (let j = 0; j < n.attributes.length; j++) {
          if (h.dafnyStr(n.attributes[j].name.value.localName) === 'id') {
            id = h.dafnyStr(n.attributes[j].value);
          }
        }
        out.push(id);
      }
      return out;
    };
    const idsOfRuntime = list => list.toArray().map(it => it.attribute('id').toString());

    const cases = [
      [
        '@id == "2"',
        FE.create_FPathEqString(seq(stepAttr('id')), ds('2')),
        { attr: 'id', equals: '2' }
      ],
      [
        '@active == "true" && price > 0',
        FE.create_FAnd(
          FE.create_FPathEqString(seq(stepAttr('active')), ds('true')),
          FE.create_FPathCmpInt(seq(stepChild('price')), RO.create_RelGt(), bn(0))
        ),
        {
          and: [
            { attr: 'active', equals: 'true' },
            { path: [{ child: 'price' }], op: '>', value: 0 }
          ]
        }
      ],
      [
        'price < 10 (whitespace, negative, non-numeric -> NaN false)',
        FE.create_FPathCmpInt(seq(stepChild('price')), RO.create_RelLt(), bn(10)),
        { path: [{ child: 'price' }], op: '<', value: 10 }
      ],
      [
        'price == -2',
        FE.create_FPathCmpInt(seq(stepChild('price')), RO.create_RelEq(), bn(-2)),
        { path: [{ child: 'price' }], op: '==', value: -2 }
      ],
      [
        'price != 15',
        FE.create_FPathCmpInt(seq(stepChild('price')), RO.create_RelNe(), bn(15)),
        { path: [{ child: 'price' }], op: '!=', value: 15 }
      ],
      [
        'meta.@code == "B" || tag.length() >= 2',
        FE.create_FOr(
          FE.create_FPathEqString(seq(stepChild('meta'), stepAttr('code')), ds('B')),
          FE.create_FPathLengthCmp(seq(stepChild('tag')), RO.create_RelGe(), bn(2))
        ),
        {
          or: [
            { path: [{ child: 'meta' }, { attr: 'code' }], op: '==', value: 'B' },
            { path: [{ child: 'tag' }], lengthOp: '>=', value: 2 }
          ]
        }
      ],
      [
        '!hasOwnProperty("@active")',
        FE.create_FNot(FE.create_FHasOwn(E4XTypes.XMLPropertyKey.create_AttrQuery(ds('active'), some(ds(''))))),
        { not: { hasOwn: '@active' } }
      ],
      [
        'length() == 1 && localName == "item"',
        FE.create_FAnd(
          FE.create_FPathLengthCmp(seq(), RO.create_RelEq(), bn(1)),
          FE.create_FLocalName(ds('item'))
        ),
        {
          and: [
            { path: [], lengthOp: '==', value: 1 },
            { localName: 'item' }
          ]
        }
      ]
    ];

    for (const [label, dExpr, rFilter] of cases) {
      const dOut = A.FilterAccessorExpr(dChain, dBase, dExpr);
      const rOut = rItems.filter(rFilter);
      assert.deepStrictEqual(idsOfRuntime(rOut), idsOfDafny(dOut), `Refinement: ${label}`);
    }

    // Qualified path step refinement
    const nsSrc = '<root xmlns:p="urn:p"><item p:k="1"><p:v>10</p:v></item><item p:k="2"><p:v>25</p:v></item></root>';
    const dNsRoot = X.ToXMLFromString(ds(nsSrc), ds(''), compact).node;
    const rNsRoot = xml`<root xmlns:p="urn:p"><item p:k="1"><p:v>10</p:v></item><item p:k="2"><p:v>25</p:v></item></root>`;
    const dNsOut = A.FilterAccessorExpr(
      dChain,
      FB.create_FilterList(dNsRoot.children),
      FE.create_FAnd(
        FE.create_FPathEqString(seq(stepAttr('k', 'urn:p')), ds('2')),
        FE.create_FPathCmpInt(seq(stepChild('v', 'urn:p')), RO.create_RelGe(), bn(20))
      )
    );
    const rNsOut = rNsRoot.children().filter({
      and: [
        { attr: new QName('urn:p', 'k'), equals: '2' },
        { path: [{ child: new QName('urn:p', 'v') }], op: '>=', value: 20 }
      ]
    });
    assert.strictEqual(rNsOut.length(), dNsOut.items.length, 'Refinement: qualified path filter count');
    assert.strictEqual(rNsOut.item(0).attribute(new QName('urn:p', 'k')).toString(), '2');
  });
});

