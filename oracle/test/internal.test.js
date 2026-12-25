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
