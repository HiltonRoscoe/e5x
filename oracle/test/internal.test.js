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

  it('Refinement: attribute() on XML and XMLList matches Prototype.dfy#attribute and Internal.dfy#ListAttribute', () => {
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
  });

  it('Refinement: child() on XML and XMLList matches Internal.dfy#ChildIndex and ChildIndexList', () => {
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
});

