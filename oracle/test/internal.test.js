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
 */

const { assert } = require('chai');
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
