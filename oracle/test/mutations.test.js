'use strict';

/**
 * Oracle conformance for the child-list and namespace mutation layer (dafny/HeapMut.dfy).
 *
 *   HeapAddInScope    §9.1.1.13  proven
 *   XmlDeleteByIndex  §9.1.1.4   proven
 *   XmlInsert         §9.1.1.11  proven (acyclic via Heap.dfy depth witness)
 *   XmlReplace        §9.1.1.12  proven (acyclic via Heap.dfy depth witness)
 *
 * The oracle store and the DOM tree are built with the same shape. Each test
 * checks the Dafny postcondition on the oracle result and the same shape on
 * the DOM result. The Refinement cases compare one projected child sequence
 * and the parent link of the moved node.
 */

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const { parseHTML } = require('linkedom');
const BigNumber = require('bignumber.js');
const oracle = require('../e4x-core.js');
const { XML, serialiseNode } = require('../../packages/runtime/src/index');
const { Namespace } = require('../../packages/runtime/src/Namespace');
const { setNameUri } = require('../../packages/runtime/src/nameuri');
const h = require('./helpers');

const { _dafny, E4XTypes, E4XHeap, E4XHeapOps, E4XHeapMut } = oracle;
const Hd = E4XHeap.__default;
const Ho = E4XHeapOps.__default;
const M = E4XHeapMut.__default;
const ds = s => _dafny.Seq.UnicodeFromString(s);
const bn = n => new BigNumber(n);
const num = id => (typeof id === 'number' ? id : id.toNumber());
const none = () => E4XTypes.Option.create_None();
const some = v => E4XTypes.Option.create_Some(v);
const vxml = id => E4XHeap.HValue.create_VXml(id);
const makeNs = (uri, prefix) => E4XTypes.Namespace.create_Namespace(ds(uri), prefix === null ? none() : some(ds(prefix)));

function slotAt(store, id) {
  return store[num(id)];
}

function childIds(store, id) {
  return [...slotAt(store, id).childIds].map(num);
}

function parentIsNone(store, id) {
  return slotAt(store, id).parent.$tag === 0;
}

function parentIs(store, id, parentId) {
  const parent = slotAt(store, id).parent;
  return parent.$tag === 1 && num(parent.value) === num(parentId);
}

/**
 * book (id 0)
 *   text "a"     id 1
 *   <title/>     id 2
 * plus a parentless text "c" id 3, used as the inserted/replacement node.
 */
function bookStore() {
  let store = Hd.EmptyStore();
  let bookId, textId, titleId, extraId;
  [store, bookId] = Hd.AddElement(store, some(ds('')), ds('book'));
  [store, textId] = Hd.AddText(store, ds('a'));
  [store, titleId] = Hd.AddElement(store, some(ds('')), ds('title'));
  [store, extraId] = Hd.AddText(store, ds('c'));
  store = Ho.Attach(store, bookId, bn(0), textId, false);
  store = Ho.Attach(store, bookId, bn(1), titleId, false);
  return { store, bookId, textId, titleId, extraId };
}

describe('HeapAddInScope — HeapMut.dfy#HeapAddInScope', () => {
  const ex = makeNs('urn:ex', 'ex');
  const ex2 = makeNs('urn:ex2', 'ex');
  const other = makeNs('urn:other', 'o');

  it('Oracle: same prefix is replaced and a different prefix is kept', () => {
    let { store, bookId, textId, titleId } = bookStore();
    store = M.HeapAddInScope(store, bookId, ex);
    store = M.HeapAddInScope(store, bookId, ex2);
    store = M.HeapAddInScope(store, bookId, other);
    const nss = [...slotAt(store, bookId).inScopeNamespaces].map(ns => ({
      prefix: h.dafnyStringOption(ns.prefix),
      uri: h.dafnyStr(ns.uri)
    }));
    assert.deepStrictEqual(nss, [
      { prefix: 'ex', uri: 'urn:ex2' },
      { prefix: 'o', uri: 'urn:other' }
    ]);
    assert.deepStrictEqual(childIds(store, bookId), [num(textId), num(titleId)]);
  });

  it('DOM: bindings are stored on the element and do not change attributes or toXMLString', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const el = document.createElement('book');
    el.setAttribute('id', 'isbn');
    el.appendChild(document.createElement('title'));
    const xml = new XML(el);
    const before = serialiseNode(xml.domNode);
    const attrCount = xml.attributes().length();
    const childCount = xml.children().length();

    xml.addNamespace(new Namespace('ex', 'urn:ex'));
    xml.addNamespace(new Namespace('ex', 'urn:ex2'));
    xml.addNamespace(new Namespace('o', 'urn:other'));

    const byPrefix = new Map(xml.inScopeNamespaces().map(ns => [ns.prefix, ns.uri]));
    assert.strictEqual(byPrefix.size, 2);
    assert.strictEqual(byPrefix.get('ex'), 'urn:ex2');
    assert.strictEqual(byPrefix.get('o'), 'urn:other');
    assert.strictEqual(xml.attributes().length(), attrCount);
    assert.strictEqual(xml.attributes().item(0).localName(), 'id');
    assert.strictEqual(xml.children().length(), childCount);
    assert.strictEqual(serialiseNode(xml.domNode), before);
    assert.strictEqual(xml.children().item(0).inScopeNamespaces().length, 2);
  });

  it('DOM: addNamespace on a text node throws', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const xml = new XML(document.createTextNode('a'));
    assert.throws(() => xml.addNamespace(new Namespace('ex', 'urn:ex')), TypeError);
  });

  it('DOM: a null prefix is rejected', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const xml = new XML(document.createElement('book'));
    assert.throws(() => xml.addNamespace(new Namespace('urn:ex')), TypeError);
  });
});

describe('XmlDeleteByIndex — HeapMut.dfy#XmlDeleteByIndex', () => {
  it('Oracle: index 0 drops the first child and clears its parent', () => {
    const { store: s0, bookId, textId, titleId } = bookStore();
    const out = M.XmlDeleteByIndex(s0, bookId, bn(0));
    assert.strictEqual(out.is_DeleteStore, true);
    assert.deepStrictEqual(childIds(out.store, bookId), [num(titleId)]);
    assert.strictEqual(parentIsNone(out.store, textId), true);
    assert.strictEqual(parentIs(out.store, titleId, bookId), true);
  });

  it('DOM: removeChildAt(0) matches that shape', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const book = document.createElement('book');
    const text = document.createTextNode('a');
    const title = document.createElement('title');
    book.appendChild(text);
    book.appendChild(title);
    const xml = new XML(book);
    const removed = xml.removeChildAt(0);
    assert.strictEqual(removed.domNode, text);
    assert.strictEqual(text.parentNode, null);
    assert.strictEqual(xml.children().length(), 1);
    assert.strictEqual(xml.children().item(0).domNode, title);
    assert.strictEqual(title.parentNode, book);
  });

  it('DOM: an out-of-range index throws', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const xml = new XML(document.createElement('book'));
    assert.throws(() => xml.removeChildAt(0), RangeError);
  });
});

describe('Attach — HeapOps.dfy#Attach', () => {
  it('Oracle: insert id 3 at index 1', () => {
    const { store: s0, bookId, textId, titleId, extraId } = bookStore();
    const store = Ho.Attach(s0, bookId, bn(1), extraId, false);
    assert.deepStrictEqual(childIds(store, bookId), [num(textId), num(extraId), num(titleId)]);
    assert.strictEqual(parentIs(store, extraId, bookId), true);
  });

  it('Oracle: inserting an ancestor returns InsertAncestorError', () => {
    const { store: s0, bookId, titleId } = bookStore();
    assert.strictEqual(Hd.IsSelfOrAncestor(s0, bookId, titleId), true);
    const out = M.XmlInsert(s0, titleId, bn(0), vxml(bookId), bn(2));
    assert.strictEqual(out.is_InsertAncestorError, true);
  });

  it('DOM: insertChildAt(1, parentless) matches that shape', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const book = document.createElement('book');
    const text = document.createTextNode('a');
    const title = document.createElement('title');
    const extra = document.createTextNode('c');
    book.appendChild(text);
    book.appendChild(title);
    const xml = new XML(book);
    xml.insertChildAt(1, new XML(extra));
    assert.strictEqual(book.childNodes.length, 3);
    assert.strictEqual(book.childNodes[0], text);
    assert.strictEqual(book.childNodes[1], extra);
    assert.strictEqual(book.childNodes[2], title);
    assert.strictEqual(extra.parentNode, book);
  });

  it('DOM: a node that already has a parent is rejected', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const book = document.createElement('book');
    const title = document.createElement('title');
    book.appendChild(title);
    const other = document.createElement('other');
    assert.throws(() => new XML(other).insertChildAt(0, new XML(title)), TypeError);
  });

  it('DOM: inserting an ancestor under its descendant throws HierarchyRequestError', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const book = document.createElement('book');
    const title = document.createElement('title');
    book.appendChild(title);
    assert.throws(() => new XML(title).insertChildAt(0, new XML(book)), DOMException);
  });
});

describe('XmlReplace — HeapMut.dfy#XmlReplace', () => {
  it('Oracle: replace index 0 with id 3 and clear the old parent', () => {
    const { store: s0, bookId, textId, titleId, extraId } = bookStore();
    const out = M.XmlReplace(s0, bookId, bn(0), vxml(extraId), bn(2));
    assert.strictEqual(out.is_ReplaceStore, true);
    assert.deepStrictEqual(childIds(out.store, bookId), [num(extraId), num(titleId)]);
    assert.strictEqual(parentIs(out.store, extraId, bookId), true);
    assert.strictEqual(parentIsNone(out.store, textId), true);
  });

  it('Oracle: replacing with an ancestor returns ReplaceAncestorError', () => {
    const { store: s0, bookId, titleId, extraId } = bookStore();
    const s1 = Ho.Attach(s0, titleId, bn(0), extraId, false);
    const out = M.XmlReplace(s1, titleId, bn(0), vxml(bookId), bn(2));
    assert.strictEqual(out.is_ReplaceAncestorError, true);
  });

  it('DOM: replaceChildAt(0, parentless) matches that shape', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const book = document.createElement('book');
    const text = document.createTextNode('a');
    const title = document.createElement('title');
    const extra = document.createTextNode('c');
    book.appendChild(text);
    book.appendChild(title);
    const xml = new XML(book);
    const old = xml.replaceChildAt(0, new XML(extra));
    assert.strictEqual(old.domNode, text);
    assert.strictEqual(text.parentNode, null);
    assert.strictEqual(book.childNodes[0], extra);
    assert.strictEqual(book.childNodes[1], title);
    assert.strictEqual(extra.parentNode, book);
    assert.strictEqual(book.childNodes.length, 2);
  });

  it('DOM: replacing a child with an ancestor throws HierarchyRequestError', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const book = document.createElement('book');
    const title = document.createElement('title');
    const leaf = document.createTextNode('x');
    title.appendChild(leaf);
    book.appendChild(title);
    assert.throws(() => new XML(title).replaceChildAt(0, new XML(book)), DOMException);
  });
});

function dafnyKind(slot) {
  if (slot.kind.is_Element) return 'element';
  if (slot.kind.is_Attribute) return 'attribute';
  if (slot.kind.is_Text) return 'text';
  if (slot.kind.is_Comment) return 'comment';
  return 'processing-instruction';
}

function dafnyNodeView(dafnyStore, id) {
  const slot = slotAt(dafnyStore, id);
  const kind = dafnyKind(slot);
  let localName = '';
  let uri = null;
  let text;
  if (kind === 'element') {
    localName = h.dafnyStr(slot.name.value.localName);
    uri = h.dafnyStringOption(slot.name.value.uri);
    text = [...slot.childIds]
      .filter(cid => dafnyKind(slotAt(dafnyStore, cid)) === 'text')
      .map(cid => h.dafnyStr(slotAt(dafnyStore, cid).value))
      .join('');
  } else if (kind === 'attribute') {
    localName = h.dafnyStr(slot.name.value.localName);
    uri = h.dafnyStringOption(slot.name.value.uri);
    text = h.dafnyStr(slot.value);
  } else if (kind === 'text' || kind === 'comment') {
    text = h.dafnyStr(slot.value);
  } else {
    localName = h.dafnyStr(slot.name.value.localName);
    text = h.dafnyStr(slot.value);
  }
  return {
    kind,
    localName,
    uri,
    text,
    parent: slot.parent.$tag === 0 ? null : 'set'
  };
}

function dafnyChildren(dafnyStore, id) {
  return [...slotAt(dafnyStore, id).childIds].map(cid => dafnyNodeView(dafnyStore, cid));
}

function runtimeNode(runtimeXml) {
  const kind = runtimeXml.nodeKind();
  const runtimeName = kind === 'text' || kind === 'comment' ? null : runtimeXml.name();
  let text = '';
  if (kind === 'text' || kind === 'comment') text = runtimeXml.toString();
  else if (kind === 'element') {
    const runtimeKids = runtimeXml.children();
    const parts = [];
    for (let i = 0; i < runtimeKids.length(); i++) {
      if (runtimeKids.item(i).nodeKind() === 'text') parts.push(runtimeKids.item(i).toString());
    }
    text = parts.join('');
  }
  return {
    kind,
    localName: runtimeName ? runtimeName.localName : '',
    uri: runtimeName ? runtimeName.uri : null,
    text,
    parent: runtimeXml.parent() == null ? null : 'set'
  };
}

function runtimeChildren(runtimeXml) {
  const runtimeKids = runtimeXml.children();
  const out = [];
  for (let i = 0; i < runtimeKids.length(); i++) out.push(runtimeNode(runtimeKids.item(i)));
  return out;
}

// bookStore() stores uri "". linkedom createElement stamps the XHTML namespace,
// so the element uri is stamped "" before the projection.
function runtimeBook() {
  const { document } = parseHTML('<!DOCTYPE html><html></html>');
  const domBook = document.createElement('book');
  const domText = document.createTextNode('a');
  const domTitle = document.createElement('title');
  const domExtra = document.createTextNode('c');
  setNameUri(domBook, '');
  setNameUri(domTitle, '');
  domBook.appendChild(domText);
  domBook.appendChild(domTitle);
  return { runtimeXml: new XML(domBook), domText, domExtra };
}

describe('Heap mutation refinement', () => {
  it('Refinement: XmlDeleteByIndex and removeChildAt', () => {
    const { store: s0, bookId, textId } = bookStore();
    const out = M.XmlDeleteByIndex(s0, bookId, bn(0));
    assert.strictEqual(out.is_DeleteStore, true);
    const { runtimeXml, domText } = runtimeBook();
    runtimeXml.removeChildAt(0);
    assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(out.store, bookId));
    assert.strictEqual(runtimeNode(new XML(domText)).parent, dafnyNodeView(out.store, textId).parent);
  });

  it('Refinement: Attach and insertChildAt', () => {
    const { store: s0, bookId, extraId } = bookStore();
    const store = Ho.Attach(s0, bookId, bn(1), extraId, false);
    const { runtimeXml, domExtra } = runtimeBook();
    runtimeXml.insertChildAt(1, new XML(domExtra));
    assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(store, bookId));
    assert.strictEqual(runtimeNode(new XML(domExtra)).parent, dafnyNodeView(store, extraId).parent);
  });

  it('Refinement: XmlReplace and replaceChildAt', () => {
    const { store: s0, bookId, textId, extraId } = bookStore();
    const out = M.XmlReplace(s0, bookId, bn(0), vxml(extraId), bn(2));
    assert.strictEqual(out.is_ReplaceStore, true);
    const { runtimeXml, domText, domExtra } = runtimeBook();
    runtimeXml.replaceChildAt(0, new XML(domExtra));
    assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(out.store, bookId));
    assert.strictEqual(runtimeNode(new XML(domText)).parent, dafnyNodeView(out.store, textId).parent);
    assert.strictEqual(runtimeNode(new XML(domExtra)).parent, dafnyNodeView(out.store, extraId).parent);
  });
});
