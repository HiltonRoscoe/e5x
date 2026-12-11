'use strict';

/**
 * Oracle conformance for the mutation layer (dafny/E4xMutations.dfy).
 *
 *   AddNamespaceBinding  §9.1.1.13  proven
 *   DeleteChild          §9.1.1.3   proven
 *   InsertChild          §9.1.1.11  axiomatized (Acyclic assume)
 *   ReplaceChild         §9.1.1.12  axiomatized (Acyclic assume)
 *
 * The oracle store and the DOM tree are built with the same shape. Each test
 * checks the Dafny postcondition on the oracle result and the same shape on
 * the DOM result. The Refinement cases compare one projected child sequence
 * and the parent link of the moved node.
 */

const { assert } = require('chai');
const { parseHTML } = require('linkedom');
const BigNumber = require('bignumber.js');
const oracle = require('../node-model.js');
const { XML, serialiseNode } = require('../../packages/runtime/src/index');
const { Namespace } = require('../../packages/runtime/src/Namespace');
const { setNameUri } = require('../../packages/runtime/src/nameuri');
const h = require('./helpers');

const { _dafny, Xdm, E4xMutations } = oracle;
const M = E4xMutations.__default;
const ds = s => _dafny.Seq.UnicodeFromString(s);
const bn = n => new BigNumber(n);
const none = () => Xdm.Option.create_None();
const some = id => Xdm.Option.create_Some(id);

function qname(local) {
  return Xdm.QName.create_QName(ds(''), ds(local), ds(''));
}

function elem(local, childIds, parent) {
  return Xdm.XdmNodeData.create_XdmElemNode(
    qname(local),
    _dafny.Seq.of(...childIds),
    _dafny.Seq.of(),
    _dafny.Set.Empty,
    parent
  );
}

function textNode(value, parent) {
  return Xdm.XdmNodeData.create_XdmTextNode(ds(value), parent);
}

function freshStore(entries) {
  let store = new _dafny.Map();
  for (const [id, node] of entries) store = store.update(bn(id), node);
  return store;
}

function childIds(store, id) {
  return [...store.get(bn(id)).childIds].map(n => n.toNumber());
}

function parentIsNone(store, id) {
  return store.get(bn(id)).parent.$tag === 0;
}

function parentIs(store, id, parentId) {
  const parent = store.get(bn(id)).parent;
  return parent.$tag === 1 && parent.v.toNumber() === parentId;
}

/**
 * book
 *   text "a"     id 1
 *   <title/>     id 2
 * plus a parentless text "c" id 3, used as the inserted/replacement node.
 */
function bookStore() {
  return freshStore([
    [1, textNode('a', some(bn(0)))],
    [2, elem('title', [], some(bn(0)))],
    [3, textNode('c', none())],
    [0, elem('book', [bn(1), bn(2)], none())]
  ]);
}

describe('AddNamespaceBinding — E4xMutations.dfy#AddNamespaceBinding', () => {
  const ex = Xdm.NamespaceBinding.create_NSBinding(ds('ex'), ds('urn:ex'));
  const ex2 = Xdm.NamespaceBinding.create_NSBinding(ds('ex'), ds('urn:ex2'));
  const other = Xdm.NamespaceBinding.create_NSBinding(ds('o'), ds('urn:other'));

  it('Oracle: same prefix is replaced and a different prefix is kept', () => {
    let store = bookStore();
    store = M.AddNamespaceBinding(store, bn(0), ex);
    store = M.AddNamespaceBinding(store, bn(0), ex2);
    store = M.AddNamespaceBinding(store, bn(0), other);
    const set = store.get(bn(0)).nsBind;
    assert.isTrue(set.contains(ex2));
    assert.isTrue(set.contains(other));
    assert.isFalse(set.contains(ex));
    assert.strictEqual(set.length, 2);
    assert.deepStrictEqual(childIds(store, 0), [1, 2]);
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

describe('DeleteChild — E4xMutations.dfy#DeleteChild', () => {
  it('Oracle: index 0 drops the first child and clears its parent', () => {
    const store = M.DeleteChild(bookStore(), bn(0), bn(0));
    assert.deepStrictEqual(childIds(store, 0), [2]);
    assert.isTrue(parentIsNone(store, 1));
    assert.isTrue(parentIs(store, 2, 0));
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
    assert.isNull(text.parentNode);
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

describe('InsertChild — E4xMutations.dfy#InsertChild', () => {
  it('Oracle: insert id 3 at index 1', () => {
    const store = M.InsertChild(bookStore(), bn(0), bn(1), bn(3));
    assert.deepStrictEqual(childIds(store, 0), [1, 3, 2]);
    assert.isTrue(parentIs(store, 3, 0));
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
});

describe('ReplaceChild — E4xMutations.dfy#ReplaceChild', () => {
  it('Oracle: replace index 0 with id 3 and clear the old parent', () => {
    const store = M.ReplaceChild(bookStore(), bn(0), bn(0), bn(3));
    assert.deepStrictEqual(childIds(store, 0), [3, 2]);
    assert.isTrue(parentIs(store, 3, 0));
    assert.isTrue(parentIsNone(store, 1));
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
    assert.isNull(text.parentNode);
    assert.strictEqual(book.childNodes[0], extra);
    assert.strictEqual(book.childNodes[1], title);
    assert.strictEqual(extra.parentNode, book);
    assert.strictEqual(book.childNodes.length, 2);
  });
});

function dafnyKind(dafnyNode) {
  if (dafnyNode.is_XdmElemNode) return 'element';
  if (dafnyNode.is_XdmAttrNode) return 'attribute';
  if (dafnyNode.is_XdmTextNode) return 'text';
  if (dafnyNode.is_XdmCommentNode) return 'comment';
  return 'processing-instruction';
}

function idNum(id) {
  return typeof id === 'number' ? id : id.toNumber();
}

function dafnyNodeView(dafnyStore, id) {
  const dafnyNode = dafnyStore.get(bn(idNum(id)));
  const kind = dafnyKind(dafnyNode);
  let localName = '';
  let uri = null;
  let text = '';
  if (kind === 'element') {
    localName = h.dafnyStr(dafnyNode.name.localName);
    uri = h.dafnyStr(dafnyNode.name.uri);
    text = [...dafnyNode.childIds]
      .filter(cid => dafnyKind(dafnyStore.get(cid)) === 'text')
      .map(cid => h.dafnyStr(dafnyStore.get(cid).value))
      .join('');
  } else if (kind === 'attribute') {
    localName = h.dafnyStr(dafnyNode.name.localName);
    uri = h.dafnyStr(dafnyNode.name.uri);
    text = h.dafnyStr(dafnyNode.value);
  } else if (kind === 'text' || kind === 'comment') {
    text = h.dafnyStr(dafnyNode.value);
  } else {
    localName = h.dafnyStr(dafnyNode.target);
    text = h.dafnyStr(dafnyNode.content);
  }
  return {
    kind,
    localName,
    uri,
    text,
    parent: dafnyNode.parent.$tag === 0 ? null : 'set'
  };
}

function dafnyChildren(dafnyStore, id) {
  return [...dafnyStore.get(bn(idNum(id))).childIds].map(cid => dafnyNodeView(dafnyStore, cid));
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

// qname() stores uri "". linkedom createElement stamps the XHTML namespace,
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

describe('XDM mutation refinement', () => {
  it('Refinement: DeleteChild and removeChildAt', () => {
    const dafnyStore = M.DeleteChild(bookStore(), bn(0), bn(0));
    const { runtimeXml, domText } = runtimeBook();
    runtimeXml.removeChildAt(0);
    assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(dafnyStore, 0));
    assert.strictEqual(runtimeNode(new XML(domText)).parent, dafnyNodeView(dafnyStore, 1).parent);
  });

  it('Refinement: InsertChild and insertChildAt', () => {
    const dafnyStore = M.InsertChild(bookStore(), bn(0), bn(1), bn(3));
    const { runtimeXml, domExtra } = runtimeBook();
    runtimeXml.insertChildAt(1, new XML(domExtra));
    assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(dafnyStore, 0));
    assert.strictEqual(runtimeNode(new XML(domExtra)).parent, dafnyNodeView(dafnyStore, 3).parent);
  });

  it('Refinement: ReplaceChild and replaceChildAt', () => {
    const dafnyStore = M.ReplaceChild(bookStore(), bn(0), bn(0), bn(3));
    const { runtimeXml, domText, domExtra } = runtimeBook();
    runtimeXml.replaceChildAt(0, new XML(domExtra));
    assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(dafnyStore, 0));
    assert.strictEqual(runtimeNode(new XML(domText)).parent, dafnyNodeView(dafnyStore, 1).parent);
    assert.strictEqual(runtimeNode(new XML(domExtra)).parent, dafnyNodeView(dafnyStore, 3).parent);
  });
});
