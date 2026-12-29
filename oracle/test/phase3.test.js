'use strict';

/**
 * ECMA-357 2nd Edition §9.1.1.2–.4, §9.1.1.10–.12, §9.2.1.2, §9.2.1.3,
 * §9.2.1.10, §11.3.1, §11.6.1, §11.6.2, §13.4.4.3, §13.4.4.7,
 * §13.4.4.17–.19, §13.4.4.23, §13.4.4.24, §13.4.4.27, §13.4.4.29,
 * §13.4.4.32, §13.4.4.33, and §13.5.4.17.
 *
 * @proof dafny/Heap.dfy#ChildIndex
 * @proof dafny/Heap.dfy#ParentOf
 * @proof dafny/Heap.dfy#ListParent
 * @proof dafny/Heap.dfy#InScopeNamespacesOf
 * @proof dafny/Heap.dfy#NamespaceDeclarationsOf
 * @proof dafny/HeapMut.dfy#XmlPut
 * @proof dafny/HeapMut.dfy#XmlDelete
 * @proof dafny/HeapMut.dfy#XmlInsert
 * @proof dafny/HeapMut.dfy#XmlReplace
 * @proof dafny/HeapMut.dfy#AppendChild
 * @proof dafny/HeapMut.dfy#PrependChild
 * @proof dafny/HeapMut.dfy#InsertChildAfter
 * @proof dafny/HeapMut.dfy#InsertChildBefore
 * @proof dafny/HeapMut.dfy#SetChildren
 * @proof dafny/HeapMut.dfy#ReplaceCall
 * @proof dafny/HeapMut.dfy#AssignXml
 * @proof dafny/HeapMut.dfy#DeleteXmlRef
 * @proof dafny/HeapMut.dfy#ListResolve
 * @proof dafny/HeapMut.dfy#ListPut
 * @proof dafny/HeapMut.dfy#AssignList
 * @proof dafny/HeapMut.dfy#DeleteListRef
 */

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const BigNumber = require('bignumber.js');
const { parseHTML } = require('linkedom');
const oracle = require('../e4x-core.js');
const h = require('./helpers');
const { XML, setDefaultNamespace } = require('../../packages/runtime/src/index');
const { setNameUri } = require('../../packages/runtime/src/nameuri');

const { _dafny, E4XTypes, E4XHeap, E4XHeapMut } = oracle;
const Hd = E4XHeap.__default;
const M = E4XHeapMut.__default;
const H = E4XHeap;
const ds = s => _dafny.Seq.UnicodeFromString(s);
const none = () => E4XTypes.Option.create_None();
const some = v => E4XTypes.Option.create_Some(v);
const bn = n => new BigNumber(n);
const n = x => (typeof x === 'number' ? x : x.toNumber());
const same = (a, b) => (a.eq ? a.eq(b) : a === b);

function uriOpt(uri) {
  return uri === null ? none() : some(ds(uri));
}

function childQuery(local, uri) {
  return E4XTypes.XMLPropertyKey.create_ChildQuery(ds(local), uriOpt(uri));
}

function attrQuery(local, uri) {
  return E4XTypes.XMLPropertyKey.create_AttrQuery(ds(local), uriOpt(uri));
}

function numKey(i) {
  return E4XTypes.XMLPropertyKey.create_NumericKey(bn(i));
}

function vstring(text) {
  return H.HValue.create_VString(ds(text));
}

function vxml(id) {
  return H.HValue.create_VXml(id);
}

function vlist(list) {
  return H.HValue.create_VList(list);
}

function ns(uri, prefix) {
  return E4XTypes.Namespace.create_Namespace(ds(uri), uriOpt(prefix));
}

function hlist(items, target, prop) {
  return H.HList.create_HList(_dafny.Seq.of(...items), target, prop);
}

const targetNone = () => H.HTarget.create_TargetNone();
const targetXml = id => H.HTarget.create_TargetXml(id);
const targetList = list => H.HTarget.create_TargetList(list);
const propNone = () => H.HProp.create_PropNone();
const propKey = key => H.HProp.create_PropKey(key);

function addEl(store, local, uri = null) {
  const r = Hd.AddElement(store, uriOpt(uri), ds(local));
  return { store: r[0], id: r[1] };
}

function addAttr(store, local, text, uri = '') {
  const r = Hd.AddAttribute(store, uriOpt(uri), ds(local), ds(text));
  return { store: r[0], id: r[1] };
}

function addBoxed(store, local, uri, namespaces) {
  const name = E4XTypes.QName.create_QName(some(ds(uri)), ds(local));
  const r = Hd.AddElementSlot(store, name, _dafny.Seq.of(...namespaces));
  return { store: r[0], id: r[1] };
}

function link(store, parent, index, child) {
  const r = M.XmlInsert(store, parent, bn(index), vxml(child), bn(2));
  assert.ok(r.is_InsertStore);
  return r.store;
}

function at(store, id) {
  return store[n(id)];
}

function localOf(slot) {
  return h.dafnyStr(slot.name.value.localName);
}

function uriOf(slot) {
  return h.dafnyStringOption(slot.name.value.uri);
}

function textOf(slot) {
  return h.dafnyStr(slot.value);
}

function nsOf(namespace) {
  return { uri: h.dafnyStr(namespace.uri), prefix: h.dafnyStringOption(namespace.prefix) };
}

describe('ECMA-357 §9 and §13 parent and mutation', () => {
  it('childIndex is -1 for a root and an attribute, and the child position after append', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;
    assert.strictEqual(n(Hd.ChildIndex(store, root.id)), -1);

    const a = addEl(store, 'a');
    store = a.store;
    const b = addEl(store, 'b');
    store = b.store;
    store = link(store, root.id, 0, a.id);
    store = link(store, root.id, 1, b.id);
    assert.strictEqual(n(Hd.ChildIndex(store, a.id)), 0);
    assert.strictEqual(n(Hd.ChildIndex(store, b.id)), 1);

    const put = M.XmlPut(store, root.id, attrQuery('id', ''), vstring('5'), ds(''));
    assert.ok(put.is_PutStore);
    const attrId = at(put.store, root.id).attributeIds[0];
    assert.strictEqual(n(Hd.ChildIndex(put.store, attrId)), -1);
  });

  it('parent is the id, null, or missing when the list disagrees or is empty', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;
    const a = addEl(store, 'a');
    store = a.store;
    const b = addEl(store, 'b');
    store = b.store;
    const other = addEl(store, 'other');
    store = other.store;

    assert.ok(Hd.ParentOf(store, a.id).is_ParentIsNull);
    assert.ok(Hd.ListParent(store, _dafny.Seq.of()).is_ParentMissing);
    assert.ok(Hd.ListParent(store, _dafny.Seq.of(a.id, b.id)).is_ParentIsNull);

    store = link(store, root.id, 0, a.id);
    store = link(store, root.id, 1, b.id);
    const parent = Hd.ParentOf(store, a.id);
    assert.ok(parent.is_ParentNode);
    assert.ok(same(parent.id, root.id));
    const agreed = Hd.ListParent(store, _dafny.Seq.of(a.id, b.id));
    assert.ok(agreed.is_ParentNode);
    assert.ok(same(agreed.id, root.id));
    assert.ok(Hd.ListParent(store, _dafny.Seq.of(a.id, other.id)).is_ParentMissing);
  });

  it('in-scope walk keeps the first prefix and sees a parent namespace', () => {
    let store = Hd.EmptyStore();
    const parent = addBoxed(store, 'p', 'http://e', [
      ns('http://parent', 'p'),
      ns('http://r', 'r')
    ]);
    store = parent.store;
    const child = addBoxed(store, 'c', 'http://e', [
      ns('http://child', 'p'),
      ns('http://q', 'q')
    ]);
    store = child.store;
    store = link(store, parent.id, 0, child.id);
    const visible = Array.from(Hd.InScopeNamespacesOf(store, child.id), nsOf);
    assert.deepStrictEqual(visible, [
      { uri: 'http://child', prefix: 'p' },
      { uri: 'http://q', prefix: 'q' },
      { uri: 'http://r', prefix: 'r' }
    ]);
  });

  it('namespaceDeclarations omits an ancestor binding with the same prefix and uri', () => {
    let store = Hd.EmptyStore();
    const parent = addBoxed(store, 'p', 'http://e', [
      ns('http://parent', 'p'),
      ns('http://r', 'r')
    ]);
    store = parent.store;
    const child = addBoxed(store, 'c', 'http://e', [
      ns('http://parent', 'p'),
      ns('http://q', 'q'),
      ns('http://other', 'r')
    ]);
    store = child.store;
    store = link(store, parent.id, 0, child.id);
    const decls = Array.from(Hd.NamespaceDeclarationsOf(store, child.id), nsOf);
    assert.deepStrictEqual(decls, [
      { uri: 'http://q', prefix: 'q' },
      { uri: 'http://other', prefix: 'r' }
    ]);
  });

  it('numeric [[Put]] is TypeError, @id stores Some(""), and @* allocates nothing', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;

    const numeric = M.XmlPut(store, root.id, numKey(0), vstring('x'), ds('http://default'));
    assert.ok(numeric.is_PutTypeError);

    const star = M.XmlPut(store, root.id, attrQuery('*', ''), vstring('x'), ds(''));
    assert.ok(star.is_PutStore);
    assert.strictEqual(at(star.store, root.id).attributeIds.length, 0);

    const id = M.XmlPut(store, root.id, attrQuery('id', ''), vstring('5'), ds('http://default'));
    assert.ok(id.is_PutStore);
    const attr = at(id.store, at(id.store, root.id).attributeIds[0]);
    assert.ok(attr.kind.is_Attribute);
    assert.strictEqual(localOf(attr), 'id');
    assert.strictEqual(uriOf(attr), '');
    assert.strictEqual(textOf(attr), '5');
  });

  it('[[Put]] of a missing name uses the default namespace uri', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;
    const put = M.XmlPut(store, root.id, childQuery('item', null), vstring('hi'), ds('http://default'));
    assert.ok(put.is_PutStore);
    const child = at(put.store, at(put.store, root.id).childIds[0]);
    assert.ok(child.kind.is_Element);
    assert.strictEqual(localOf(child), 'item');
    assert.strictEqual(uriOf(child), 'http://default');
    const text = at(put.store, child.childIds[0]);
    assert.ok(text.kind.is_Text);
    assert.strictEqual(textOf(text), 'hi');
  });

  it('[[Insert]] past length is unchanged, and an ancestor is an error by id', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;
    const child = addEl(store, 'child');
    store = child.store;
    store = link(store, root.id, 0, child.id);

    const past = M.XmlInsert(store, root.id, bn(5), vstring('z'), bn(2));
    assert.ok(past.is_InsertStore);
    assert.strictEqual(at(past.store, root.id).childIds.length, 1);

    const cycle = M.XmlInsert(store, child.id, bn(0), vxml(root.id), bn(2));
    assert.ok(cycle.is_InsertAncestorError);
  });

  it('[[Replace]] of a string stays text, and an ancestor element is an error', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;
    const child = addEl(store, 'child');
    store = child.store;
    store = link(store, root.id, 0, child.id);

    const replaced = M.XmlReplace(store, root.id, bn(0), vstring('<a/>'), bn(2));
    assert.ok(replaced.is_ReplaceStore);
    const text = at(replaced.store, at(replaced.store, root.id).childIds[0]);
    assert.ok(text.kind.is_Text);
    assert.ok(text.name.is_None);
    assert.strictEqual(textOf(text), '<a/>');

    const cycle = M.XmlReplace(store, child.id, bn(0), vxml(root.id), bn(2));
    assert.ok(cycle.is_ReplaceAncestorError);
  });

  it('[[Delete]] compacts the child list and clears the parent', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;
    const a = addEl(store, 'a');
    store = a.store;
    const b = addEl(store, 'b');
    store = b.store;
    store = link(store, root.id, 0, a.id);
    store = link(store, root.id, 1, b.id);

    const deleted = M.XmlDelete(store, root.id, childQuery('a', null));
    assert.ok(deleted.is_DeleteStore);
    assert.strictEqual(at(deleted.store, root.id).childIds.length, 1);
    assert.ok(same(at(deleted.store, root.id).childIds[0], b.id));
    assert.ok(at(deleted.store, a.id).parent.is_None);
    assert.strictEqual(n(Hd.ChildIndex(deleted.store, b.id)), 0);
  });

  it('appendChild, prependChild, insertChildAfter, insertChildBefore, setChildren, and replace', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;

    const appended = M.AppendChild(store, root.id, vstring('hi'));
    assert.ok(appended.is_CallStore);
    store = appended.store;
    assert.strictEqual(at(store, root.id).childIds.length, 1);
    assert.strictEqual(textOf(at(store, at(store, root.id).childIds[0])), 'hi');

    const extra = addEl(store, 'extra');
    store = extra.store;
    const prepended = M.PrependChild(store, root.id, vxml(extra.id));
    assert.ok(prepended.is_CallStore);
    store = prepended.store;
    assert.strictEqual(at(store, root.id).childIds.length, 2);
    assert.ok(same(at(store, root.id).childIds[0], extra.id));
    assert.strictEqual(textOf(at(store, at(store, root.id).childIds[1])), 'hi');

    const after = addEl(store, 'after');
    store = after.store;
    const insertedAfter = M.InsertChildAfter(store, root.id, none(), vxml(after.id));
    assert.ok(insertedAfter.is_CallStore);
    store = insertedAfter.store;
    assert.strictEqual(at(store, root.id).childIds.length, 3);
    assert.ok(same(at(store, root.id).childIds[0], after.id));
    assert.ok(same(at(store, root.id).childIds[1], extra.id));
    assert.strictEqual(textOf(at(store, at(store, root.id).childIds[2])), 'hi');

    const before = addEl(store, 'before');
    store = before.store;
    const insertedBefore = M.InsertChildBefore(store, root.id, none(), vxml(before.id));
    assert.ok(insertedBefore.is_CallStore);
    store = insertedBefore.store;
    const kids = at(store, root.id).childIds;
    assert.strictEqual(kids.length, 4);
    assert.ok(same(kids[kids.length - 1], before.id));

    const text = addEl(store, 'textHost');
    store = text.store;
    const set = M.SetChildren(store, text.id, vstring('t'), ds(''));
    assert.ok(set.is_CallStore);
    store = set.store;
    const only = at(store, at(store, text.id).childIds[0]);
    assert.ok(only.kind.is_Text);
    assert.strictEqual(textOf(only), 't');

    const renamed = M.ReplaceCall(store, text.id, numKey(0), vstring('z'));
    assert.ok(renamed.is_CallStore);
    assert.strictEqual(textOf(at(renamed.store, at(renamed.store, text.id).childIds[0])), 'z');

    const missed = M.ReplaceCall(store, text.id, childQuery('missing', null), vstring('nope'));
    assert.ok(missed.is_CallStore);
    assert.strictEqual(at(missed.store, text.id).childIds.length, 1);
    assert.strictEqual(textOf(at(missed.store, at(missed.store, text.id).childIds[0])), 't');

    const starred = M.ReplaceCall(store, text.id, childQuery('*', null), vstring('<a/>'));
    assert.ok(starred.is_CallStore);
    const starText = at(starred.store, at(starred.store, text.id).childIds[0]);
    assert.ok(starText.kind.is_Text);
    assert.strictEqual(textOf(starText), '<a/>');
  });

  it('list [[ResolveValue]] creates the named child, and no target is null', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;
    const aimed = hlist([], targetXml(root.id), propKey(childQuery('item', null)));
    const resolved = M.ListResolve(store, aimed, ds('http://default'), bn(2));
    assert.ok(resolved.is_ResolvedList);
    const child = at(resolved.store, at(resolved.store, root.id).childIds[0]);
    assert.ok(child.kind.is_Element);
    assert.strictEqual(localOf(child), 'item');
    assert.strictEqual(uriOf(child), 'http://default');

    const bare = hlist([], targetNone(), propNone());
    const missing = M.ListResolve(store, bare, ds('http://default'), bn(2));
    assert.ok(missing.is_ResolveNull);
  });

  it('numeric list [[Put]] past the end writes text, an attribute, or the one-item host', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;

    const named = hlist([], targetXml(root.id), propKey(childQuery('item', '')));
    const asText = M.ListPut(store, named, numKey(0), vstring('<a/>'), ds(''), bn(4));
    assert.ok(asText.is_ListPutStore);
    const textHost = at(asText.store, root.id);
    assert.strictEqual(textHost.childIds.length, 1);
    const text = at(asText.store, textHost.childIds[0]);
    assert.ok(text.kind.is_Text);
    assert.strictEqual(textOf(text), '<a/>');

    const starred = hlist([], targetXml(root.id), propKey(childQuery('*', null)));
    const starPut = M.ListPut(store, starred, numKey(1), vstring('star'), ds(''), bn(4));
    assert.ok(starPut.is_ListPutStore);
    const starChild = at(starPut.store, at(starPut.store, root.id).childIds[0]);
    assert.ok(starChild.kind.is_Text);
    assert.strictEqual(textOf(starChild), 'star');

    const host = addEl(store, 'host');
    store = host.store;
    const inner = hlist([host.id], targetNone(), propNone());
    const outer = hlist([], targetList(inner), propKey(attrQuery('id', '')));
    const collapsed = M.ListPut(store, outer, numKey(3), vstring('v'), ds(''), bn(4));
    assert.ok(collapsed.is_ListPutStore);
    const attr = at(collapsed.store, at(collapsed.store, host.id).attributeIds[0]);
    assert.ok(attr.kind.is_Attribute);
    assert.strictEqual(localOf(attr), 'id');
    assert.strictEqual(uriOf(attr), '');
    assert.strictEqual(textOf(attr), 'v');
  });

  it('delete and assignment call [[Delete]] and [[Put]]', () => {
    let store = Hd.EmptyStore();
    const root = addEl(store, 'root');
    store = root.store;
    const child = addEl(store, 'child');
    store = child.store;
    store = link(store, root.id, 0, child.id);

    const assigned = M.AssignXml(store, root.id, numKey(0), vstring('x'), ds(''));
    assert.ok(assigned.is_PutTypeError);

    const removed = M.DeleteXmlRef(store, root.id, childQuery('child', null));
    assert.ok(removed.is_DeleteStore);
    assert.strictEqual(at(removed.store, root.id).childIds.length, 0);
    assert.ok(at(removed.store, child.id).parent.is_None);

    const host = addEl(store, 'host');
    store = host.store;
    const list = hlist([host.id], targetNone(), propNone());
    const put = M.AssignList(store, list, childQuery('item', null), vstring('hi'), ds('urn:ns'));
    assert.ok(put.is_ListPutStore);
    const created = at(put.store, at(put.store, host.id).childIds[0]);
    assert.ok(created.kind.is_Element);
    assert.strictEqual(localOf(created), 'item');
    assert.strictEqual(uriOf(created), 'urn:ns');

    const items = hlist([child.id], targetNone(), propNone());
    const shortened = M.DeleteListRef(store, items, numKey(0));
    assert.strictEqual(shortened[1].items.length, 0);
    assert.ok(at(shortened[0], child.id).parent.is_None);
  });
});

function dafnyKind(dafnySlot) {
  if (dafnySlot.kind.is_Element) return 'element';
  if (dafnySlot.kind.is_Attribute) return 'attribute';
  if (dafnySlot.kind.is_Text) return 'text';
  if (dafnySlot.kind.is_Comment) return 'comment';
  return 'processing-instruction';
}

function dafnyNode(dafnyStore, id) {
  const dafnySlot = at(dafnyStore, id);
  const kind = dafnyKind(dafnySlot);
  const named = dafnySlot.name.is_Some;
  let text = '';
  if (kind === 'text' || kind === 'comment' || kind === 'attribute') text = h.dafnyStr(dafnySlot.value);
  else if (kind === 'element') {
    text = [...dafnySlot.childIds]
      .filter(cid => dafnyKind(at(dafnyStore, cid)) === 'text')
      .map(cid => h.dafnyStr(at(dafnyStore, cid).value))
      .join('');
  }
  return {
    kind,
    localName: named ? h.dafnyStr(dafnySlot.name.value.localName) : '',
    uri: named ? h.dafnyStringOption(dafnySlot.name.value.uri) : null,
    text,
    parent: dafnySlot.parent.is_None ? null : 'set'
  };
}

function dafnyChildren(dafnyStore, id) {
  return [...at(dafnyStore, id).childIds].map(cid => dafnyNode(dafnyStore, cid));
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

function runtimeElement(domDocument, local, uri) {
  const domNode = domDocument.createElement(local);
  setNameUri(domNode, uri);
  return new XML(domNode);
}

describe('Heap mutation refinement', () => {
  function domDocument() {
    return parseHTML('<!DOCTYPE html><html></html>').document;
  }

  it('Refinement: [[Put]] of a name and [[Delete]] of that name', () => {
    let dafnyStore = Hd.EmptyStore();
    const dafnyRoot = addEl(dafnyStore, 'root');
    dafnyStore = dafnyRoot.store;
    const dafnyPut = M.XmlPut(dafnyStore, dafnyRoot.id, childQuery('item', null), vstring('hi'), ds('http://default'));
    assert.ok(dafnyPut.is_PutStore);

    const runtimeXml = runtimeElement(domDocument(), 'root', null);
    setDefaultNamespace('http://default');
    try {
      runtimeXml.item = 'hi';
      assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(dafnyPut.store, dafnyRoot.id));
    } finally {
      setDefaultNamespace('');
    }

    const dafnyRemoved = M.XmlDelete(dafnyPut.store, dafnyRoot.id, childQuery('item', null));
    assert.ok(dafnyRemoved.is_DeleteStore);
    const dafnyGone = at(dafnyRemoved.store, at(dafnyPut.store, dafnyRoot.id).childIds[0]);
    setDefaultNamespace('http://default');
    try {
      const runtimeChild = runtimeXml.children().item(0);
      delete runtimeXml.item;
      assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(dafnyRemoved.store, dafnyRoot.id));
      assert.strictEqual(runtimeNode(runtimeChild).parent, dafnyGone.parent.is_None ? null : 'set');
    } finally {
      setDefaultNamespace('');
    }
  });

  it('Refinement: append, prepend, insert, setChildren, and replace shift existing children', () => {
    const document = domDocument();

    let dafnyStore = Hd.EmptyStore();
    const dafnyRoot = addEl(dafnyStore, 'root');
    dafnyStore = dafnyRoot.store;
    const runtimeXml = runtimeElement(document, 'root', null);
    const dafnyAppended = M.AppendChild(dafnyStore, dafnyRoot.id, vstring('hi'));
    runtimeXml.appendChild('hi');
    assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(dafnyAppended.store, dafnyRoot.id));

    // Prepend onto a non-empty parent shifts existing children right (§9.1.1.11)
    dafnyStore = dafnyAppended.store;
    const dafnyExtra = addEl(dafnyStore, 'extra');
    dafnyStore = dafnyExtra.store;
    const dafnyPrepended = M.PrependChild(dafnyStore, dafnyRoot.id, vxml(dafnyExtra.id));
    assert.ok(dafnyPrepended.is_CallStore);
    runtimeXml.prependChild(runtimeElement(document, 'extra', null));
    assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(dafnyPrepended.store, dafnyRoot.id));
    assert.strictEqual(runtimeXml.children().length(), 2);

    // Prepend string onto a non-empty parent also shifts existing children right
    const dafnyPreText = M.PrependChild(dafnyPrepended.store, dafnyRoot.id, vstring('lead'));
    assert.ok(dafnyPreText.is_CallStore);
    runtimeXml.prependChild('lead');
    assert.deepStrictEqual(runtimeChildren(runtimeXml), dafnyChildren(dafnyPreText.store, dafnyRoot.id));
    assert.strictEqual(runtimeXml.children().length(), 3);

    // insertChildAfter(null, ...) onto a non-empty parent inserts at index 0
    dafnyStore = dafnyPreText.store;
    const dafnyAfter = addEl(dafnyStore, 'after');
    dafnyStore = dafnyAfter.store;
    const dafnyInsertedAfter = M.InsertChildAfter(dafnyStore, dafnyRoot.id, none(), vxml(dafnyAfter.id));
    assert.ok(dafnyInsertedAfter.is_CallStore);
    runtimeXml.insertChildAfter(null, runtimeElement(document, 'after', null));
    assert.deepStrictEqual(
      runtimeChildren(runtimeXml),
      dafnyChildren(dafnyInsertedAfter.store, dafnyRoot.id)
    );
    assert.strictEqual(runtimeXml.children().length(), 4);

    // insertChildBefore(existing, ...) inserts before existing child without overwriting
    dafnyStore = dafnyInsertedAfter.store;
    const dafnyMid = addEl(dafnyStore, 'mid');
    dafnyStore = dafnyMid.store;
    const dafnyInsertedMid = M.InsertChildBefore(
      dafnyStore, dafnyRoot.id, some(dafnyExtra.id), vxml(dafnyMid.id)
    );
    assert.ok(dafnyInsertedMid.is_CallStore);
    const runtimeExtra = runtimeXml.children().item(2);
    runtimeXml.insertChildBefore(runtimeExtra, runtimeElement(document, 'mid', null));
    assert.deepStrictEqual(
      runtimeChildren(runtimeXml),
      dafnyChildren(dafnyInsertedMid.store, dafnyRoot.id)
    );
    assert.strictEqual(runtimeXml.children().length(), 5);

    // insertChildBefore(null, ...) appends at the end
    dafnyStore = dafnyInsertedMid.store;
    const dafnyBefore = addEl(dafnyStore, 'before');
    dafnyStore = dafnyBefore.store;
    const dafnyInsertedBefore = M.InsertChildBefore(
      dafnyStore, dafnyRoot.id, none(), vxml(dafnyBefore.id)
    );
    assert.ok(dafnyInsertedBefore.is_CallStore);
    runtimeXml.insertChildBefore(null, runtimeElement(document, 'before', null));
    assert.deepStrictEqual(
      runtimeChildren(runtimeXml),
      dafnyChildren(dafnyInsertedBefore.store, dafnyRoot.id)
    );
    assert.strictEqual(runtimeXml.children().length(), 6);

    dafnyStore = Hd.EmptyStore();
    const dafnyHost = addEl(dafnyStore, 'textHost');
    dafnyStore = dafnyHost.store;
    const runtimeHost = runtimeElement(document, 'textHost', null);
    const dafnySet = M.SetChildren(dafnyStore, dafnyHost.id, vstring('t'), ds(''));
    runtimeHost.setChildren('t');
    assert.deepStrictEqual(runtimeChildren(runtimeHost), dafnyChildren(dafnySet.store, dafnyHost.id));

    const dafnyReplaced = M.ReplaceCall(dafnySet.store, dafnyHost.id, numKey(0), vstring('z'));
    runtimeHost.replace(0, 'z');
    assert.deepStrictEqual(runtimeChildren(runtimeHost), dafnyChildren(dafnyReplaced.store, dafnyHost.id));
  });

  it('Refinement: childIndex, parent, and ListParent agree with Heap.dfy', () => {
    const { XMLList } = require('../../packages/runtime/src/node');
    const nav = require('../../packages/runtime/src/navigate');
    const document = domDocument();

    let dStore = Hd.EmptyStore();
    const dRoot = addEl(dStore, 'root');
    dStore = dRoot.store;
    const dA = addEl(dStore, 'a');
    dStore = dA.store;
    const dB = addEl(dStore, 'b');
    dStore = dB.store;
    dStore = M.AppendChild(dStore, dRoot.id, vxml(dA.id)).store;
    dStore = M.AppendChild(dStore, dRoot.id, vxml(dB.id)).store;

    const rRoot = runtimeElement(document, 'root', null);
    const rA = runtimeElement(document, 'a', null);
    const rB = runtimeElement(document, 'b', null);
    rRoot.appendChild(rA);
    rRoot.appendChild(rB);
    const rChild0 = rRoot.children().item(0);
    const rChild1 = rRoot.children().item(1);

    assert.strictEqual(rChild0.childIndex(), h.dafnyNat(Hd.ChildIndex(dStore, dA.id)));
    assert.strictEqual(nav.childIndexOf(rChild1), h.dafnyNat(Hd.ChildIndex(dStore, dB.id)));
    assert.strictEqual(rRoot.childIndex(), h.dafnyNat(Hd.ChildIndex(dStore, dRoot.id)));

    const dParentA = Hd.ParentOf(dStore, dA.id);
    assert.strictEqual(dParentA.is_ParentNode, true);
    assert.strictEqual(rChild0.parent().localName(), localOf(at(dStore, dParentA.id)));
    assert.strictEqual(nav.parentOfXml(rRoot), Hd.ParentOf(dStore, dRoot.id).is_ParentIsNull ? null : 'set');

    const dListParent = Hd.ListParent(dStore, _dafny.Seq.of(dA.id, dB.id));
    const rListSame = new XMLList([rChild0, rChild1]);
    assert.strictEqual(dListParent.is_ParentNode, true);
    assert.strictEqual(rListSame.parent().localName(), localOf(at(dStore, dListParent.id)));
    assert.strictEqual(nav.parentOfList(rListSame).localName(), 'root');

    const dListMixed = Hd.ListParent(dStore, _dafny.Seq.of(dRoot.id, dA.id));
    assert.strictEqual(dListMixed.is_ParentMissing, true);
    assert.strictEqual(new XMLList([rRoot, rChild0]).parent(), undefined);
  });

  it('Refinement: ListPut, ListDelete, ListResolve, and XMLList.appendChild agree with HeapMut.dfy', () => {
    const { XMLList } = require('../../packages/runtime/src/node');
    const edit = require('../../packages/runtime/src/edit');
    const document = domDocument();

    let dStore = Hd.EmptyStore();
    const dRoot = addEl(dStore, 'root');
    dStore = dRoot.store;
    const dTargetList = hlist([], targetXml(dRoot.id), propKey(childQuery('item', null)));
    const dResolved = M.ListResolve(dStore, dTargetList, ds(''), bn(4));
    assert.strictEqual(dResolved.is_ResolvedList, true);

    const rRoot = runtimeElement(document, 'root', null);
    const rMissing = rRoot._get('item');
    assert.strictEqual(rMissing instanceof XMLList, true);
    const rResolved = edit.listResolve(rMissing, 4);
    assert.strictEqual(rResolved.items[0].localName(), localOf(at(dResolved.store, dResolved.list.items[0])));

    // ListPut on targeted empty list auto-vivifies and writes child text
    const rRoot2 = runtimeElement(document, 'root', null);
    const dPut = M.ListPut(dStore, dTargetList, numKey(0), vstring('hello'), ds(''), bn(4));
    assert.ok(dPut.is_ListPutStore);
    const dPutStore = dPut.store;
    const dPutList = dPut.list;
    const rTarget2 = rRoot2._get('item');
    edit.putList(rTarget2, '0', 'hello');
    assert.deepStrictEqual(runtimeChildren(rRoot2), dafnyChildren(dPutStore, dRoot.id));

    // ListDelete removes item from parent and list
    const [dDelStore] = M.ListDelete(dPutStore, dPutList, numKey(0));
    edit.deleteList(rTarget2, '0');
    assert.deepStrictEqual(runtimeChildren(rRoot2), dafnyChildren(dDelStore, dRoot.id));

    // XMLList.appendChild on 1-item XMLList appends to that XML node
    const dSingle = addEl(Hd.EmptyStore(), 'box');
    const dApp = M.AppendChild(dSingle.store, dSingle.id, vstring('ok'));
    const rBox = runtimeElement(document, 'box', null);
    const rSingleList = new XMLList([rBox]);
    rSingleList.appendChild('ok');
    assert.deepStrictEqual(runtimeChildren(rBox), dafnyChildren(dApp.store, dSingle.id));
  });

  it('Refinement: inserting an XMLList with an attribute converts it to text (§9.1.1.11 / §9.1.1.12 step 6)', () => {
    const { XMLList } = require('../../packages/runtime/src/node');
    const document = domDocument();

    let dStore = Hd.EmptyStore();
    const dRoot = addEl(dStore, 'root');
    dStore = dRoot.store;
    const dAttr = addAttr(dStore, 'id', '42', '');
    dStore = dAttr.store;
    const dEl = addEl(dStore, 'child');
    dStore = dEl.store;
    const dMixedList = hlist([dAttr.id, dEl.id], targetNone(), propNone());
    const dApp = M.AppendChild(dStore, dRoot.id, vlist(dMixedList));
    assert.ok(dApp.is_CallStore);
    assert.strictEqual(at(dApp.store, dRoot.id).attributeIds.length, 0);

    const rSrc = runtimeElement(document, 'src', null);
    rSrc.domNode.setAttribute('id', '42');
    const rAttr = rSrc.attributes().item(0);
    const rRoot = runtimeElement(document, 'root', null);
    const rMixedList = new XMLList([rAttr, runtimeElement(document, 'child', null)]);
    rRoot.appendChild(rMixedList);

    assert.strictEqual(rRoot.attributes().length(), 0);
    assert.deepStrictEqual(runtimeChildren(rRoot), dafnyChildren(dApp.store, dRoot.id));
    assert.strictEqual(rRoot.children().item(0).nodeKind(), 'text');
    assert.strictEqual(rRoot.children().item(0).toString(), '42');
  });

  it('Refinement: ListPut propagates ancestor cycle error (§9.2.1.2)', () => {
    const edit = require('../../packages/runtime/src/edit');
    const document = domDocument();

    let dStore = Hd.EmptyStore();
    const dParent = addEl(dStore, 'parent');
    dStore = dParent.store;
    const dChild = addEl(dStore, 'child');
    dStore = dChild.store;
    dStore = link(dStore, dParent.id, 0, dChild.id);
    const dChildList = hlist([dChild.id], targetXml(dParent.id), propKey(childQuery('child', null)));
    const dCycle = M.ListPut(dStore, dChildList, numKey(0), vxml(dParent.id), ds(''), bn(4));
    assert.ok(dCycle.is_ListPutAncestorError);

    const rParent = runtimeElement(document, 'parent', null);
    const rChild = runtimeElement(document, 'child', null);
    rParent.appendChild(rChild);
    const rChildList = rParent._get('child');
    assert.throws(
      () => edit.putList(rChildList, '0', rParent),
      (err) => err instanceof DOMException && err.name === 'HierarchyRequestError'
    );
  });

  it('Refinement: ListPut on empty targeted list resolves host regardless of host child count (§9.2.1.2 step 3.a.ii)', () => {
    const edit = require('../../packages/runtime/src/edit');
    const document = domDocument();

    let dStore = Hd.EmptyStore();
    const dRoot = addEl(dStore, 'root');
    dStore = dRoot.store;
    const dA = addEl(dStore, 'a');
    dStore = dA.store;
    const dB = addEl(dStore, 'b');
    dStore = dB.store;
    dStore = link(dStore, dRoot.id, 0, dA.id);
    dStore = link(dStore, dRoot.id, 1, dB.id);

    // Empty XMLList targeting dRoot (which has 2 children) with PropNone resolves to ResolvedXml(dRoot)
    const dAimed = hlist([], targetXml(dRoot.id), propKey(childQuery('c', null)));
    const dPut = M.ListPut(dStore, dAimed, childQuery('x', null), vstring('ok'), ds(''), bn(4));
    assert.ok(dPut.is_ListPutStore);

    const rRoot = runtimeElement(document, 'root', null);
    rRoot.appendChild(runtimeElement(document, 'a', null));
    rRoot.appendChild(runtimeElement(document, 'b', null));
    const rAimed = rRoot._get('c');
    edit.putList(rAimed, 'x', 'ok');
    assert.deepStrictEqual(runtimeChildren(rRoot), dafnyChildren(dPut.store, dRoot.id));
    assert.strictEqual(rRoot.children().length(), 3);
  });

  it('Refinement: XML.prototype.replace with plain string resolves via default namespace (§13.4.4.32 step 5)', () => {
    const document = domDocument();

    let dStore = Hd.EmptyStore();
    const dRoot = addEl(dStore, 'root', '');
    dStore = dRoot.store;
    const dItem = addEl(dStore, 'item', 'urn:ns');
    dStore = dItem.store;
    const dOther = addEl(dStore, 'other', '');
    dStore = dOther.store;
    dStore = link(dStore, dRoot.id, 0, dItem.id);
    dStore = link(dStore, dRoot.id, 1, dOther.id);

    const rRoot = runtimeElement(document, 'root', '');
    rRoot.appendChild(runtimeElement(document, 'item', 'urn:ns'));
    rRoot.appendChild(runtimeElement(document, 'other', ''));

    // With default namespace '', 'item' does not match urn:ns::item (unchanged)
    const dMiss = M.ReplaceByString(dStore, dRoot.id, ds('item'), vstring('nope'), ds(''));
    assert.ok(dMiss.is_CallStore);
    setDefaultNamespace('');
    rRoot.replace('item', 'nope');
    assert.deepStrictEqual(runtimeChildren(rRoot), dafnyChildren(dMiss.store, dRoot.id));

    // With default namespace 'urn:ns', 'item' matches urn:ns::item and replaces it
    const dHit = M.ReplaceByString(dStore, dRoot.id, ds('item'), vstring('replaced'), ds('urn:ns'));
    assert.ok(dHit.is_CallStore);
    setDefaultNamespace('urn:ns');
    try {
      rRoot.replace('item', 'replaced');
      assert.deepStrictEqual(runtimeChildren(rRoot), dafnyChildren(dHit.store, dRoot.id));
      assert.strictEqual(rRoot.children().item(0).toString(), 'replaced');
    } finally {
      setDefaultNamespace('');
    }
  });

  it('Refinement: [[Put]] of a new attribute on a namespaced element updates [[InScopeNamespaces]] (§9.1.1.2 step 7.d, #37)', () => {
    const edit = require('../../packages/runtime/src/edit');
    const document = domDocument();

    // Namespaced parent element (uri = "urn:x"): adding @id (uri = "") adds { prefix: "", uri: "" }
    const dNsRoot = addEl(Hd.EmptyStore(), 'root', 'urn:x');
    const dNsPut = M.XmlPut(dNsRoot.store, dNsRoot.id, attrQuery('id', ''), vstring('1'), ds(''));
    assert.ok(dNsPut.is_PutStore);

    const rNsRoot = runtimeElement(document, 'root', 'urn:x');
    edit.putXml(rNsRoot, '@id', '1');
    assert.deepStrictEqual(
      rNsRoot.inScopeNamespaces().map(x => ({ uri: x.uri, prefix: x.prefix })),
      Array.from(Hd.InScopeNamespacesOf(dNsPut.store, dNsRoot.id), nsOf)
    );
    assert.deepStrictEqual(
      rNsRoot.inScopeNamespaces().map(x => ({ uri: x.uri, prefix: x.prefix })),
      [{ uri: '', prefix: '' }]
    );

    // Unnamespaced parent element (uri = ""): §9.1.1.13 step 2.a keeps [[InScopeNamespaces]] empty
    const dBareRoot = addEl(Hd.EmptyStore(), 'root', '');
    const dBarePut = M.XmlPut(dBareRoot.store, dBareRoot.id, attrQuery('id', ''), vstring('1'), ds(''));
    assert.ok(dBarePut.is_PutStore);

    const rBareRoot = runtimeElement(document, 'root', '');
    edit.putXml(rBareRoot, '@id', '1');
    assert.deepStrictEqual(
      rBareRoot.inScopeNamespaces().map(x => ({ uri: x.uri, prefix: x.prefix })),
      Array.from(Hd.InScopeNamespacesOf(dBarePut.store, dBareRoot.id), nsOf)
    );
    assert.deepStrictEqual(rBareRoot.inScopeNamespaces(), []);
  });
});

