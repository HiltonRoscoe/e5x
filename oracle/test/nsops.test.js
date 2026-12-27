'use strict';

/**
 * Paired conformance tests for namespace operations, in-scope namespace
 * bindings, name URI metadata, and HeapSetName (§13.4.4.35).
 *
 * @proof dafny/Heap.dfy#Slot
 * @proof dafny/Heap.dfy#InScopeNamespacesOf
 * @proof dafny/Heap.dfy#NamespaceDeclarationsOf
 * @proof dafny/Heap.dfy#NamespaceOfOmitted
 * @proof dafny/HeapMut.dfy#HeapAddInScope
 * @proof dafny/Names.dfy#AddInScopeNamespace
 * @proof dafny/Names.dfy#RemoveNamespace
 * @proof dafny/Names.dfy#SetLocalName
 * @proof dafny/Names.dfy#SetNamespace
 * @proof dafny/Names.dfy#SetName
 * @proof dafny/HeapSetName.dfy#HeapSetName
 */

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const BigNumber = require('bignumber.js');
const oracle = require('../e4x-core.js');
const h = require('./helpers');
const {
  XML, Namespace, QName, xml, setDefaultNamespace
} = require('../../packages/runtime/src/node');
const nsbind = require('../../packages/runtime/src/nsbind');
const nsops = require('../../packages/runtime/src/nsops');
const nameuri = require('../../packages/runtime/src/nameuri');

const {
  _dafny, E4XTypes, E4XNames, E4XHeap, E4XHeapOps, E4XHeapMut, E4XHeapSetName
} = oracle;
const N = E4XNames.__default;
const Hd = E4XHeap.__default;
const Ho = E4XHeapOps.__default;
const Hm = E4XHeapMut.__default;
const Hsn = E4XHeapSetName.__default;

const ds = s => _dafny.Seq.UnicodeFromString(s);
const none = () => E4XTypes.Option.create_None();
const some = v => E4XTypes.Option.create_Some(v);
const qname = (uri, local) => E4XTypes.QName.create_QName(uri === null ? none() : some(ds(uri)), ds(local));
const dNs = (uri, prefix) => E4XTypes.Namespace.create_Namespace(ds(uri), prefix === null ? none() : some(ds(prefix)));

function nsListFromDafny(seq) {
  return Array.from(seq).map(n => ({
    uri: h.dafnyStr(n.uri),
    prefix: h.dafnyStringOption(n.prefix)
  }));
}

function nsListFromRuntime(list) {
  return list.map(n => ({ uri: n.uri, prefix: n.prefix }));
}

function makeDafnyEl(local, uri, attrs = [], nss = []) {
  return E4XTypes.XMLNode.create_XMLNode(
    E4XTypes.NodeKind.create_Element(),
    some(qname(uri, local)),
    ds(''),
    _dafny.Seq.of(),
    _dafny.Seq.of(...attrs),
    _dafny.Seq.of(...nss)
  );
}

describe('Refinement: namespace inspection & declarations against Heap.dfy', () => {
  it('Refinement: inScopeNamespaces, namespaceDeclarations, and namespace() match Heap.dfy', () => {
    let store = Hd.EmptyStore();
    const rootAlloc = Hd.AddElementSlot(store, qname('http://a', 'root'), _dafny.Seq.of());
    store = rootAlloc[0];
    const rootId = rootAlloc[1];
    store = Hm.HeapAddInScope(store, rootId, dNs('http://a', 'a'));
    store = Hm.HeapAddInScope(store, rootId, dNs('http://b', 'b'));

    const childAlloc = Hd.AddElementSlot(store, qname('http://b', 'child'), _dafny.Seq.of());
    store = childAlloc[0];
    const childId = childAlloc[1];
    store = Ho.Attach(store, rootId, new BigNumber(0), childId);
    store = Hm.HeapAddInScope(store, childId, dNs('http://c', 'c'));

    const rRoot = xml`<a:root xmlns:a="http://a" xmlns:b="http://b"><b:child xmlns:c="http://c"/></a:root>`;
    const rChild = rRoot.children().item(0);

    assert.deepStrictEqual(
      nsListFromRuntime(rChild.inScopeNamespaces()),
      nsListFromDafny(Hd.InScopeNamespacesOf(store, childId))
    );
    assert.deepStrictEqual(
      nsListFromRuntime(nsops.inScopeNamespaces(rChild.domNode)),
      nsListFromDafny(Hd.InScopeNamespacesOf(store, childId))
    );

    assert.deepStrictEqual(
      nsListFromRuntime(rChild.namespaceDeclarations()),
      nsListFromDafny(Hd.NamespaceDeclarationsOf(store, childId))
    );
    assert.deepStrictEqual(
      nsListFromRuntime(nsops.namespaceDeclarations(rChild.domNode)),
      nsListFromDafny(Hd.NamespaceDeclarationsOf(store, childId))
    );

    const dNsOf = Hd.NamespaceOfOmitted(store, childId);
    const dNsVal = dNsOf.ns;
    const rNsOf = rChild.namespace();
    assert.strictEqual(rNsOf.uri, h.dafnyStr(dNsVal.uri));
    assert.strictEqual(rNsOf.prefix, h.dafnyStringOption(dNsVal.prefix));
    assert.strictEqual(nsops.namespaceOf(rChild.domNode).uri, h.dafnyStr(dNsVal.uri));
  });
});

describe('Refinement: nsbind, addNamespace, removeNamespace, setLocalName, setNamespace, setName', () => {
  it('Refinement: addBinding/getBindings/removeBinding/dropFirstBinding match HeapAddInScope and RemoveNamespace', () => {
    let store = Hd.EmptyStore();
    const alloc = Hd.AddElementSlot(store, qname('', 'el'), _dafny.Seq.of());
    store = alloc[0];
    const id = alloc[1];
    store = Hm.HeapAddInScope(store, id, dNs('http://p', 'p'));
    store = Hm.HeapAddInScope(store, id, dNs('http://q', 'q'));

    const rEl = xml`<el/>`;
    nsbind.addBinding(rEl.domNode, 'p', 'http://p');
    nsbind.addBinding(rEl.domNode, 'q', 'http://q');
    assert.deepStrictEqual(
      nsListFromRuntime(nsbind.getBindings(rEl.domNode)),
      nsListFromDafny(store[id].inScopeNamespaces)
    );

    // Replacing a prefix removes the prior binding with that prefix
    nsbind.removeBinding(rEl.domNode, 'p');
    const afterRemove = nsbind.getBindings(rEl.domNode);
    assert.deepStrictEqual(nsListFromRuntime(afterRemove), [{ uri: 'http://q', prefix: 'q' }]);

    // dropFirstBinding drops matching uri/prefix pair
    const dNode = makeDafnyEl('el', '', [], [dNs('http://q', 'q')]);
    const dRemoved = N.RemoveNamespace(dNode, dNs('http://q', 'q'));
    nsbind.dropFirstBinding(rEl.domNode, b => b.uri === 'http://q' && b.prefix === 'q');
    assert.deepStrictEqual(
      nsListFromRuntime(nsbind.getBindings(rEl.domNode)),
      nsListFromDafny(dRemoved.inScopeNamespaces)
    );
  });

  it('Refinement: removeNamespace matches Names.dfy#RemoveNamespace', () => {
    const dNode = makeDafnyEl('el', '', [], [dNs('http://p', 'p'), dNs('http://q', 'q')]);
    const dAfter = N.RemoveNamespace(dNode, dNs('http://p', 'p'));

    const rEl = xml`<el xmlns:p="http://p" xmlns:q="http://q"/>`;
    rEl.removeNamespace(new Namespace('p', 'http://p'));
    assert.deepStrictEqual(
      nsListFromRuntime(rEl.inScopeNamespaces()),
      nsListFromDafny(dAfter.inScopeNamespaces)
    );

    const rEl2 = xml`<el xmlns:p="http://p" xmlns:q="http://q"/>`;
    nsops.removeNamespace(rEl2.domNode, new Namespace('p', 'http://p'));
    assert.deepStrictEqual(
      nsListFromRuntime(rEl2.inScopeNamespaces()),
      nsListFromDafny(dAfter.inScopeNamespaces)
    );
  });

  it('Refinement: setLocalName and setNamespace match Names.dfy', () => {
    const dEl = makeDafnyEl('old', 'http://a', [], [dNs('http://a', 'a')]);
    const dRenamed = N.SetLocalName(dEl, E4XNames.LocalNameSource.create_LocalNameString(ds('renamed')));
    const rEl = xml`<a:old xmlns:a="http://a"/>`;
    rEl.setLocalName('renamed');
    assert.strictEqual(rEl.localName(), h.dafnyStr(dRenamed.name.value.localName));
    assert.strictEqual(rEl.name().uri, h.dafnyStringOption(dRenamed.name.value.uri));

    const rEl2 = xml`<a:old xmlns:a="http://a"/>`;
    const renamedDom = nsops.setLocalName(rEl2.domNode, 'renamed');
    assert.strictEqual(new XML(renamedDom).localName(), h.dafnyStr(dRenamed.name.value.localName));

    const dSetNs = N.SetNamespace(dRenamed, dNs('http://b', 'b'));
    rEl.setNamespace(new Namespace('b', 'http://b'));
    assert.strictEqual(rEl.name().uri, h.dafnyStringOption(dSetNs.name.value.uri));
    assert.deepStrictEqual(
      nsListFromRuntime(rEl.inScopeNamespaces()),
      nsListFromDafny(dSetNs.inScopeNamespaces)
    );

    const nsDom = nsops.setNamespace(renamedDom, new Namespace('b', 'http://b'));
    assert.strictEqual(new XML(nsDom).name().uri, h.dafnyStringOption(dSetNs.name.value.uri));

    // §13.4.4.36 step 4.b: setNamespace on an attribute with a parent adds
    // a prefixed namespace to the parent element's in-scope namespaces.
    let store = Hd.EmptyStore();
    const pAlloc = Hd.AddElementSlot(store, qname('http://p', 'box'), _dafny.Seq.of());
    store = pAlloc[0];
    const pId = pAlloc[1];
    const putAttr = Hm.XmlPut(
      store,
      pId,
      E4XTypes.XMLPropertyKey.create_AttrQuery(ds('k'), some(ds(''))),
      E4XHeap.HValue.create_VString(ds('1')),
      ds('')
    );
    assert.strictEqual(putAttr.is_PutStore, true);
    store = putAttr.store;
    const aId = store[pId].attributeIds[0];
    const prefNs = dNs('http://attr', 'a');
    const storePref = Hsn.HeapSetNamespace(store, aId, prefNs);

    const rBox = xml`<box xmlns="http://p" k="1"/>`;
    const rAttr = rBox.attribute('k').item(0);
    rAttr.setNamespace(new Namespace('a', 'http://attr'));
    assert.strictEqual(rAttr.name().uri, h.dafnyStringOption(storePref[aId].name.value.uri));
    assert.ok(
      rBox.inScopeNamespaces().some(n => n.prefix === 'a' && n.uri === 'http://attr'),
      'parent should gain prefixed namespace from attribute setNamespace'
    );
    assert.ok(
      Array.from(storePref[pId].inScopeNamespaces).some(
        n => h.dafnyStringOption(n.prefix) === 'a' && h.dafnyStr(n.uri) === 'http://attr'
      )
    );
  });

  it('Refinement: setName matches Names.dfy#SetName and HeapSetName.dfy#HeapSetName', () => {
    setDefaultNamespace('');
    const dEl = makeDafnyEl('old', '', [], []);
    const src = E4XNames.SetNameSource.create_SetNameOfQName(qname('http://x', 'fresh'));
    const dAfter = N.SetName(dEl, src, _dafny.Seq.of());
    const rEl = xml`<old/>`;
    rEl.setName(new QName('http://x', 'fresh'));
    assert.strictEqual(rEl.localName(), h.dafnyStr(dAfter.name.value.localName));
    assert.strictEqual(rEl.name().uri, h.dafnyStringOption(dAfter.name.value.uri));

    // Attribute with parent updates parent in-scope namespaces via HeapSetName step 7.b
    let store = Hd.EmptyStore();
    const pAlloc = Hd.AddElementSlot(store, qname('http://p', 'box'), _dafny.Seq.of());
    store = pAlloc[0];
    const pId = pAlloc[1];
    const putAttr = Hm.XmlPut(
      store,
      pId,
      E4XTypes.XMLPropertyKey.create_AttrQuery(ds('k'), some(ds(''))),
      E4XHeap.HValue.create_VString(ds('1')),
      ds('')
    );
    assert.strictEqual(putAttr.is_PutStore, true);
    store = putAttr.store;
    const aId = store[pId].attributeIds[0];
    const attrSrc = E4XNames.SetNameSource.create_SetNameOfQName(qname('http://attr', 'id'));
    const storeAfter = Hsn.HeapSetName(store, aId, attrSrc, _dafny.Seq.of());

    const rBox = xml`<box xmlns="http://p" k="1"/>`;
    const rAttr = rBox.attribute('k').item(0);
    const updatedAttr = nsops.setName(rAttr.domNode, new QName('http://attr', 'id'));
    const rUpdated = new XML(updatedAttr);
    assert.strictEqual(rUpdated.localName(), h.dafnyStr(storeAfter[aId].name.value.localName));
    assert.strictEqual(rUpdated.name().uri, h.dafnyStringOption(storeAfter[aId].name.value.uri));
  });

  it('Refinement: nameuri metadata helpers preserve Option<string> QName URI semantics', () => {
    const rEl = xml`<item a="1"/>`;
    const dom = rEl.domNode;
    assert.strictEqual(nameuri.hasNameUri(dom), true);
    assert.strictEqual(nameuri.getNameUri(dom), '');
    assert.strictEqual(nameuri.elementUri(dom), '');

    const dQ = qname('http://u', 'item');
    nameuri.setNameUri(dom, 'http://u');
    assert.strictEqual(nameuri.elementUri(dom), h.dafnyStringOption(dQ.uri));

    const attrDom = rEl.attribute('a').item(0).domNode;
    assert.strictEqual(nameuri.attributeUri(attrDom), '');

    const cloned = dom.cloneNode(false);
    nameuri.copyNameUri(dom, cloned);
    assert.strictEqual(nameuri.getNameUri(cloned), 'http://u');
    assert.strictEqual(new XML(cloned).name().uri, h.dafnyStringOption(dQ.uri));
  });

  it('Refinement: addNamespace skips default-namespace binding on unnamespaced element (§9.1.1.13 step 2.a)', () => {
    const { makeNamespace } = require('../../packages/runtime/src/Namespace');
    let store = Hd.EmptyStore();
    const alloc = Hd.AddElementSlot(store, qname('', 'bare'), _dafny.Seq.of());
    store = alloc[0];
    const id = alloc[1];
    const dDefault = dNs('urn:ignored', '');
    const dAfter = Hm.HeapAddInScope(store, id, dDefault);
    assert.strictEqual(dAfter[id].inScopeNamespaces.length, 0);

    const rBare = xml`<bare/>`;
    rBare.addNamespace(makeNamespace('urn:ignored', ''));
    assert.deepStrictEqual(rBare.inScopeNamespaces(), []);

    // On a namespaced element, adding prefix "" is allowed
    const allocNs = Hd.AddElementSlot(store, qname('urn:ok', 'named'), _dafny.Seq.of());
    const dNamedAfter = Hm.HeapAddInScope(allocNs[0], allocNs[1], dNs('urn:ok', ''));
    assert.strictEqual(dNamedAfter[allocNs[1]].inScopeNamespaces.length, 1);

    const rNamed = xml`<p:named xmlns:p="urn:ok"/>`;
    rNamed.addNamespace(makeNamespace('urn:ok', ''));
    assert.ok(rNamed.inScopeNamespaces().some(n => n.prefix === '' && n.uri === 'urn:ok'));
  });
});
