// HeapSetName.dfy — ECMA-357 2nd Edition (December 2005), §13.4.4.35 setName on the Phase 3 store
//
// Specification: references/ECMA-357_2nd_edition_december_2005.pdf
//
// §13.4.4.35 step 7.b lives beside the other heap updates in its own module
// and file so HeapMut.dfy stays focused and solver budgets stay isolated.

module E4XHeapSetName {
  import opened E4XTypes
  import opened E4XNames
  import opened E4XScope
  import opened E4XHeap
  import opened E4XHeapOps
  import opened E4XHeapMut

  // Other slots stay put. Kept as a lemma so the fact is not an axiom on
  // every call of HeapAddInScope.
  lemma HeapAddInScopeOthers(store: seq<Slot>, id: Id, n: Namespace, j: nat)
    requires WellFormedStore(store) && id < |store|
    requires j < |store| && j != id
    ensures HeapAddInScope(store, id, n)[j] == store[j]
  {
    if (store[id].kind != Element) || n.prefix.None? {
      assert HeapAddInScope(store, id, n) == store;
    } else {
      var node := ShallowNode(store[id]);
      var updated := AddInScopeNamespace(node, n);
      var store' := SetNamespaces(store, id, updated.inScopeNamespaces);
      assert HeapAddInScope(store, id, n) == store';
      assert store'[j] == store[j];
    }
  }

  lemma ShapeName(s: Slot, q: QName)
    requires ShapeOk(s)
    requires s.kind == Element || s.kind == Attribute || s.kind == ProcessingInstruction
    ensures ShapeOk(s.(name := Some(q)))
  {
    var t := s.(name := Some(q));
    match s.kind
    case Element =>
      assert s.name.Some? && s.value == "";
      assert t.name.Some? && t.value == "";
    case Attribute =>
      assert s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.name.Some? && t.childIds == [] && t.attributeIds == [] &&
        t.inScopeNamespaces == [];
    case Text =>
    case Comment =>
    case ProcessingInstruction =>
      assert s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.childIds == [] && t.attributeIds == [] && t.inScopeNamespaces == [];
  }

  function {:opaque} SetSlotName(store: seq<Slot>, id: Id, q: QName): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    requires store[id].kind == Element || store[id].kind == Attribute ||
      store[id].kind == ProcessingInstruction
    ensures WellFormedStore(SetSlotName(store, id, q))
    ensures |SetSlotName(store, id, q)| == |store|
    ensures SetSlotName(store, id, q)[id].name == Some(q)
    ensures SetSlotName(store, id, q)[id].kind == store[id].kind
    ensures SetSlotName(store, id, q)[id].value == store[id].value
    ensures SetSlotName(store, id, q)[id].parent == store[id].parent
    ensures SetSlotName(store, id, q)[id].childIds == store[id].childIds
    ensures SetSlotName(store, id, q)[id].attributeIds == store[id].attributeIds
    ensures SetSlotName(store, id, q)[id].inScopeNamespaces == store[id].inScopeNamespaces
    ensures SetSlotName(store, id, q)[id].depth == store[id].depth
    ensures forall j: nat {:trigger SetSlotName(store, id, q)[j]} | j < |store| && j != id ::
      SetSlotName(store, id, q)[j] == store[j]
  {
    var s := store[id];
    var slot := s.(name := Some(q));
    ShapeName(s, q);
    FrameLocal(store, id, slot);
    var store' := store[id := slot];
    assert store'[id] == slot;
    forall j: nat | j < |store| && j != id
      ensures store'[j] == store[j]
    {
    }
    store'
  }

  // §13.4.4.35 steps 1–6 and 8 on one slot. [[Parent]] is not read.
  // An attribute stops after the name update, which is step 7.a when the
  // parent is absent. An element runs step 8 through SetName. Text and
  // comment return at step 1. The list SetName returns is written back.
  // Steps 2.f and 2.g still do not rewrite names.
  function {:opaque} HeapSetNameLocal(
    store: seq<Slot>, id: Id, src: SetNameSource, chain: ScopeChain := []
  ): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    requires store[id].kind != Text && store[id].kind != Comment && SetNameNeedsDefault(src) ==>
      HasDefault(chain)
    ensures WellFormedStore(HeapSetNameLocal(store, id, src, chain))
    ensures |HeapSetNameLocal(store, id, src, chain)| == |store|
    ensures HeapSetNameLocal(store, id, src, chain)[id].kind == store[id].kind
    ensures HeapSetNameLocal(store, id, src, chain)[id].value == store[id].value
    ensures HeapSetNameLocal(store, id, src, chain)[id].parent == store[id].parent
    ensures HeapSetNameLocal(store, id, src, chain)[id].childIds == store[id].childIds
    ensures HeapSetNameLocal(store, id, src, chain)[id].attributeIds ==
      store[id].attributeIds
    ensures HeapSetNameLocal(store, id, src, chain)[id].depth == store[id].depth
    ensures store[id].kind == Text || store[id].kind == Comment ==>
      HeapSetNameLocal(store, id, src, chain) == store
    ensures {:trigger HeapSetNameLocal(store, id, src, chain)}
      store[id].kind != Text && store[id].kind != Comment ==>
        HeapSetNameLocal(store, id, src, chain)[id].name ==
          Some(SetNameAdjusted(store[id].kind, src, chain))
    ensures store[id].kind != Element ==>
      HeapSetNameLocal(store, id, src, chain)[id].inScopeNamespaces ==
        store[id].inScopeNamespaces
    ensures {:trigger HeapSetNameLocal(store, id, src, chain)}
      store[id].kind == Element ==>
        HeapSetNameLocal(store, id, src, chain)[id].inScopeNamespaces ==
          SetName(ShallowNode(store[id]), src, chain).inScopeNamespaces
    ensures forall j: nat {:trigger HeapSetNameLocal(store, id, src, chain)[j]} |
        j < |store| && j != id ::
      HeapSetNameLocal(store, id, src, chain)[j] == store[j]
  {
    if store[id].kind == Text || store[id].kind == Comment then store
    else
      assert ShapeOk(store[id]);
      assert SetNameNeedsDefault(src) ==> HasDefault(chain);
      var node := ShallowNode(store[id]);
      var updated := SetName(node, src, chain);
      assert updated.name.Some?;
      assert updated.name.value == SetNameAdjusted(store[id].kind, src, chain);
      var store1 := SetSlotName(store, id, updated.name.value);
      if store[id].kind == Element then
        assert store1[id].kind == Element;
        SetNamespaces(store1, id, updated.inScopeNamespaces)
      else
        assert updated.inScopeNamespaces == store[id].inScopeNamespaces;
        store1
  }

  // §13.4.4.35 step 7.b. When the attribute's [[Parent]] is present, call
  // [[AddInScopeNamespace]](ns) on that parent. ns is step 6. The name
  // update is HeapSetNameLocal, which is steps 1–6 and, for an element,
  // step 8. A missing parent returns after the name update. Steps 2.f and
  // 2.g still do not rewrite names. QNamePrefix is None.
  function {:opaque} HeapSetName(
    store: seq<Slot>, id: Id, src: SetNameSource, chain: ScopeChain := []
  ): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    requires store[id].kind != Text && store[id].kind != Comment && SetNameNeedsDefault(src) ==>
      HasDefault(chain)
    ensures WellFormedStore(HeapSetName(store, id, src, chain))
    ensures |HeapSetName(store, id, src, chain)| == |store|
    ensures HeapSetName(store, id, src, chain)[id].kind == store[id].kind
    ensures HeapSetName(store, id, src, chain)[id].value == store[id].value
    ensures HeapSetName(store, id, src, chain)[id].parent == store[id].parent
    ensures HeapSetName(store, id, src, chain)[id].childIds == store[id].childIds
    ensures HeapSetName(store, id, src, chain)[id].attributeIds == store[id].attributeIds
    ensures HeapSetName(store, id, src, chain)[id].depth == store[id].depth
    ensures store[id].kind == Text || store[id].kind == Comment ==>
      HeapSetName(store, id, src, chain) == store
    ensures {:trigger HeapSetName(store, id, src, chain)}
      store[id].kind != Text && store[id].kind != Comment ==>
        HeapSetName(store, id, src, chain)[id].name ==
          Some(SetNameAdjusted(store[id].kind, src, chain))
    ensures store[id].kind != Element ==>
      HeapSetName(store, id, src, chain)[id].inScopeNamespaces ==
        store[id].inScopeNamespaces
    ensures {:trigger HeapSetName(store, id, src, chain)}
      !(store[id].kind == Attribute && store[id].parent.Some?) ==>
        HeapSetName(store, id, src, chain) == HeapSetNameLocal(store, id, src, chain)
    ensures {:trigger HeapSetName(store, id, src, chain)}
      store[id].kind == Attribute && store[id].parent.Some? ==>
        HeapSetName(store, id, src, chain) ==
          HeapAddInScope(
            HeapSetNameLocal(store, id, src, chain),
            store[id].parent.value,
            SetNameNamespace(SetNameAdjusted(Attribute, src, chain)))
    ensures forall j: nat {:trigger HeapSetName(store, id, src, chain)[j]} |
        j < |store| && j != id &&
        !(store[id].kind == Attribute && store[id].parent == Some(j)) ::
      HeapSetName(store, id, src, chain)[j] == store[j]
  {
    var store1 := HeapSetNameLocal(store, id, src, chain);
    if store[id].kind == Attribute && store[id].parent.Some? then
      var ns := SetNameNamespace(SetNameAdjusted(Attribute, src, chain));
      var p := store1[id].parent.value;
      assert store1[id].parent == store[id].parent;
      assert p != id;
      ParentSlotIndex(store1, id);
      var store2 := HeapAddInScope(store1, p, ns);
      HeapAddInScopeOthers(store1, p, ns, id);
      assert store2[id] == store1[id];
      forall j: nat | j < |store| && j != id && j != p
        ensures store2[j] == store[j]
      {
        HeapAddInScopeOthers(store1, p, ns, j);
        assert store2[j] == store1[j];
        assert store1[j] == store[j];
      }
      store2
    else
      store1
  }

  // Step 2.a does not return when the parent's uri is not empty and the
  // new namespace has prefix "". The parent list gains that namespace.
  lemma EmptyPrefixReachesParent(store: seq<Slot>, id: Id)
    requires WellFormedStore(store) && id < |store|
    requires store[id].kind == Element
    requires store[id].name.Some? && store[id].name.value.uri != Some("")
    requires store[id].inScopeNamespaces == []
    ensures HeapAddInScope(store, id, Namespace("", Some("")))[id].inScopeNamespaces ==
      [Namespace("", Some(""))]
    ensures HeapAddInScope(store, id, Namespace("", Some("")))[id].name ==
      store[id].name
  {
    var ns := Namespace("", Some(""));
    assert ns.prefix == Some("");
    var node := ShallowNode(store[id]);
    assert node.kind == Element && node.name == store[id].name;
    assert node.inScopeNamespaces == [];
    assert node.name.value.uri != Some("");
    var updated := AddInScopeNamespace(node, ns);
    assert updated.inScopeNamespaces == [ns];
    assert HeapAddInScope(store, id, ns)[id].inScopeNamespaces ==
      updated.inScopeNamespaces;
  }

  // -------------------------------------------------------------------------
  // §13.4.4.36 XML.prototype.setNamespace(ns) on the Phase 3 store.
  //
  // Spec: ECMA-357 2nd Edition §13.4.4.36 steps 1–5.
  // Step 1: Text, comment, and processing-instruction return unchanged.
  // Steps 2–3: Replace [[Name]] with QName(Some(ns2.uri), localName).
  // Step 4: For an attribute, if [[Parent]] != null, call
  //   [[Parent]].[[AddInScopeNamespace]](ns2).
  // Step 5: For an element, call x.[[AddInScopeNamespace]](ns2).
  // Rationale: Names.dfy#SetNamespace operates on parentless XMLNode and cannot
  // execute step 4.b. HeapSetNamespace closes step 4.b on the Phase 3 store.
  // Deviation: None.
  // -------------------------------------------------------------------------
  function {:opaque} HeapSetNamespaceLocal(
    store: seq<Slot>, id: Id, ns: Namespace
  ): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    ensures WellFormedStore(HeapSetNamespaceLocal(store, id, ns))
    ensures |HeapSetNamespaceLocal(store, id, ns)| == |store|
    ensures HeapSetNamespaceLocal(store, id, ns)[id].kind == store[id].kind
    ensures HeapSetNamespaceLocal(store, id, ns)[id].value == store[id].value
    ensures HeapSetNamespaceLocal(store, id, ns)[id].parent == store[id].parent
    ensures HeapSetNamespaceLocal(store, id, ns)[id].childIds == store[id].childIds
    ensures HeapSetNamespaceLocal(store, id, ns)[id].attributeIds == store[id].attributeIds
    ensures HeapSetNamespaceLocal(store, id, ns)[id].depth == store[id].depth
    ensures (store[id].kind != Element && store[id].kind != Attribute) || store[id].name.None? ==>
      HeapSetNamespaceLocal(store, id, ns) == store
    ensures (store[id].kind == Element || store[id].kind == Attribute) && store[id].name.Some? ==>
      HeapSetNamespaceLocal(store, id, ns)[id].name ==
        Some(QName(Some(ns.uri), store[id].name.value.localName))
    ensures store[id].kind != Element ==>
      HeapSetNamespaceLocal(store, id, ns)[id].inScopeNamespaces ==
        store[id].inScopeNamespaces
    ensures {:trigger HeapSetNamespaceLocal(store, id, ns)}
      store[id].kind == Element ==>
        HeapSetNamespaceLocal(store, id, ns)[id].inScopeNamespaces ==
          SetNamespace(ShallowNode(store[id]), ns).inScopeNamespaces
    ensures forall j: nat {:trigger HeapSetNamespaceLocal(store, id, ns)[j]} |
        j < |store| && j != id ::
      HeapSetNamespaceLocal(store, id, ns)[j] == store[j]
  {
    if (store[id].kind != Element && store[id].kind != Attribute) || store[id].name.None? then store
    else
      assert ShapeOk(store[id]);
      var node := ShallowNode(store[id]);
      var updated := SetNamespace(node, ns);
      assert updated.name == Some(QName(Some(ns.uri), store[id].name.value.localName));
      var store1 := SetSlotName(store, id, updated.name.value);
      if store[id].kind == Element then
        assert store1[id].kind == Element;
        SetNamespaces(store1, id, updated.inScopeNamespaces)
      else
        assert updated.inScopeNamespaces == store[id].inScopeNamespaces;
        store1
  }

  function {:opaque} HeapSetNamespace(
    store: seq<Slot>, id: Id, ns: Namespace
  ): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    ensures WellFormedStore(HeapSetNamespace(store, id, ns))
    ensures |HeapSetNamespace(store, id, ns)| == |store|
    ensures HeapSetNamespace(store, id, ns)[id].kind == store[id].kind
    ensures HeapSetNamespace(store, id, ns)[id].value == store[id].value
    ensures HeapSetNamespace(store, id, ns)[id].parent == store[id].parent
    ensures HeapSetNamespace(store, id, ns)[id].childIds == store[id].childIds
    ensures HeapSetNamespace(store, id, ns)[id].attributeIds == store[id].attributeIds
    ensures HeapSetNamespace(store, id, ns)[id].depth == store[id].depth
    ensures (store[id].kind != Element && store[id].kind != Attribute) || store[id].name.None? ==>
      HeapSetNamespace(store, id, ns) == store
    ensures (store[id].kind == Element || store[id].kind == Attribute) && store[id].name.Some? ==>
      HeapSetNamespace(store, id, ns)[id].name ==
        Some(QName(Some(ns.uri), store[id].name.value.localName))
    ensures !(store[id].kind == Attribute && store[id].parent.Some?) ==>
      HeapSetNamespace(store, id, ns) == HeapSetNamespaceLocal(store, id, ns)
    ensures store[id].kind == Attribute && store[id].parent.Some? ==>
      HeapSetNamespace(store, id, ns) ==
        HeapAddInScope(
          HeapSetNamespaceLocal(store, id, ns),
          store[id].parent.value,
          NamespaceCopy(ns))
    ensures forall j: nat {:trigger HeapSetNamespace(store, id, ns)[j]} |
        j < |store| && j != id &&
        !(store[id].kind == Attribute && store[id].parent == Some(j)) ::
      HeapSetNamespace(store, id, ns)[j] == store[j]
  {
    var store1 := HeapSetNamespaceLocal(store, id, ns);
    if store[id].kind == Attribute && store[id].parent.Some? then
      var ns2 := NamespaceCopy(ns);
      var p := store1[id].parent.value;
      assert store1[id].parent == store[id].parent;
      assert p != id;
      ParentSlotIndex(store1, id);
      var store2 := HeapAddInScope(store1, p, ns2);
      HeapAddInScopeOthers(store1, p, ns2, id);
      assert store2[id] == store1[id];
      forall j: nat | j < |store| && j != id && j != p
        ensures store2[j] == store[j]
      {
        HeapAddInScopeOthers(store1, p, ns2, j);
        assert store2[j] == store1[j];
        assert store1[j] == store[j];
      }
      store2
    else
      store1
  }

  // §13.4.4.36 step 4.b: setting a prefixed namespace on an attribute with a
  // parent records that namespace on the parent element; an undefined prefix
  // leaves the parent's inScopeNamespaces unchanged.
  lemma AttrSetNamespaceReachesParent(store: seq<Slot>, aId: Id, pId: Id)
    requires WellFormedStore(store) && aId < |store| && pId < |store|
    requires store[aId].kind == Attribute && store[aId].parent == Some(pId)
    requires store[pId].kind == Element && store[pId].inScopeNamespaces == []
    ensures var pref := Namespace("urn:attr", Some("p"));
      HeapSetNamespace(store, aId, pref)[pId].inScopeNamespaces == [pref] &&
      HeapSetNamespace(store, aId, pref)[aId].name ==
        Some(QName(Some("urn:attr"), store[aId].name.value.localName))
    ensures var unpref := Namespace("urn:attr", None);
      HeapSetNamespace(store, aId, unpref)[pId].inScopeNamespaces == []
  {
    var pref := Namespace("urn:attr", Some("p"));
    var s1 := HeapSetNamespaceLocal(store, aId, pref);
    assert s1[pId] == store[pId];
    var pNode := ShallowNode(s1[pId]);
    assert AddInScopeNamespace(pNode, pref).inScopeNamespaces == [pref];
    assert HeapAddInScope(s1, pId, pref)[pId].inScopeNamespaces == [pref];

    var unpref := Namespace("urn:attr", None);
    var s2 := HeapSetNamespaceLocal(store, aId, unpref);
    assert s2[pId] == store[pId];
    assert HeapAddInScope(s2, pId, unpref) == s2;
  }

  // §9.1.1.13 step 2.a: adding any default namespace (prefix == "") onto an
  // element whose own name has the empty URI ("") leaves inScopeNamespaces
  // unchanged.
  lemma HeapAddInScopeSkipsDefaultOnEmptyUri(store: seq<Slot>, id: Id, uri: string)
    requires WellFormedStore(store) && id < |store|
    requires store[id].kind == Element
    requires store[id].name.Some? && store[id].name.value.uri == Some("")
    ensures var ns := Namespace(uri, Some(""));
      HeapAddInScope(store, id, ns)[id].inScopeNamespaces == store[id].inScopeNamespaces
  {
    var ns := Namespace(uri, Some(""));
    var node := ShallowNode(store[id]);
    assert AddInScopeNamespace(node, ns) == node;
  }

}
