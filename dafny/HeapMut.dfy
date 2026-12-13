// HeapMut.dfy — ECMA-357 2nd Edition (December 2005), Phase 3 mutations
//
// Specification: references/ECMA-357_2nd_edition_december_2005.pdf
//
// Parent links change only through Attach and DetachAt. Local fields
// change only through FrameLocal. This module does not assume Acyclic.
//
// Readings that differ from a literal step are marked "Reading:".
// - §9.1.1.2 step 6.e.ii removes attribute j. The printed call is
//   [[Delete]](j.[[Name]]), which would take the element path.
// - §9.1.1.11 with i greater than [[Length]] leaves the store unchanged.
// - §9.1.1.11 step 10 checks each item the way step 4 checks one XML
//   value, and detaches an item from its old parent before linking it.
//   §9.1 gives a node one parent. An attribute item stays an attribute.
// - §9.1.1.12 step 4, when i is past [[Length]], appends. It does not
//   keep a gap.
// - List [[Put]] step 2.c.viii.2 does not copy a name onto a text node.
// - A text node created where the list is not an XML parent has parent null.
// - [[ResolveValue]] with fuel 0 returns null.

module E4XHeapMut {

  import opened E4XTypes
  import opened E4XNames
  import opened E4XHeap
  import opened E4XHeapOps

  // -------------------------------------------------------------------------
  // Local fields. Children and the parent chain stay put.
  // -------------------------------------------------------------------------

  lemma ShapeValue(s: Slot, text: string)
    requires ShapeOk(s) && s.kind != Element
    ensures ShapeOk(s.(value := text))
  {
    var t := s.(value := text);
    match s.kind
    case Element =>
    case Attribute =>
      assert s.name.Some? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.name.Some? && t.childIds == [] && t.attributeIds == [] && t.inScopeNamespaces == [];
    case Text =>
      assert s.name.None? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.name.None? && t.childIds == [] && t.attributeIds == [] && t.inScopeNamespaces == [];
    case Comment =>
      assert s.name.None? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.name.None? && t.childIds == [] && t.attributeIds == [] && t.inScopeNamespaces == [];
    case ProcessingInstruction =>
      assert s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.childIds == [] && t.attributeIds == [] && t.inScopeNamespaces == [];
  }

  lemma ShapeNamespaces(s: Slot, nss: seq<Namespace>)
    requires ShapeOk(s)
    requires s.kind == Element || nss == []
    ensures ShapeOk(s.(inScopeNamespaces := nss))
  {
    var t := s.(inScopeNamespaces := nss);
    match s.kind
    case Element =>
      assert s.name.Some? && s.value == "";
      assert t.kind == Element && t.name.Some? && t.value == "";
    case Attribute =>
      assert nss == [];
      assert s.name.Some? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.inScopeNamespaces == [];
    case Text =>
      assert nss == [];
      assert s.name.None? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.inScopeNamespaces == [];
    case Comment =>
      assert nss == [];
      assert s.name.None? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.inScopeNamespaces == [];
    case ProcessingInstruction =>
      assert nss == [];
      assert s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert t.childIds == [] && t.attributeIds == [] && t.inScopeNamespaces == [];
  }

  // §9.1.1.2 step 6.g and §9.1.1.12 step 7.b store a string into [[Value]].
  function SetValue(store: seq<Slot>, id: Id, text: string): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    requires store[id].kind != Element
    ensures WellFormedStore(SetValue(store, id, text))
    ensures |SetValue(store, id, text)| == |store|
    ensures SetValue(store, id, text)[id].value == text
    ensures SetValue(store, id, text)[id].kind == store[id].kind
    ensures SetValue(store, id, text)[id].name == store[id].name
    ensures SetValue(store, id, text)[id].parent == store[id].parent
    ensures SetValue(store, id, text)[id].childIds == store[id].childIds
    ensures SetValue(store, id, text)[id].attributeIds == store[id].attributeIds
    ensures SetValue(store, id, text)[id].inScopeNamespaces == store[id].inScopeNamespaces
    ensures SetValue(store, id, text)[id].depth == store[id].depth
    ensures forall j: nat {:trigger SetValue(store, id, text)[j]} | j < |store| && j != id ::
      SetValue(store, id, text)[j] == store[j]
  {
    var s := store[id];
    var slot := s.(value := text);
    ShapeValue(s, text);
    FrameLocal(store, id, slot);
    var store' := store[id := slot];
    assert store'[id] == slot;
    forall j: nat | j < |store| && j != id
      ensures store'[j] == store[j]
    {
    }
    store'
  }

  function SetNamespaces(store: seq<Slot>, id: Id, nss: seq<Namespace>): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    requires store[id].kind == Element || nss == []
    ensures WellFormedStore(SetNamespaces(store, id, nss))
    ensures |SetNamespaces(store, id, nss)| == |store|
    ensures SetNamespaces(store, id, nss)[id].inScopeNamespaces == nss
    ensures SetNamespaces(store, id, nss)[id].kind == store[id].kind
    ensures SetNamespaces(store, id, nss)[id].name == store[id].name
    ensures SetNamespaces(store, id, nss)[id].value == store[id].value
    ensures SetNamespaces(store, id, nss)[id].parent == store[id].parent
    ensures SetNamespaces(store, id, nss)[id].childIds == store[id].childIds
    ensures SetNamespaces(store, id, nss)[id].attributeIds == store[id].attributeIds
    ensures SetNamespaces(store, id, nss)[id].depth == store[id].depth
    ensures forall j: nat {:trigger SetNamespaces(store, id, nss)[j]} | j < |store| && j != id ::
      SetNamespaces(store, id, nss)[j] == store[j]
  {
    var s := store[id];
    var slot := s.(inScopeNamespaces := nss);
    ShapeNamespaces(s, nss);
    FrameLocal(store, id, slot);
    var store' := store[id := slot];
    assert store'[id] == slot;
    forall j: nat | j < |store| && j != id
      ensures store'[j] == store[j]
    {
    }
    store'
  }

  lemma ShallowWellFormed(s: Slot)
    requires ShapeOk(s)
    ensures WellFormed(XMLNode(s.kind, s.name, s.value, [], [], s.inScopeNamespaces))
  {
    var n := XMLNode(s.kind, s.name, s.value, [], [], s.inScopeNamespaces);
    match s.kind
    case Element =>
      assert s.name.Some? && s.value == "";
      assert n.name.Some? && n.value == "";
      assert n.children == [] && n.attributes == [];
    case Attribute =>
      assert s.name.Some? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert n.name.Some? && n.children == [] && n.attributes == [] && n.inScopeNamespaces == [];
    case Text =>
      assert s.name.None? && s.inScopeNamespaces == [];
      assert n.name.None? && n.children == [] && n.attributes == [] && n.inScopeNamespaces == [];
    case Comment =>
      assert s.name.None? && s.inScopeNamespaces == [];
      assert n.name.None? && n.children == [] && n.attributes == [] && n.inScopeNamespaces == [];
    case ProcessingInstruction =>
      assert s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
      assert n.children == [] && n.attributes == [];
  }

  function ShallowNode(s: Slot): XMLNode
    requires ShapeOk(s)
    ensures WellFormed(ShallowNode(s))
    ensures ShallowNode(s).kind == s.kind
    ensures ShallowNode(s).name == s.name
    ensures ShallowNode(s).value == s.value
    ensures ShallowNode(s).children == []
    ensures ShallowNode(s).attributes == []
    ensures ShallowNode(s).inScopeNamespaces == s.inScopeNamespaces
  {
    var n := XMLNode(s.kind, s.name, s.value, [], [], s.inScopeNamespaces);
    ShallowWellFormed(s);
    n
  }

  // §9.1.1.13 [[AddInScopeNamespace]]. The namespace list is the per-node
  // sequence. Children and attributes are not visited. Steps 2.f and 2.g
  // do not rewrite QName prefixes. The shallow node is only the argument
  // of the parentless function in Names.dfy.
  function HeapAddInScope(store: seq<Slot>, id: Id, n: Namespace): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    ensures WellFormedStore(HeapAddInScope(store, id, n))
    ensures |HeapAddInScope(store, id, n)| == |store|
    ensures HeapAddInScope(store, id, n)[id].kind == store[id].kind
    ensures HeapAddInScope(store, id, n)[id].name == store[id].name
    ensures HeapAddInScope(store, id, n)[id].value == store[id].value
    ensures HeapAddInScope(store, id, n)[id].parent == store[id].parent
    ensures HeapAddInScope(store, id, n)[id].childIds == store[id].childIds
    ensures HeapAddInScope(store, id, n)[id].attributeIds == store[id].attributeIds
    ensures HeapAddInScope(store, id, n)[id].depth == store[id].depth
    ensures store[id].kind != Element || n.prefix.None? ==>
      HeapAddInScope(store, id, n) == store
  {
    if (store[id].kind != Element) || n.prefix.None? then store
    else
      assert ShapeOk(store[id]);
      var node := ShallowNode(store[id]);
      var updated := AddInScopeNamespace(node, n);
      assert updated.kind == Element;
      SetNamespaces(store, id, updated.inScopeNamespaces)
  }

  // -------------------------------------------------------------------------
  // Unlink by identity. §9.1 gives a node one parent.
  // -------------------------------------------------------------------------

  lemma ListedSome(ids: seq<Id>, id: Id)
    requires Listed(ids, id)
    ensures IndexOf(ids, id).Some?
  {
    var i :| 0 <= i < |ids| && ids[i] == id;
    IndexFound(ids, id, i);
  }

  lemma ParentSlotIndex(store: seq<Slot>, id: Id)
    requires WellFormedStore(store) && id < |store|
    requires store[id].parent.Some?
    ensures store[id].parent.value < |store|
    ensures store[store[id].parent.value].kind == Element
    ensures store[id].kind == Attribute ==>
      IndexOf(store[store[id].parent.value].attributeIds, id).Some?
    ensures store[id].kind != Attribute ==>
      IndexOf(store[store[id].parent.value].childIds, id).Some?
  {
    assert ChainOk(store, id);
    assert ParentListed(store, id);
    var p := store[id].parent.value;
    assert p < |store|;
    assert store[p].kind == Element;
    assert KidsOk(store, p);
    assert Listed(store[p].childIds, id) || Listed(store[p].attributeIds, id);
    if store[id].kind == Attribute {
      if Listed(store[p].childIds, id) {
        var i :| 0 <= i < |store[p].childIds| && store[p].childIds[i] == id;
        assert store[store[p].childIds[i]].kind != Attribute;
        assert false;
      } else {
        assert Listed(store[p].attributeIds, id);
        ListedSome(store[p].attributeIds, id);
      }
    } else {
      if Listed(store[p].attributeIds, id) {
        var i :| 0 <= i < |store[p].attributeIds| && store[p].attributeIds[i] == id;
        assert store[store[p].attributeIds[i]].kind == Attribute;
        assert false;
      } else {
        assert Listed(store[p].childIds, id);
        ListedSome(store[p].childIds, id);
      }
    }
  }

  function DetachId(store: seq<Slot>, id: Id): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    ensures WellFormedStore(DetachId(store, id))
    ensures |DetachId(store, id)| == |store|
    ensures DetachId(store, id)[id].parent.None?
    ensures DetachId(store, id)[id].depth == 0
    ensures DetachId(store, id)[id].kind == store[id].kind
    ensures DetachId(store, id)[id].name == store[id].name
    ensures DetachId(store, id)[id].value == store[id].value
    ensures store[id].parent.None? ==> DetachId(store, id) == store
  {
    if store[id].parent.None? then
      assert ChainOk(store, id);
      assert store[id].depth == 0;
      store
    else
      ParentSlotIndex(store, id);
      var p := store[id].parent.value;
      var asAttr := store[id].kind == Attribute;
      var ids := if asAttr then store[p].attributeIds else store[p].childIds;
      var found := IndexOf(ids, id);
      assert found.Some?;
      var idx := found.value;
      assert idx < |ids| && ids[idx] == id;
      assert asAttr ==> ids == store[p].attributeIds && idx < |store[p].attributeIds|;
      assert !asAttr ==> ids == store[p].childIds && idx < |store[p].childIds|;
      var child := ChildAt(store, p, idx, asAttr);
      assert asAttr ==> child == store[p].attributeIds[idx];
      assert !asAttr ==> child == store[p].childIds[idx];
      assert child == id;
      var store' := DetachAt(store, p, idx, asAttr);
      assert store'[ChildAt(store, p, idx, asAttr)].parent.None?;
      assert store'[child].parent.None? && store'[child].depth == 0;
      assert store'[id].kind == store[id].kind;
      assert store'[id].name == store[id].name;
      assert store'[id].value == store[id].value;
      store'
  }

  // -------------------------------------------------------------------------
  // §9.1.1.4 [[DeleteByIndex]] and §9.1.1.3 [[Delete]]
  //
  // [[DeleteByIndex]] receives a nat. The TypeError for a key that is not
  // ToString(ToUint32(P)) is the caller's NumericKey check, which never
  // reaches this function. A non-element has no children, so every index
  // is past [[Length]] and the store is unchanged.
  //
  // [[Delete]] on an attribute or child name walks from the high index.
  // Dropping a higher index leaves the lower indexes in place, which is
  // the same compaction as steps 4–6 (null the parent, remove, rename the
  // later properties down).
  // -------------------------------------------------------------------------

  function XmlDeleteByIndex(store: seq<Slot>, id: Id, i: nat): DeleteOutcome
    requires WellFormedStore(store) && id < |store|
    ensures var r := XmlDeleteByIndex(store, id, i);
      r.DeleteStore? && WellFormedStore(r.store) && |r.store| == |store| &&
      r.store[id].kind == store[id].kind &&
      ((store[id].kind != Element) || (i >= |store[id].childIds|) ==> r.store == store) &&
      (store[id].kind == Element && i < |store[id].childIds| ==>
        r.store[id].childIds == DropAt(store[id].childIds, i))
  {
    assert KidsOk(store, id);
    if (store[id].kind != Element) || (i >= |store[id].childIds|) then
      DeleteStore(store)
    else
      assert store[id].kind == Element && i < |store[id].childIds|;
      var store' := DetachAt(store, id, i, false);
      assert |store'| == |store|;
      assert store'[id].kind == Element;
      assert store'[id].childIds == DropAt(store[id].childIds, i);
      DeleteStore(store')
  }

  function DeleteAttrs(
    store: seq<Slot>, parent: Id, localName: string, uri: Option<string>, k: nat
  ): seq<Slot>
    requires WellFormedStore(store) && parent < |store|
    requires k == 0 || (store[parent].kind == Element && k <= |store[parent].attributeIds|)
    ensures WellFormedStore(DeleteAttrs(store, parent, localName, uri, k))
    ensures |DeleteAttrs(store, parent, localName, uri, k)| == |store|
    decreases k
  {
    if k == 0 then store
    else
      assert store[parent].kind == Element && k <= |store[parent].attributeIds|;
      var i := k - 1;
      assert i < |store[parent].attributeIds|;
      assert KidsOk(store, parent);
      var aid := store[parent].attributeIds[i];
      assert aid < |store|;
      if AttrHit(store, aid, localName, uri) then
        var store' := DetachAt(store, parent, i, true);
        assert |store'| == |store| && parent < |store'|;
        assert store'[parent].kind == Element;
        assert store'[parent].attributeIds == DropAt(store[parent].attributeIds, i);
        assert |store'[parent].attributeIds| == |store[parent].attributeIds| - 1;
        assert i <= |store'[parent].attributeIds|;
        DeleteAttrs(store', parent, localName, uri, i)
      else
        assert i < k && i <= |store[parent].attributeIds|;
        DeleteAttrs(store, parent, localName, uri, i)
  }

  function DeleteChildren(
    store: seq<Slot>, parent: Id, localName: string, uri: Option<string>, k: nat
  ): seq<Slot>
    requires WellFormedStore(store) && parent < |store|
    requires k == 0 || (store[parent].kind == Element && k <= |store[parent].childIds|)
    ensures WellFormedStore(DeleteChildren(store, parent, localName, uri, k))
    ensures |DeleteChildren(store, parent, localName, uri, k)| == |store|
    decreases k
  {
    if k == 0 then store
    else
      assert store[parent].kind == Element && k <= |store[parent].childIds|;
      var i := k - 1;
      assert i < |store[parent].childIds|;
      assert KidsOk(store, parent);
      var cid := store[parent].childIds[i];
      assert cid < |store|;
      if ChildHit(store, cid, localName, uri) then
        var store' := DetachAt(store, parent, i, false);
        assert |store'| == |store| && parent < |store'|;
        assert store'[parent].kind == Element;
        assert store'[parent].childIds == DropAt(store[parent].childIds, i);
        assert |store'[parent].childIds| == |store[parent].childIds| - 1;
        assert i <= |store'[parent].childIds|;
        DeleteChildren(store', parent, localName, uri, i)
      else
        assert i < k && i <= |store[parent].childIds|;
        DeleteChildren(store, parent, localName, uri, i)
  }

  // §9.1.1.3 [[Delete]]. P is already an XMLPropertyKey, which is ToXMLName
  // for a name this model accepts. A numeric key is step 1.
  function XmlDelete(store: seq<Slot>, id: Id, key: XMLPropertyKey): DeleteOutcome
    requires WellFormedStore(store) && id < |store|
    ensures XmlDelete(store, id, key).DeleteTypeError? ==> key.NumericKey?
    ensures XmlDelete(store, id, key).DeleteStore? ==>
      WellFormedStore(XmlDelete(store, id, key).store) &&
      |XmlDelete(store, id, key).store| == |store|
  {
    assert KidsOk(store, id);
    match key
    case NumericKey(_) => DeleteTypeError
    case AttrQuery(localName, uri) =>
      assert store[id].kind == Element || store[id].attributeIds == [];
      DeleteStore(DeleteAttrs(store, id, localName, uri, |store[id].attributeIds|))
    case ChildQuery(localName, uri) =>
      assert store[id].kind == Element || store[id].childIds == [];
      DeleteStore(DeleteChildren(store, id, localName, uri, |store[id].childIds|))
  }

  // -------------------------------------------------------------------------
  // §9.1.1.11 [[Insert]] and §9.1.1.12 [[Replace]]
  //
  // A numeric index is already a nat. The key wrappers return TypeError
  // for any other key (steps 3). Fuel is the lexicographic partner that
  // lets [[Replace]] of a list call [[Insert]], and [[Insert]] of one
  // value call [[Replace]]. Callers pass 2. Fuel 0 on a list [[Replace]]
  // returns the store unchanged; that call is not a spec path.
  //
  // Reading: i greater than [[Length]] leaves [[Insert]] unchanged.
  // Reading: [[Replace]] with i past [[Length]] appends one value, or the
  // whole list. It does not keep a gap and does not allocate a hole.
  // Reading: each list item is checked the way step 4 checks one XML
  // value, before the store changes. An item is detached from its old
  // parent first. §9.1 gives a node one parent, so the id is not copied.
  // When that parent is x and the old index is below i, i decreases.
  // Reading: an attribute item stays an attribute and is attached in
  // [[Attributes]]. childIds cannot hold one. The child index advances
  // only for a non-attribute.
  // -------------------------------------------------------------------------

  ghost predicate ValueInStore(store: seq<Slot>, v: HValue) {
    match v
    case VString(_) => true
    case VXml(id) => id < |store|
    case VList(list) =>
      forall k: nat | k < |list.items| :: list.items[k] < |store|
  }

  predicate BlocksInsert(store: seq<Slot>, x: Id, items: seq<Id>)
    requires WellFormedStore(store) && x < |store|
    requires forall k: nat | k < |items| :: items[k] < |store|
    decreases |items|
  {
    if |items| == 0 then false
    else (IsSelfOrAncestor(store, items[0], x) || BlocksInsert(store, x, items[1..]))
  }

  lemma NoneBlock(store: seq<Slot>, x: Id, items: seq<Id>)
    requires WellFormedStore(store) && x < |store|
    requires forall k: nat | k < |items| :: items[k] < |store|
    requires !BlocksInsert(store, x, items)
    ensures forall k: nat | k < |items| :: !IsSelfOrAncestor(store, items[k], x)
    decreases |items|
  {
    if |items| == 0 {
    } else {
      assert !IsSelfOrAncestor(store, items[0], x);
      assert !BlocksInsert(store, x, items[1..]);
      NoneBlock(store, x, items[1..]);
      forall k: nat | k < |items|
        ensures !IsSelfOrAncestor(store, items[k], x)
      {
        if k == 0 {
        } else {
          assert items[k] == items[1..][k - 1];
          assert k - 1 < |items[1..]|;
        }
      }
    }
  }

  lemma ProperAncestorIsElement(store: seq<Slot>, anc: Id, node: Id)
    requires WellFormedStore(store)
    requires anc < |store| && node < |store|
    requires IsSelfOrAncestor(store, anc, node) && anc != node
    ensures store[anc].kind == Element
    decreases store[node].depth
  {
    assert store[node].parent.Some?;
    var p := store[node].parent.value;
    if p == anc {
      assert ChainOk(store, node);
      assert store[p].kind == Element;
    } else {
      assert IsSelfOrAncestor(store, anc, p);
      ProperAncestorIsElement(store, anc, p);
    }
  }

  lemma SameAncestors(
    store: seq<Slot>, store': seq<Slot>, skip: Id, anc: Id, node: Id
  )
    requires WellFormedStore(store) && WellFormedStore(store')
    requires |store'| == |store|
    requires skip < |store| && anc < |store| && node < |store|
    requires !IsSelfOrAncestor(store, skip, node)
    requires forall j: nat {:trigger store'[j].parent} | j < |store| && j != skip ::
      store'[j].parent == store[j].parent
    ensures IsSelfOrAncestor(store', anc, node) == IsSelfOrAncestor(store, anc, node)
    decreases store[node].depth
  {
    if node == skip {
      assert IsSelfOrAncestor(store, skip, node);
      assert false;
    }
    assert store'[node].parent == store[node].parent;
    if node == anc {
    } else if store[node].parent.None? {
      assert store'[node].parent.None?;
    } else {
      var p := store[node].parent.value;
      assert ChainOk(store, node);
      assert p < |store|;
      assert store'[node].parent == Some(p);
      if p == skip {
        assert IsSelfOrAncestor(store, skip, node);
        assert false;
      }
      SameAncestors(store, store', skip, anc, p);
    }
  }

  // Unlink v when it has a parent. i moves left when v was a child of x
  // below i, because that removal shifts the later child indexes down.
  function DetachAdjust(store: seq<Slot>, x: Id, i: nat, v: Id): (seq<Slot>, nat)
    requires WellFormedStore(store)
    requires x < |store| && v < |store|
    requires store[x].kind == Element
    requires i <= |store[x].childIds|
    requires !IsSelfOrAncestor(store, v, x)
    ensures var (store', i') := DetachAdjust(store, x, i, v);
      WellFormedStore(store') && |store'| == |store| &&
      store'[v].parent.None? && store'[v].depth == 0 &&
      store'[v].kind == store[v].kind &&
      store'[x].kind == Element &&
      i' <= |store'[x].childIds| &&
      !IsSelfOrAncestor(store', v, x) &&
      (forall j: nat {:trigger store'[j].parent} | j < |store| && j != v ::
        store'[j].parent == store[j].parent)
  {
    if store[v].parent.None? then
      assert ChainOk(store, v);
      assert store[v].depth == 0;
      (store, i)
    else
      ParentSlotIndex(store, v);
      var p := store[v].parent.value;
      var asAttr := store[v].kind == Attribute;
      var ids := if asAttr then store[p].attributeIds else store[p].childIds;
      var found := IndexOf(ids, v);
      assert found.Some?;
      var idx := found.value;
      assert idx < |ids| && ids[idx] == v;
      assert asAttr ==> idx < |store[p].attributeIds|;
      assert !asAttr ==> idx < |store[p].childIds|;
      var child := ChildAt(store, p, idx, asAttr);
      assert child == v;
      var store' := DetachAt(store, p, idx, asAttr);
      assert store'[v].parent.None? && store'[v].depth == 0;
      assert store'[v].kind == store[v].kind;
      assert store'[x].kind == Element;
      forall j: nat | j < |store| && j != v
        ensures store'[j].parent == store[j].parent
      {
        assert store'[j].parent == store[j].parent;
      }
      SameAncestors(store, store', v, v, x);
      var i' := if (!asAttr) && (p == x) && (idx < i) then i - 1 else i;
      if (!asAttr) && (p == x) then
        assert store'[x].childIds == DropAt(store[x].childIds, idx);
        assert |store'[x].childIds| == |store[x].childIds| - 1;
        if idx < i then
          assert i > 0;
          assert i' == i - 1;
          assert i' <= |store'[x].childIds|;
          (store', i')
        else
          assert idx >= i;
          assert idx < |store[x].childIds|;
          assert i' == i;
          assert i <= |store[x].childIds| - 1;
          assert i' <= |store'[x].childIds|;
          (store', i')
      else if p != x then
        assert store'[x].childIds == store[x].childIds;
        assert i' == i;
        assert i' <= |store'[x].childIds|;
        (store', i')
      else
        assert asAttr;
        assert store'[x].childIds == store[x].childIds;
        assert i' == i;
        assert i' <= |store'[x].childIds|;
        (store', i')
  }

  // Link a detached v under x. An attribute goes on the attribute list.
  function PlaceOne(store: seq<Slot>, x: Id, i: nat, v: Id): (seq<Slot>, nat)
    requires WellFormedStore(store)
    requires x < |store| && v < |store|
    requires store[x].kind == Element
    requires i <= |store[x].childIds|
    requires !IsSelfOrAncestor(store, v, x)
    ensures var (store', i') := PlaceOne(store, x, i, v);
      WellFormedStore(store') && |store'| == |store| &&
      store'[x].kind == Element &&
      i' <= |store'[x].childIds| &&
      store'[v].parent == Some(x) &&
      (forall j: nat {:trigger store'[j].parent} | j < |store| && j != v ::
        store'[j].parent == store[j].parent)
  {
    var taken := DetachAdjust(store, x, i, v);
    var store1 := taken.0;
    var i1 := taken.1;
    var asAttr := store1[v].kind == Attribute;
    var index := if asAttr then |store1[x].attributeIds| else i1;
    assert store1[v].parent.None?;
    assert !IsSelfOrAncestor(store1, v, x);
    assert asAttr ==> store1[v].kind == Attribute;
    assert !asAttr ==> store1[v].kind != Attribute;
    assert asAttr ==> index <= |store1[x].attributeIds|;
    assert !asAttr ==> index <= |store1[x].childIds|;
    var store2 := Attach(store1, x, index, v, asAttr);
    assert store2[v].parent == Some(x);
    assert store2[x].kind == Element;
    forall j: nat | j < |store| && j != v
      ensures store2[j].parent == store[j].parent
    {
      assert store2[j].parent == store1[j].parent;
      assert store1[j].parent == store[j].parent;
    }
    var i2 := if asAttr then i1 else i1 + 1;
    if asAttr then
      assert store2[x].childIds == store1[x].childIds;
      assert i2 == i1;
      assert i2 <= |store2[x].childIds|;
      (store2, i2)
    else
      assert store2[x].childIds == InsertIds(store1[x].childIds, i1, [v]);
      assert |store2[x].childIds| == |store1[x].childIds| + 1;
      assert i2 == i1 + 1;
      assert i2 <= |store2[x].childIds|;
      (store2, i2)
  }

  function InsertItems(store: seq<Slot>, x: Id, i: nat, items: seq<Id>): seq<Slot>
    requires WellFormedStore(store) && x < |store| && store[x].kind == Element
    requires i <= |store[x].childIds|
    requires forall k: nat | k < |items| :: items[k] < |store|
    requires forall k: nat | k < |items| :: !IsSelfOrAncestor(store, items[k], x)
    ensures WellFormedStore(InsertItems(store, x, i, items))
    ensures |InsertItems(store, x, i, items)| == |store|
    ensures InsertItems(store, x, i, items)[x].kind == Element
    decreases |items|
  {
    if |items| == 0 then store
    else
      var v := items[0];
      var placed := PlaceOne(store, x, i, v);
      var store1 := placed.0;
      var i1 := placed.1;
      forall k: nat | k < |items[1..]|
        ensures items[1..][k] < |store1|
        ensures !IsSelfOrAncestor(store1, items[1..][k], x)
      {
        var w := items[k + 1];
        assert w == items[1..][k];
        assert w < |store|;
        assert w < |store1|;
        if w == v {
          SameAncestors(store, store1, v, v, x);
        } else {
          SameAncestors(store, store1, v, w, x);
        }
      }
      InsertItems(store1, x, i1, items[1..])
  }

  // Step 7: a new text node whose [[Value]] is the string.
  function ReplaceWithText(store: seq<Slot>, x: Id, i: nat, text: string): seq<Slot>
    requires WellFormedStore(store) && x < |store| && store[x].kind == Element
    requires i <= |store[x].childIds|
    ensures WellFormedStore(ReplaceWithText(store, x, i, text))
    ensures |store| <= |ReplaceWithText(store, x, i, text)|
    ensures x < |ReplaceWithText(store, x, i, text)|
  {
    var base :=
      if i < |store[x].childIds| then
        var store0 := DetachAt(store, x, i, false);
        assert |store0| == |store| && store0[x].kind == Element;
        assert store0[x].childIds == DropAt(store[x].childIds, i);
        assert |store0[x].childIds| == |store[x].childIds| - 1;
        assert i <= |store0[x].childIds|;
        store0
      else
        store;
    var pair := AddText(base, text);
    var s1 := pair.0;
    var tid := pair.1;
    assert tid == |base| && |s1| == |base| + 1;
    assert s1[tid].parent.None? && s1[tid].kind == Text;
    assert x < |base|;
    forall j: nat | j < |base|
      ensures s1[j] == base[j]
    {
    }
    assert s1[x] == base[x];
    assert s1[x].kind == Element;
    assert i <= |s1[x].childIds|;
    assert |base| == |store| && x < |base|;
    assert |base| < |s1|;
    PrefixClosed(base, s1);
    FreshNotAncestor(s1, |base|, tid, x);
    var linked := Attach(s1, x, i, tid, false);
    assert |linked| == |s1|;
    linked
  }

  // Step 5.b–5.d. v is already not an ancestor of x. If v is the occupant,
  // this is a no-op. Otherwise v is detached first, then the occupant.
  function MoveNode(store: seq<Slot>, x: Id, i: nat, v: Id): seq<Slot>
    requires WellFormedStore(store)
    requires x < |store| && v < |store|
    requires store[x].kind == Element
    requires store[v].kind != Attribute
    requires i <= |store[x].childIds|
    requires !IsSelfOrAncestor(store, v, x)
    ensures WellFormedStore(MoveNode(store, x, i, v))
    ensures |MoveNode(store, x, i, v)| == |store|
    ensures x < |MoveNode(store, x, i, v)|
  {
    if (i < |store[x].childIds|) && (store[x].childIds[i] == v) then store
    else
      var taken := DetachAdjust(store, x, i, v);
      var store1 := taken.0;
      var i1 := taken.1;
      var store2 :=
        if i1 < |store1[x].childIds| then
          ChildAtOk(store1, x, i1, false);
          var occ := ChildAt(store1, x, i1, false);
          assert occ != v;
          assert !IsSelfOrAncestor(store1, occ, x);
          var dropped := DetachAt(store1, x, i1, false);
          assert |dropped| == |store1|;
          assert dropped[x].kind == Element;
          assert dropped[x].childIds == DropAt(store1[x].childIds, i1);
          assert |dropped[x].childIds| == |store1[x].childIds| - 1;
          assert i1 <= |dropped[x].childIds|;
          forall j: nat | j < |store1| && j != occ
            ensures dropped[j].parent == store1[j].parent
          {
          }
          assert dropped[v].parent == store1[v].parent;
          assert dropped[v].parent.None?;
          assert dropped[v].kind == store1[v].kind;
          SameAncestors(store1, dropped, occ, v, x);
          dropped
        else
          store1;
      assert store2[v].parent.None?;
      assert store2[v].kind != Attribute;
      assert !IsSelfOrAncestor(store2, v, x);
      assert store2[x].kind == Element;
      assert i1 <= |store2[x].childIds|;
      assert |store1| == |store|;
      assert |store2| == |store|;
      var linked := Attach(store2, x, i1, v, false);
      assert |linked| == |store|;
      linked
  }

  function XmlInsert(store: seq<Slot>, x: Id, i: nat, v: HValue, fuel: nat): InsertOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, v)
    ensures var r := XmlInsert(store, x, i, v, fuel);
      r.InsertStore? ==> WellFormedStore(r.store) && x < |r.store| && |store| <= |r.store|
    decreases fuel, 1
  {
    if store[x].kind != Element then InsertStore(store)
    else if i > |store[x].childIds| then InsertStore(store)
    else
      match v
      case VString(_) =>
        var replaced := XmlReplace(store, x, i, v, fuel);
        FromReplace(replaced)
      case VXml(id) =>
        if IsSelfOrAncestor(store, id, x) then InsertAncestorError
        else
          var replaced := XmlReplace(store, x, i, v, fuel);
          FromReplace(replaced)
      case VList(list) =>
        if |list.items| == 0 then InsertStore(store)
        else if BlocksInsert(store, x, list.items) then InsertAncestorError
        else
          NoneBlock(store, x, list.items);
          InsertStore(InsertItems(store, x, i, list.items))
  }

  function FromReplace(r: ReplaceOutcome): InsertOutcome
    ensures r.ReplaceStore? ==>
      FromReplace(r).InsertStore? && FromReplace(r).store == r.store
    ensures !r.ReplaceStore? ==> !FromReplace(r).InsertStore?
  {
    match r
    case ReplaceStore(s) => InsertStore(s)
    case ReplaceTypeError => InsertTypeError
    case ReplaceAncestorError => InsertAncestorError
  }

  function XmlReplace(store: seq<Slot>, x: Id, i: nat, v: HValue, fuel: nat): ReplaceOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, v)
    ensures var r := XmlReplace(store, x, i, v, fuel);
      r.ReplaceStore? ==> WellFormedStore(r.store) && x < |r.store| && |store| <= |r.store|
    decreases fuel, 0
  {
    if store[x].kind != Element then ReplaceStore(store)
    else if v.VList? && fuel == 0 then ReplaceStore(store)
    else
      var len := |store[x].childIds|;
      var i2 := if i >= len then len else i;
      match v
      case VList(list) =>
        if BlocksInsert(store, x, list.items) then ReplaceAncestorError
        else if i >= len then
          var inserted := XmlInsert(store, x, len, v, fuel - 1);
          FromInsert(inserted)
        else
          var deleted := XmlDeleteByIndex(store, x, i);
          var store1 := deleted.store;
          assert |store1| == |store| && store1[x].kind == Element;
          assert store1[x].childIds == DropAt(store[x].childIds, i);
          assert |store1[x].childIds| == len - 1;
          assert i <= |store1[x].childIds|;
          assert ValueInStore(store1, v);
          var inserted := XmlInsert(store1, x, i, v, fuel - 1);
          FromInsert(inserted)
      case VString(text) =>
        ReplaceStore(ReplaceWithText(store, x, i2, text))
      case VXml(id) =>
        if store[id].kind == Attribute then
          ReplaceStore(ReplaceWithText(store, x, i2, HeapToString(store, id)))
        else if (store[id].kind == Element) && IsSelfOrAncestor(store, id, x) then
          ReplaceAncestorError
        else if store[id].kind == Element then
          assert !IsSelfOrAncestor(store, id, x);
          ReplaceStore(MoveNode(store, x, i2, id))
        else if IsSelfOrAncestor(store, id, x) then
          if id == x then
            assert store[id].kind == store[x].kind;
            assert false;
            ReplaceStore(store)
          else
            ProperAncestorIsElement(store, id, x);
            assert false;
            ReplaceStore(store)
        else
          assert store[id].kind != Attribute;
          assert !IsSelfOrAncestor(store, id, x);
          ReplaceStore(MoveNode(store, x, i2, id))
  }

  function FromInsert(r: InsertOutcome): ReplaceOutcome
    ensures r.InsertStore? ==>
      FromInsert(r).ReplaceStore? && FromInsert(r).store == r.store
    ensures !r.InsertStore? ==> !FromInsert(r).ReplaceStore?
  {
    match r
    case InsertStore(s) => ReplaceStore(s)
    case InsertTypeError => ReplaceTypeError
    case InsertAncestorError => ReplaceAncestorError
  }

  // §9.1.1.11. A key that is not a canonical index is step 3.
  function XmlInsertKey(
    store: seq<Slot>, x: Id, key: XMLPropertyKey, v: HValue
  ): InsertOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, v)
    ensures XmlInsertKey(store, x, key, v).InsertStore? ==>
      WellFormedStore(XmlInsertKey(store, x, key, v).store)
    ensures !key.NumericKey? ==> XmlInsertKey(store, x, key, v).InsertTypeError?
  {
    match key
    case NumericKey(i) => XmlInsert(store, x, i, v, 2)
    case ChildQuery(_, _) => InsertTypeError
    case AttrQuery(_, _) => InsertTypeError
  }

  // §9.1.1.12. A key that is not a canonical index is step 3.
  function XmlReplaceKey(
    store: seq<Slot>, x: Id, key: XMLPropertyKey, v: HValue
  ): ReplaceOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, v)
    ensures XmlReplaceKey(store, x, key, v).ReplaceStore? ==>
      WellFormedStore(XmlReplaceKey(store, x, key, v).store)
    ensures !key.NumericKey? ==> XmlReplaceKey(store, x, key, v).ReplaceTypeError?
  {
    match key
    case NumericKey(i) => XmlReplace(store, x, i, v, 2)
    case ChildQuery(_, _) => ReplaceTypeError
    case AttrQuery(_, _) => ReplaceTypeError
  }

  // -------------------------------------------------------------------------
  // §9.1.1.2 [[Put]]
  //
  // Step 1 throws on a numeric key. Step 2 returns a non-element unchanged.
  // A string value is already ToString of a string. Text and attribute
  // values are stringified before the attribute or element path. ToString
  // of a deep copy equals ToString of the original, so the attribute path
  // stringifies the original and does not allocate that copy.
  //
  // Reading: step 6.e.ii removes the attribute j from [[Attributes]]. The
  // printed [[Delete]](j.[[Name]]) would take the element path.
  // Step 6.g stores the string. Creating the attribute with that string is
  // the same observable result.
  // Step 12 builds the temporary element only when primitiveAssign is true.
  // A string stored under "*" is not primitiveAssign, so step 14 replaces
  // with that string and the string becomes a text node.
  // -------------------------------------------------------------------------

  function AssignedName(localName: string, uri: Option<string>, defaultNs: string): QName
    ensures AssignedName(localName, uri, defaultNs).localName == localName
    ensures AssignedName(localName, uri, defaultNs).uri.Some?
    ensures uri.None? ==> AssignedName(localName, uri, defaultNs).uri == Some(defaultNs)
    ensures uri.Some? ==> AssignedName(localName, uri, defaultNs).uri == uri
  {
    if uri.None? then
      QNameConstruct(localName, QnNamespace(NamespaceFromUriString(defaultNs)))
    else
      QNameCopy(QName(uri, localName))
  }

  function AttributeNameOf(localName: string, uri: Option<string>): QName
    ensures AttributeNameOf(localName, uri).localName == localName
    ensures AttributeNameOf(localName, uri).uri.Some?
    ensures uri.None? ==> AttributeNameOf(localName, uri).uri == Some("")
    ensures uri.Some? ==> AttributeNameOf(localName, uri).uri == uri
  {
    if uri.None? then
      QNameConstruct(localName, QnNamespace(NamespaceZero()))
    else
      QNameCopy(QName(uri, localName))
  }

  // §9.2.1.7. Each item is [[DeepCopy]]'d. [[TargetObject]] and
  // [[TargetProperty]] are copied onto the new list.
  function HeapDeepCopyList(shape: seq<Slot>, acc: seq<Slot>, ids: seq<Id>): (seq<Slot>, seq<Id>)
    requires WellFormedStore(shape) && WellFormedStore(acc)
    requires forall k: nat | k < |ids| :: ids[k] < |shape|
    ensures var (acc', nids) := HeapDeepCopyList(shape, acc, ids);
      WellFormedStore(acc') && |acc| <= |acc'| && |nids| == |ids| &&
      (forall j: nat {:trigger acc'[j]} | j < |acc| :: acc'[j] == acc[j]) &&
      (forall k: nat | k < |nids| ::
        |acc| <= nids[k] < |acc'| && acc'[nids[k]].parent.None?)
    decreases |ids|
  {
    if |ids| == 0 then (acc, [])
    else
      var copied := HeapDeepCopy(shape, acc, ids[0]);
      var acc1 := copied.0;
      var nid := copied.1;
      assert |acc| <= nid < |acc1|;
      assert acc1[nid].parent.None?;
      var restCopy := HeapDeepCopyList(shape, acc1, ids[1..]);
      var acc2 := restCopy.0;
      var rest := restCopy.1;
      assert |rest| == |ids| - 1;
      assert |acc| <= |acc1| <= |acc2|;
      assert nid < |acc1|;
      forall j: nat | j < |acc|
        ensures acc2[j] == acc[j]
      {
        assert j < |acc1| <= |acc2|;
        assert acc2[j] == acc1[j];
        assert acc1[j] == acc[j];
      }
      assert acc2[nid] == acc1[nid];
      var nids := [nid] + rest;
      forall k: nat | k < |nids|
        ensures |acc| <= nids[k] < |acc2| && acc2[nids[k]].parent.None?
      {
        if k == 0 {
          assert nids[0] == nid;
          assert acc2[nid].parent.None?;
        } else {
          assert nids[k] == rest[k - 1];
          assert |acc1| <= rest[k - 1];
          assert |acc| <= |acc1|;
        }
      }
      (acc2, nids)
  }

  function PrepareContent(store: seq<Slot>, v: HValue): (seq<Slot>, HValue)
    requires WellFormedStore(store)
    requires ValueInStore(store, v)
    ensures var (store', c) := PrepareContent(store, v);
      WellFormedStore(store') && |store| <= |store'| &&
      (forall j: nat {:trigger store'[j]} | j < |store| :: store'[j] == store[j]) &&
      ValueInStore(store', c)
  {
    match v
    case VString(_) => (store, v)
    case VXml(id) =>
      if (store[id].kind == Text) || (store[id].kind == Attribute) then
        (store, VString(HeapToString(store, id)))
      else
        var copied := HeapDeepCopy(store, store, id);
        var store' := copied.0;
        var nid := copied.1;
        assert |store| <= nid < |store'|;
        assert ValueInStore(store', VXml(nid));
        (store', VXml(nid))
    case VList(list) =>
      var copied := HeapDeepCopyList(store, store, list.items);
      var store' := copied.0;
      var nids := copied.1;
      var c := VList(HList(nids, list.target, list.prop));
      assert |store| <= |store'|;
      assert ValueInStore(store', c);
      (store', c)
  }

  function AttributeString(store: seq<Slot>, v: HValue): string
    requires WellFormedStore(store)
    requires ValueInStore(store, v)
  {
    match v
    case VString(text) => text
    case VXml(id) => HeapToString(store, id)
    case VList(list) =>
      if |list.items| == 0 then ""
      else JoinToString(store, list.items)
  }

  function FirstHit(
    store: seq<Slot>, parent: Id, index: nat, localName: string, uri: Option<string>, asAttr: bool
  ): Option<nat>
    requires WellFormedStore(store) && parent < |store| && store[parent].kind == Element
    requires asAttr ==> index <= |store[parent].attributeIds|
    requires !asAttr ==> index <= |store[parent].childIds|
    ensures var found := FirstHit(store, parent, index, localName, uri, asAttr);
      found.Some? ==>
        (asAttr ==>
          found.value < |store[parent].attributeIds| &&
          AttrHit(store, store[parent].attributeIds[found.value], localName, uri)) &&
        (!asAttr ==>
          found.value < |store[parent].childIds| &&
          ChildHit(store, store[parent].childIds[found.value], localName, uri))
    decreases (if asAttr then |store[parent].attributeIds| else |store[parent].childIds|) - index
  {
    var ids := if asAttr then store[parent].attributeIds else store[parent].childIds;
    if index == |ids| then None
    else
      assert KidsOk(store, parent);
      var id := ids[index];
      assert id < |store|;
      var hit := if asAttr then AttrHit(store, id, localName, uri) else ChildHit(store, id, localName, uri);
      if hit then Some(index)
      else FirstHit(store, parent, index + 1, localName, uri, asAttr)
  }

  function DropHitsExcept(
    store: seq<Slot>, parent: Id, k: nat, keep: nat,
    localName: string, uri: Option<string>, asAttr: bool
  ): seq<Slot>
    requires WellFormedStore(store) && parent < |store| && store[parent].kind == Element
    requires asAttr ==> k <= |store[parent].attributeIds| && keep < |store[parent].attributeIds|
    requires !asAttr ==> k <= |store[parent].childIds| && keep < |store[parent].childIds|
    ensures WellFormedStore(DropHitsExcept(store, parent, k, keep, localName, uri, asAttr))
    ensures |DropHitsExcept(store, parent, k, keep, localName, uri, asAttr)| == |store|
    ensures DropHitsExcept(store, parent, k, keep, localName, uri, asAttr)[parent].kind == Element
    decreases k
  {
    if k == 0 then store
    else
      var i := k - 1;
      var ids := if asAttr then store[parent].attributeIds else store[parent].childIds;
      assert i < |ids|;
      assert KidsOk(store, parent);
      var id := ids[i];
      assert id < |store|;
      var hit := if asAttr then AttrHit(store, id, localName, uri) else ChildHit(store, id, localName, uri);
      if (i > keep) && hit then
        var store' := DetachAt(store, parent, i, asAttr);
        assert |store'| == |store| && store'[parent].kind == Element;
        if asAttr then
          assert store'[parent].attributeIds == DropAt(store[parent].attributeIds, i);
          assert |store'[parent].attributeIds| == |store[parent].attributeIds| - 1;
          assert keep < |store'[parent].attributeIds|;
          assert i <= |store'[parent].attributeIds|;
          DropHitsExcept(store', parent, i, keep, localName, uri, asAttr)
        else
          assert store'[parent].childIds == DropAt(store[parent].childIds, i);
          assert |store'[parent].childIds| == |store[parent].childIds| - 1;
          assert keep < |store'[parent].childIds|;
          assert i <= |store'[parent].childIds|;
          DropHitsExcept(store', parent, i, keep, localName, uri, asAttr)
      else
        DropHitsExcept(store, parent, i, keep, localName, uri, asAttr)
  }

  function StripChildren(store: seq<Slot>, id: Id, k: nat): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    requires k == 0 || (store[id].kind == Element && k <= |store[id].childIds|)
    ensures WellFormedStore(StripChildren(store, id, k))
    ensures |StripChildren(store, id, k)| == |store|
    ensures StripChildren(store, id, k)[id].kind == store[id].kind
    decreases k
  {
    if k == 0 then store
    else
      assert store[id].kind == Element && k <= |store[id].childIds|;
      var store' := DetachAt(store, id, k - 1, false);
      assert |store'| == |store| && store'[id].kind == Element;
      assert store'[id].childIds == DropAt(store[id].childIds, k - 1);
      assert |store'[id].childIds| == |store[id].childIds| - 1;
      assert k - 1 <= |store'[id].childIds|;
      StripChildren(store', id, k - 1)
  }

  function CreateAttribute(
    store: seq<Slot>, x: Id, localName: string, uri: Option<string>, text: string
  ): seq<Slot>
    requires WellFormedStore(store) && x < |store| && store[x].kind == Element
    ensures WellFormedStore(CreateAttribute(store, x, localName, uri, text))
    ensures |store| <= |CreateAttribute(store, x, localName, uri, text)|
    ensures x < |CreateAttribute(store, x, localName, uri, text)|
  {
    var q := AttributeNameOf(localName, uri);
    var ns := GetNamespace(q, []);
    var created := AddAttribute(store, q.uri, localName, text);
    var s1 := created.0;
    var aid := created.1;
    assert aid == |store| && s1[aid].parent.None? && s1[aid].kind == Attribute;
    forall j: nat | j < |store|
      ensures s1[j] == store[j]
    {
    }
    assert s1[x].kind == Element;
    PrefixClosed(store, s1);
    FreshNotAncestor(s1, |store|, aid, x);
    var s2 := Attach(s1, x, |s1[x].attributeIds|, aid, true);
    var s3 := HeapAddInScope(s2, x, ns);
    assert aid == |store| && aid < |s1|;
    assert |s2| == |s1| && |s3| == |s2|;
    assert x < |store| && x < |s3|;
    s3
  }

  function PutAttribute(
    store: seq<Slot>, x: Id, localName: string, uri: Option<string>, text: string
  ): seq<Slot>
    requires WellFormedStore(store) && x < |store| && store[x].kind == Element
    ensures WellFormedStore(PutAttribute(store, x, localName, uri, text))
    ensures |store| <= |PutAttribute(store, x, localName, uri, text)|
    ensures x < |PutAttribute(store, x, localName, uri, text)|
  {
    if !IsXmlName(localName) then store
    else
      var found := FirstHit(store, x, 0, localName, uri, true);
      match found
      case None => CreateAttribute(store, x, localName, uri, text)
      case Some(keep) =>
        var cleared := DropHitsExcept(store, x, |store[x].attributeIds|, keep, localName, uri, true);
        var again := FirstHit(cleared, x, 0, localName, uri, true);
        match again
        case None => cleared
        case Some(i) =>
          var aid := cleared[x].attributeIds[i];
          assert KidsOk(cleared, x);
          assert aid < |cleared| && cleared[aid].kind == Attribute;
          SetValue(cleared, aid, text)
  }

  function CreatePrimitive(
    store: seq<Slot>, x: Id, localName: string, uri: Option<string>, text: string, defaultNs: string
  ): seq<Slot>
    requires WellFormedStore(store) && x < |store| && store[x].kind == Element
    ensures WellFormedStore(CreatePrimitive(store, x, localName, uri, text, defaultNs))
    ensures |store| <= |CreatePrimitive(store, x, localName, uri, text, defaultNs)|
    ensures x < |CreatePrimitive(store, x, localName, uri, text, defaultNs)|
  {
    var q := AssignedName(localName, uri, defaultNs);
    var ns := GetNamespace(q, []);
    var created := AddElementSlot(store, q, []);
    var s1 := created.0;
    var y := created.1;
    assert y == |store| && s1[y].parent.None? && s1[y].kind == Element;
    forall j: nat | j < |store|
      ensures s1[j] == store[j]
    {
    }
    assert s1[x].kind == Element;
    assert |s1[x].childIds| == |store[x].childIds|;
    PrefixClosed(store, s1);
    FreshNotAncestor(s1, |store|, y, x);
    var s2 := Attach(s1, x, |s1[x].childIds|, y, false);
    var s3 := HeapAddInScope(s2, y, ns);
    assert s3[y].kind == Element;
    assert y == |store| && y < |s1|;
    assert |s2| == |s1| && |s3| == |s2|;
    assert x < |s3|;
    if text == "" then s3
    else
      assert |s3[y].childIds| == 0;
      var grown := ReplaceWithText(s3, y, 0, text);
      assert |s3| <= |grown| && x < |grown|;
      grown
  }

  function PutPrimitive(
    store: seq<Slot>, x: Id, localName: string, uri: Option<string>, text: string, defaultNs: string
  ): seq<Slot>
    requires WellFormedStore(store) && x < |store| && store[x].kind == Element
    requires localName != "*"
    ensures WellFormedStore(PutPrimitive(store, x, localName, uri, text, defaultNs))
    ensures |store| <= |PutPrimitive(store, x, localName, uri, text, defaultNs)|
    ensures x < |PutPrimitive(store, x, localName, uri, text, defaultNs)|
  {
    var found := FirstHit(store, x, 0, localName, uri, false);
    match found
    case None => CreatePrimitive(store, x, localName, uri, text, defaultNs)
    case Some(keep) =>
      var cleared := DropHitsExcept(store, x, |store[x].childIds|, keep, localName, uri, false);
      var again := FirstHit(cleared, x, 0, localName, uri, false);
      match again
      case None => cleared
      case Some(i) =>
        var y := cleared[x].childIds[i];
        assert KidsOk(cleared, x);
        assert y < |cleared| && cleared[y].kind == Element;
        var stripped := StripChildren(cleared, y, |cleared[y].childIds|);
        assert |cleared| == |store| && |stripped| == |cleared| && x < |stripped|;
        if text == "" then stripped
        else
          var grown := ReplaceWithText(stripped, y, 0, text);
          assert |stripped| <= |grown| && x < |grown|;
          grown
  }

  function FromReplacePut(r: ReplaceOutcome): PutOutcome
    ensures r.ReplaceStore? ==> FromReplacePut(r).PutStore? && FromReplacePut(r).store == r.store
  {
    match r
    case ReplaceStore(s) => PutStore(s)
    case ReplaceTypeError => PutTypeError
    case ReplaceAncestorError => PutAncestorError
  }

  function PutStructured(store: seq<Slot>, x: Id, localName: string, uri: Option<string>, c: HValue): PutOutcome
    requires WellFormedStore(store) && x < |store| && store[x].kind == Element
    requires ValueInStore(store, c)
    ensures var r := PutStructured(store, x, localName, uri, c);
      r.PutStore? ==> WellFormedStore(r.store) && x < |r.store| && |store| <= |r.store|
  {
    var found := FirstHit(store, x, 0, localName, uri, false);
    var cleared :=
      match found
      case None => store
      case Some(keep) =>
        DropHitsExcept(store, x, |store[x].childIds|, keep, localName, uri, false);
    var again := FirstHit(cleared, x, 0, localName, uri, false);
    var i :=
      match again
      case None => |cleared[x].childIds|
      case Some(hit) => hit;
    assert i <= |cleared[x].childIds|;
    assert ValueInStore(cleared, c);
    assert |cleared| == |store| && x < |cleared|;
    var replaced := XmlReplace(cleared, x, i, c, 2);
    assert replaced.ReplaceStore? ==> x < |replaced.store| && |store| <= |replaced.store|;
    FromReplacePut(replaced)
  }

  // §9.1.1.2. defaultNs is the uri from GetDefaultNamespace(), already
  // resolved. The scope chain is not walked. Step 12.b.i stores
  // QName(Some(defaultNs), localName), including Some("") when the uri is empty.
  function XmlPut(
    store: seq<Slot>, x: Id, key: XMLPropertyKey, v: HValue, defaultNs: string
  ): PutOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, v)
    ensures var r := XmlPut(store, x, key, v, defaultNs);
      (r.PutStore? ==> WellFormedStore(r.store) && x < |r.store| && |store| <= |r.store|) &&
      (key.NumericKey? ==> r.PutTypeError?)
  {
    match key
    case NumericKey(_) => PutTypeError
    case AttrQuery(localName, uri) =>
      if store[x].kind != Element then PutStore(store)
      else
        var text := AttributeString(store, v);
        PutStore(PutAttribute(store, x, localName, uri, text))
    case ChildQuery(localName, uri) =>
      if store[x].kind != Element then PutStore(store)
      else if (!IsXmlName(localName)) && (localName != "*") then PutStore(store)
      else
        var prepared := PrepareContent(store, v);
        var store1 := prepared.0;
        var c := prepared.1;
        assert store1[x] == store[x];
        assert store1[x].kind == Element;
        if c.VString? && (localName != "*") then
          PutStore(PutPrimitive(store1, x, localName, uri, c.text, defaultNs))
        else
          PutStructured(store1, x, localName, uri, c)
  }

  // -------------------------------------------------------------------------
  // §13.4.4 methods that call [[Insert]], [[Replace]], or [[Put]], and
  // §11.3.1 / §11.6.1 once the base is an id and the name is a key.
  //
  // appendChild follows [[Get]]("*") then list [[Put]] at the child length.
  // The list put inserts an empty text and then [[Replace]]s it with child,
  // so the text is allocated and left detached. A non-element still returns x.
  // insertChildAfter and insertChildBefore return no object when x is not an
  // element or child1 is not a child of x. That result is CallUndefined.
  // replace (§13.4.4.32) with no matching child returns x unchanged.
  // A property name that is not a canonical index or a QName is residue;
  // this function accepts NumericKey and ChildQuery, including "*".
  // -------------------------------------------------------------------------

  function CallFromInsert(x: Id, r: InsertOutcome): CallOutcome
    ensures r.InsertStore? ==>
      CallFromInsert(x, r).CallStore? && CallFromInsert(x, r).store == r.store &&
      CallFromInsert(x, r).id == x
  {
    match r
    case InsertStore(s) => CallStore(s, x)
    case InsertTypeError => CallTypeError
    case InsertAncestorError => CallAncestorError
  }

  function CallFromReplace(x: Id, r: ReplaceOutcome): CallOutcome
    ensures r.ReplaceStore? ==>
      CallFromReplace(x, r).CallStore? && CallFromReplace(x, r).store == r.store &&
      CallFromReplace(x, r).id == x
  {
    match r
    case ReplaceStore(s) => CallStore(s, x)
    case ReplaceTypeError => CallTypeError
    case ReplaceAncestorError => CallAncestorError
  }

  function CallFromPut(x: Id, r: PutOutcome): CallOutcome
    ensures r.PutStore? ==>
      CallFromPut(x, r).CallStore? && CallFromPut(x, r).store == r.store &&
      CallFromPut(x, r).id == x
  {
    match r
    case PutStore(s) => CallStore(s, x)
    case PutTypeError => CallTypeError
    case PutAncestorError => CallAncestorError
  }

  // §13.4.4.3
  function AppendChild(store: seq<Slot>, x: Id, child: HValue): CallOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, child)
    ensures AppendChild(store, x, child).CallStore? ==>
      WellFormedStore(AppendChild(store, x, child).store) &&
      AppendChild(store, x, child).id == x
  {
    if store[x].kind != Element then CallStore(store, x)
    else
      var n := |store[x].childIds|;
      var inserted := XmlInsert(store, x, n, VString(""), 2);
      match inserted
      case InsertStore(s1) =>
        CallFromReplace(x, XmlReplace(s1, x, n, child, 2))
      case InsertTypeError => CallTypeError
      case InsertAncestorError => CallAncestorError
  }

  // §13.4.4.29. [[Insert]] at "0", then return x.
  function PrependChild(store: seq<Slot>, x: Id, child: HValue): CallOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, child)
    ensures PrependChild(store, x, child).CallStore? ==>
      WellFormedStore(PrependChild(store, x, child).store) &&
      PrependChild(store, x, child).id == x
  {
    CallFromInsert(x, XmlInsert(store, x, 0, child, 2))
  }

  // §13.4.4.18. child1 null inserts at "0".
  function InsertChildAfter(store: seq<Slot>, x: Id, child1: Option<Id>, child2: HValue): CallOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, child2)
    ensures InsertChildAfter(store, x, child1, child2).CallStore? ==>
      WellFormedStore(InsertChildAfter(store, x, child1, child2).store)
  {
    if store[x].kind != Element then CallUndefined(store)
    else
      match child1
      case None => CallFromInsert(x, XmlInsert(store, x, 0, child2, 2))
      case Some(id) =>
        var found := IndexOf(store[x].childIds, id);
        match found
        case None => CallUndefined(store)
        case Some(i) => CallFromInsert(x, XmlInsert(store, x, i + 1, child2, 2))
  }

  // §13.4.4.19. child1 null inserts at [[Length]].
  function InsertChildBefore(store: seq<Slot>, x: Id, child1: Option<Id>, child2: HValue): CallOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, child2)
    ensures InsertChildBefore(store, x, child1, child2).CallStore? ==>
      WellFormedStore(InsertChildBefore(store, x, child1, child2).store)
  {
    if store[x].kind != Element then CallUndefined(store)
    else
      match child1
      case None =>
        CallFromInsert(x, XmlInsert(store, x, |store[x].childIds|, child2, 2))
      case Some(id) =>
        var found := IndexOf(store[x].childIds, id);
        match found
        case None => CallUndefined(store)
        case Some(i) => CallFromInsert(x, XmlInsert(store, x, i, child2, 2))
  }

  // §13.4.4.33. [[Put]](x, "*", value), then return x.
  function SetChildren(store: seq<Slot>, x: Id, value: HValue, defaultNs: string): CallOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, value)
    ensures SetChildren(store, x, value, defaultNs).CallStore? ==>
      WellFormedStore(SetChildren(store, x, value, defaultNs).store) &&
      SetChildren(store, x, value, defaultNs).id == x
  {
    CallFromPut(x, XmlPut(store, x, ChildQuery("*", None), value, defaultNs))
  }

  // §13.4.4.32
  function ReplaceCall(store: seq<Slot>, x: Id, key: XMLPropertyKey, value: HValue): CallOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, value)
    ensures ReplaceCall(store, x, key, value).CallStore? ==>
      WellFormedStore(ReplaceCall(store, x, key, value).store) &&
      ReplaceCall(store, x, key, value).id == x
  {
    if store[x].kind != Element then CallStore(store, x)
    else
      var prepared := PrepareContent(store, value);
      var store1 := prepared.0;
      var c := prepared.1;
      assert store1[x].kind == Element;
      match key
      case NumericKey(i) => CallFromReplace(x, XmlReplace(store1, x, i, c, 2))
      case AttrQuery(_, _) => CallStore(store1, x)
      case ChildQuery(localName, uri) =>
        var found := FirstHit(store1, x, 0, localName, uri, false);
        match found
        case None => CallStore(store1, x)
        case Some(keep) =>
          var cleared := DropHitsExcept(store1, x, |store1[x].childIds|, keep, localName, uri, false);
          var again := FirstHit(cleared, x, 0, localName, uri, false);
          match again
          case None => CallStore(cleared, x)
          case Some(i) => CallFromReplace(x, XmlReplace(cleared, x, i, c, 2))
  }

  // §11.6.1 assignment when the base is XML and the name is a key.
  function AssignXml(
    store: seq<Slot>, x: Id, key: XMLPropertyKey, v: HValue, defaultNs: string
  ): PutOutcome
    requires WellFormedStore(store) && x < |store|
    requires ValueInStore(store, v)
    ensures AssignXml(store, x, key, v, defaultNs) == XmlPut(store, x, key, v, defaultNs)
  {
    XmlPut(store, x, key, v, defaultNs)
  }

  // §11.3.1 delete when the base is XML. A bare XMLList value throws
  // TypeError; a reference whose base is an XMLList is ListDelete.
  function DeleteXmlRef(store: seq<Slot>, x: Id, key: XMLPropertyKey): DeleteOutcome
    requires WellFormedStore(store) && x < |store|
    ensures DeleteXmlRef(store, x, key) == XmlDelete(store, x, key)
  {
    XmlDelete(store, x, key)
  }

  // -------------------------------------------------------------------------
  // §9.2.1 list [[Append]], [[Delete]], [[ResolveValue]], and [[Put]].
  //
  // [[Append]] of an XMLList copies [[TargetObject]] and [[TargetProperty]].
  // Step 3.d returns after that copy when the list is empty. Step 3.f is
  // blank in the 2nd Edition and is not given a meaning here. An XML value
  // is stored as the new item and does not copy the target.
  //
  // Reading: list [[Put]] step 2.a calls [[ResolveValue]] on [[TargetObject]].
  // Step 2.c.i collapses a one-item XMLList to that item before creating y.
  // Step 2.c.iv creates an attribute when the name is an NCName and [[Get]]
  // is empty. "*" is not an NCName, so @* does not allocate an attribute.
  // Step 2.c.v creates a text node when the property is null or "*".
  // Step 2.c.viii.2 does not copy a name onto a text node. A text node
  // created for a list item whose parent is null has parent null. The list
  // is not an XML parent.
  // [[ResolveValue]] with fuel 0 returns null. Callers pass a fuel greater
  // than the target-list nesting.
  // -------------------------------------------------------------------------

  ghost predicate ItemsInStore(store: seq<Slot>, items: seq<Id>) {
    forall k: nat | k < |items| :: items[k] < |store|
  }

  ghost predicate TargetGrounded(store: seq<Slot>, target: HTarget)
    decreases target
  {
    match target
    case TargetNone => true
    case TargetXml(id) => id < |store|
    case TargetList(inner) => ListGrounded(store, inner)
  }

  ghost predicate ListGrounded(store: seq<Slot>, list: HList)
    decreases list
  {
    ItemsInStore(store, list.items) && TargetGrounded(store, list.target)
  }

  lemma ItemsSurvive(small: seq<Slot>, large: seq<Slot>, items: seq<Id>)
    requires |small| <= |large|
    requires ItemsInStore(small, items)
    ensures ItemsInStore(large, items)
  {
  }

  lemma ValueSurvives(small: seq<Slot>, large: seq<Slot>, v: HValue)
    requires |small| <= |large|
    requires ValueInStore(small, v)
    ensures ValueInStore(large, v)
  {
  }

  lemma UpdateItemInStore(store: seq<Slot>, items: seq<Id>, i: nat, id: Id)
    requires ItemsInStore(store, items)
    requires i < |items|
    requires id < |store|
    ensures ItemsInStore(store, items[i := id])
  {
  }

  lemma AppendedInStore(store: seq<Slot>, items: seq<Id>, id: Id)
    requires ItemsInStore(store, items)
    requires id < |store|
    ensures ItemsInStore(store, items + [id])
  {
    forall k: nat | k < |items + [id]|
      ensures (items + [id])[k] < |store|
    {
      if k < |items| {
        assert (items + [id])[k] == items[k];
      } else {
        assert (items + [id])[k] == id;
      }
    }
  }

  lemma SpliceInStore(store: seq<Slot>, items: seq<Id>, i: nat, extra: seq<Id>)
    requires i < |items|
    requires ItemsInStore(store, items)
    requires ItemsInStore(store, extra)
    ensures ItemsInStore(store, SpliceItems(items, i, extra))
  {
    var result := SpliceItems(items, i, extra);
    forall k: nat | k < |result|
      ensures result[k] < |store|
    {
      if k < i {
        assert result[k] == items[k];
      } else if k < i + |extra| {
        assert result[k] == extra[k - i];
      } else {
        var src := k - |extra| + 1;
        assert i + 1 <= src < |items|;
        assert result[k] == items[src];
      }
    }
  }

  lemma TakeInStore(store: seq<Slot>, ids: seq<Id>, start: nat, n: nat)
    requires forall k: nat | k < |ids| :: ids[k] < |store|
    ensures ItemsInStore(store, TakeFrom(ids, start, n))
  {
  }

  lemma OpenList(store: seq<Slot>, list: HList)
    requires ListGrounded(store, list)
    ensures ItemsInStore(store, list.items)
    ensures TargetGrounded(store, list.target)
  {
  }

  lemma XmlTargetBounded(store: seq<Slot>, id: Id)
    requires TargetGrounded(store, TargetXml(id))
    ensures id < |store|
  {
  }

  lemma InnerGrounded(store: seq<Slot>, inner: HList)
    requires TargetGrounded(store, TargetList(inner))
    ensures ListGrounded(store, inner)
  {
  }

  lemma CloseTargetList(store: seq<Slot>, inner: HList)
    requires ListGrounded(store, inner)
    ensures TargetGrounded(store, TargetList(inner))
  {
  }

  lemma CloseTargetXml(store: seq<Slot>, id: Id)
    requires id < |store|
    ensures TargetGrounded(store, TargetXml(id))
  {
  }

  lemma CloseTargetNone(store: seq<Slot>)
    ensures TargetGrounded(store, TargetNone)
  {
  }

  lemma Reground(store: seq<Slot>, items: seq<Id>, target: HTarget, prop: HProp)
    requires ItemsInStore(store, items)
    requires TargetGrounded(store, target)
    ensures ListGrounded(store, HList(items, target, prop))
  {
  }

  lemma TargetSurvives(small: seq<Slot>, large: seq<Slot>, target: HTarget)
    requires |small| <= |large|
    requires TargetGrounded(small, target)
    ensures TargetGrounded(large, target)
    decreases target
  {
    match target
    case TargetNone =>
    case TargetXml(_) =>
    case TargetList(inner) =>
      ListSurvives(small, large, inner);
  }

  lemma ListSurvives(small: seq<Slot>, large: seq<Slot>, list: HList)
    requires |small| <= |large|
    requires ListGrounded(small, list)
    ensures ListGrounded(large, list)
    decreases list
  {
    OpenList(small, list);
    ItemsSurvive(small, large, list.items);
    TargetSurvives(small, large, list.target);
    Reground(large, list.items, list.target, list.prop);
  }

  lemma GroundHeapGet(store: seq<Slot>, id: Id, key: XMLPropertyKey)
    requires WellFormedStore(store) && id < |store|
    ensures ListGrounded(store, HeapGet(store, id, key))
  {
    var got := HeapGet(store, id, key);
    HeapListed(store, id, key);
    if key.NumericKey? {
      assert got.target.TargetNone?;
      CloseTargetNone(store);
    } else {
      assert got.target == TargetXml(id);
      CloseTargetXml(store, id);
    }
    Reground(store, got.items, got.target, got.prop);
  }

  lemma GroundListGet(store: seq<Slot>, list: HList, key: XMLPropertyKey)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    ensures ListGrounded(store, ListGet(store, list, key))
  {
    var got := ListGet(store, list, key);
    OpenList(store, list);
    GotListed(store, list, key);
    if key.NumericKey? {
      assert got.target.TargetNone?;
      CloseTargetNone(store);
    } else {
      assert got.target == TargetList(list);
      CloseTargetList(store, list);
    }
    Reground(store, got.items, got.target, got.prop);
  }

  lemma AppendXmlGrounded(store: seq<Slot>, list: HList, id: Id)
    requires ListGrounded(store, list)
    requires id < |store|
    ensures ListGrounded(store, ListAppend(list, VXml(id)))
  {
    OpenList(store, list);
    AppendedInStore(store, list.items, id);
    var list2 := ListAppend(list, VXml(id));
    assert list2.items == list.items + [id];
    assert list2.target == list.target && list2.prop == list.prop;
    Reground(store, list2.items, list2.target, list2.prop);
  }

  predicate ResolveBlocked(prop: HProp) {
    match prop
    case PropNone => true
    case PropKey(key) =>
      match key
      case NumericKey(_) => true
      case AttrQuery(_, _) => true
      case ChildQuery(localName, _) => localName == "*"
  }

  // §9.2.1.6. V is XML or XMLList.
  function ListAppend(list: HList, v: HValue): HList
    requires v.VXml? || v.VList?
    ensures v.VXml? ==>
      |ListAppend(list, v).items| == |list.items| + 1 &&
      ListAppend(list, v).items == list.items + [v.id] &&
      ListAppend(list, v).target == list.target &&
      ListAppend(list, v).prop == list.prop
    ensures v.VList? ==>
      ListAppend(list, v).target == v.list.target &&
      ListAppend(list, v).prop == v.list.prop
    ensures v.VList? && |v.list.items| == 0 ==> ListAppend(list, v).items == list.items
    ensures v.VList? && |v.list.items| > 0 ==>
      ListAppend(list, v).items == list.items + v.list.items
  {
    match v
    case VString(_) => list
    case VXml(id) => HList(list.items + [id], list.target, list.prop)
    case VList(other) =>
      if |other.items| == 0 then HList(list.items, other.target, other.prop)
      else HList(list.items + other.items, other.target, other.prop)
  }

  function DropItem(items: seq<Id>, i: nat): seq<Id>
    requires i < |items|
    ensures |DropItem(items, i)| == |items| - 1
    ensures forall k: nat | k < i :: DropItem(items, i)[k] == items[k]
    ensures forall k: nat | i <= k < |DropItem(items, i)| ::
      DropItem(items, i)[k] == items[k + 1]
  {
    items[..i] + items[i + 1..]
  }

  function SpliceItems(items: seq<Id>, i: nat, extra: seq<Id>): seq<Id>
    requires i < |items|
    ensures |SpliceItems(items, i, extra)| == |items| - 1 + |extra|
    ensures forall k: nat | k < i :: SpliceItems(items, i, extra)[k] == items[k]
    ensures forall k: nat | k < |extra| :: SpliceItems(items, i, extra)[i + k] == extra[k]
    ensures forall k: nat | i + 1 <= k < |items| ::
      SpliceItems(items, i, extra)[k + |extra| - 1] == items[k]
  {
    var left := items[..i];
    var right := items[i + 1..];
    var result := left + extra + right;
    forall k: nat | k < i
      ensures result[k] == items[k]
    {
      assert k < |left|;
      assert result[k] == left[k];
      assert left[k] == items[k];
    }
    forall k: nat | k < |extra|
      ensures result[i + k] == extra[k]
    {
      assert result[i + k] == extra[k];
    }
    forall k: nat | i + 1 <= k < |items|
      ensures result[k + |extra| - 1] == items[k]
    {
      assert k - (i + 1) < |right|;
      assert right[k - (i + 1)] == items[k];
      assert result[|left| + |extra| + (k - (i + 1))] == right[k - (i + 1)];
      assert |left| == i;
      assert i + |extra| + (k - (i + 1)) == k + |extra| - 1;
    }
    result
  }

  function TakeFrom(ids: seq<Id>, start: nat, n: nat): seq<Id>
    ensures |TakeFrom(ids, start, n)| <= n
    ensures forall k: nat | k < |TakeFrom(ids, start, n)| ::
      start + k < |ids| && TakeFrom(ids, start, n)[k] == ids[start + k]
  {
    if n == 0 || start >= |ids| then []
    else if start + n <= |ids| then
      var result := ids[start .. start + n];
      assert |result| == n;
      forall k: nat | k < |result|
        ensures result[k] == ids[start + k]
      {
        assert result[k] == ids[start + k];
      }
      result
    else
      var result := ids[start..];
      assert |result| == |ids| - start < n;
      forall k: nat | k < |result|
        ensures start + k < |ids| && result[k] == ids[start + k]
      {
        assert result[k] == ids[start + k];
      }
      result
  }

  function DetachListed(store: seq<Slot>, id: Id): seq<Slot>
    requires WellFormedStore(store) && id < |store|
    ensures WellFormedStore(DetachListed(store, id))
    ensures |DetachListed(store, id)| == |store|
  {
    if store[id].parent.None? then store
    else if store[id].kind == Attribute then
      assert ShapeOk(store[id]);
      assert store[id].name.Some?;
      var p := store[id].parent.value;
      var q := store[id].name.value;
      var outcome := XmlDelete(store, p, AttrQuery(q.localName, q.uri));
      match outcome
      case DeleteStore(s) => s
      case DeleteTypeError => store
    else
      var p := store[id].parent.value;
      var found := IndexOf(store[p].childIds, id);
      match found
      case None => store
      case Some(j) =>
        var outcome := XmlDeleteByIndex(store, p, j);
        outcome.store
  }

  function DeleteEach(store: seq<Slot>, items: seq<Id>, key: XMLPropertyKey): seq<Slot>
    requires WellFormedStore(store)
    requires ItemsInStore(store, items)
    requires !key.NumericKey?
    ensures WellFormedStore(DeleteEach(store, items, key))
    ensures |DeleteEach(store, items, key)| == |store|
    decreases |items|
  {
    if |items| == 0 then store
    else if store[items[0]].kind != Element then DeleteEach(store, items[1..], key)
    else
      var outcome := XmlDelete(store, items[0], key);
      match outcome
      case DeleteStore(s) =>
        assert |s| == |store|;
        forall k: nat | k < |items[1..]|
          ensures items[1..][k] < |s|
        {
          assert items[1..][k] == items[k + 1];
        }
        DeleteEach(s, items[1..], key)
      case DeleteTypeError => store
  }

  // §9.2.1.3
  function ListDelete(store: seq<Slot>, list: HList, key: XMLPropertyKey): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ItemsInStore(store, list.items)
    ensures WellFormedStore(ListDelete(store, list, key).0)
    ensures |ListDelete(store, list, key).0| == |store|
  {
    match key
    case NumericKey(i) =>
      if i >= |list.items| then (store, list)
      else
        var id := list.items[i];
        var store1 := DetachListed(store, id);
        (store1, list.(items := DropItem(list.items, i)))
    case AttrQuery(_, _) => (DeleteEach(store, list.items, key), list)
    case ChildQuery(_, _) => (DeleteEach(store, list.items, key), list)
  }

  // §11.3.1 when the reference's base is an XMLList.
  function DeleteListRef(store: seq<Slot>, list: HList, key: XMLPropertyKey): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ItemsInStore(store, list.items)
    ensures DeleteListRef(store, list, key) == ListDelete(store, list, key)
  {
    ListDelete(store, list, key)
  }

  // §9.1.1.10. XML [[ResolveValue]] returns this object.
  function XmlResolve(store: seq<Slot>, id: Id): ResolveOutcome
    requires WellFormedStore(store) && id < |store|
    ensures XmlResolve(store, id) == ResolvedXml(store, id)
  {
    ResolvedXml(store, id)
  }

  function StringForPut(store: seq<Slot>, v: HValue): Option<string>
    requires WellFormedStore(store)
    requires ValueInStore(store, v)
  {
    match v
    case VString(text) => Some(text)
    case VXml(id) =>
      if (store[id].kind == Text) || (store[id].kind == Attribute) then
        Some(HeapToString(store, id))
      else None
    case VList(_) => None
  }

  function PackList(store: seq<Slot>, list: HList): ResolveOutcome
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    ensures var r := PackList(store, list);
      r.ResolvedList? && r.store == store && r.list == list &&
      WellFormedStore(r.store) && ListGrounded(r.store, r.list)
  {
    ResolvedList(store, list)
  }

  lemma HeapListed(store: seq<Slot>, id: Id, key: XMLPropertyKey)
    requires WellFormedStore(store) && id < |store|
    ensures ItemsInStore(store, HeapGet(store, id, key).items)
  {
  }

  lemma GotListed(store: seq<Slot>, list: HList, key: XMLPropertyKey)
    requires WellFormedStore(store)
    requires ItemsInStore(store, list.items)
    ensures ItemsInStore(store, ListGet(store, list, key).items)
  {
  }

  function ListResolve(
    store: seq<Slot>, list: HList, defaultNs: string, fuel: nat
  ): ResolveOutcome
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    ensures var r := ListResolve(store, list, defaultNs, fuel);
      WellFormedStore(r.store) && |store| <= |r.store| &&
      (r.ResolvedList? ==> ListGrounded(r.store, r.list)) &&
      (r.ResolvedXml? ==> r.id < |r.store|)
    decreases fuel, 0
  {
    if |list.items| > 0 then PackList(store, list)
    else if (fuel == 0) || list.target.TargetNone? || ResolveBlocked(list.prop) then
      ResolveNull(store)
    else
      match list.target
      case TargetNone => ResolveNull(store)
      case TargetXml(id) =>
        assert list.prop.PropKey?;
        OpenList(store, list);
        assert list.target == TargetXml(id);
        XmlTargetBounded(store, id);
        var got := HeapGet(store, id, list.prop.key);
        if |got.items| > 0 then
          GroundHeapGet(store, id, list.prop.key);
          PackList(store, got)
        else if fuel == 0 then ResolveNull(store)
        else
          var put := XmlPut(store, id, list.prop.key, VString(""), defaultNs);
          (match put
          case PutStore(s) =>
            assert |store| <= |s| && id < |s|;
            GroundHeapGet(s, id, list.prop.key);
            PackList(s, HeapGet(s, id, list.prop.key))
          case PutTypeError => ResolveNull(store)
          case PutAncestorError => ResolveNull(store))
      case TargetList(inner) =>
        OpenList(store, list);
        assert list.target == TargetList(inner);
        InnerGrounded(store, inner);
        var base := ListResolve(store, inner, defaultNs, fuel - 1);
        assert |store| <= |base.store|;
        match base
        case ResolveNull(s) => ResolveNull(s)
        case ResolvedXml(s, id) =>
          assert list.prop.PropKey?;
          assert id < |s|;
          var got := HeapGet(s, id, list.prop.key);
          if |got.items| > 0 then
            GroundHeapGet(s, id, list.prop.key);
            PackList(s, got)
          else
            var put := XmlPut(s, id, list.prop.key, VString(""), defaultNs);
            (match put
            case PutStore(s2) =>
              assert |s| <= |s2| && |store| <= |s2| && id < |s2|;
              GroundHeapGet(s2, id, list.prop.key);
              PackList(s2, HeapGet(s2, id, list.prop.key))
            case PutTypeError => ResolveNull(s)
            case PutAncestorError => ResolveNull(s))
        case ResolvedList(s, gotBase) =>
          assert list.prop.PropKey?;
          assert ListGrounded(s, gotBase);
          GroundListGet(s, gotBase, list.prop.key);
          var got := ListGet(s, gotBase, list.prop.key);
          if (|got.items| == 0) && (|gotBase.items| > 1) then ResolveNull(s)
          else if |got.items| > 0 then PackList(s, got)
          else if fuel == 0 then ResolveNull(s)
          else
            var edited := ListPut(s, gotBase, list.prop.key, VString(""), defaultNs, fuel - 1);
            var s2 := edited.0;
            var base2 := edited.1;
            assert |s| <= |s2| && |store| <= |s2|;
            assert ListGrounded(s2, base2);
            GroundListGet(s2, base2, list.prop.key);
            PackList(s2, ListGet(s2, base2, list.prop.key))
  }

  function Keep(before: seq<Slot>, store: seq<Slot>, list: HList): (seq<Slot>, HList)
    requires |before| <= |store|
    requires WellFormedStore(store)
    requires ListGrounded(before, list)
    ensures Keep(before, store, list).0 == store
    ensures Keep(before, store, list).1 == list
    ensures WellFormedStore(Keep(before, store, list).0)
    ensures |before| <= |Keep(before, store, list).0|
    ensures ListGrounded(Keep(before, store, list).0, Keep(before, store, list).1)
  {
    ListSurvives(before, store, list);
    (store, list)
  }

  function WithItems(
    before: seq<Slot>, store: seq<Slot>, list: HList, items: seq<Id>
  ): (seq<Slot>, HList)
    requires |before| <= |store|
    requires WellFormedStore(store)
    requires ListGrounded(before, list)
    requires ItemsInStore(store, items)
    ensures var r := WithItems(before, store, list, items);
      r.0 == store && r.1 == HList(items, list.target, list.prop) &&
      WellFormedStore(r.0) && |before| <= |r.0| && ListGrounded(r.0, r.1)
  {
    OpenList(before, list);
    TargetSurvives(before, store, list.target);
    Reground(store, items, list.target, list.prop);
    (store, HList(items, list.target, list.prop))
  }

  function WriteAt(
    store: seq<Slot>, list: HList, i: nat, v: HValue, defaultNs: string
  ): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    requires i < |list.items|
    requires ValueInStore(store, v)
    ensures var r := WriteAt(store, list, i, v, defaultNs);
      WellFormedStore(r.0) && |store| <= |r.0| && ListGrounded(r.0, r.1)
  {
    OpenList(store, list);
    var id := list.items[i];
    var asString := StringForPut(store, v);
    var value := if asString.Some? then VString(asString.value) else v;
    if store[id].kind == Attribute then
      if store[id].parent.None? || store[id].name.None? then (store, list)
      else
        var p := store[id].parent.value;
        var q := store[id].name.value;
        var put := XmlPut(store, p, AttrQuery(q.localName, q.uri), value, defaultNs);
        match put
        case PutStore(s) =>
          assert |store| <= |s| && p < |s|;
          var got := HeapGet(s, p, AttrQuery(q.localName, q.uri));
          if |got.items| == 0 then Keep(store, s, list)
          else
            HeapListed(s, p, AttrQuery(q.localName, q.uri));
            var nid := got.items[0];
            assert nid < |s|;
            ItemsSurvive(store, s, list.items);
            UpdateItemInStore(s, list.items, i, nid);
            var items' := list.items[i := nid];
            WithItems(store, s, list, items')
        case PutTypeError => (store, list)
        case PutAncestorError => (store, list)
    else if value.VList? then
      var parent := store[id].parent;
      match parent
      case None =>
        assert ItemsInStore(store, value.list.items);
        SpliceInStore(store, list.items, i, value.list.items);
        WithItems(store, store, list, SpliceItems(list.items, i, value.list.items))
      case Some(p) =>
        var found := IndexOf(store[p].childIds, id);
        match found
        case None =>
          assert ItemsInStore(store, value.list.items);
          SpliceInStore(store, list.items, i, value.list.items);
          WithItems(store, store, list, SpliceItems(list.items, i, value.list.items))
        case Some(q) =>
          var replaced := XmlReplace(store, p, q, value, 2);
          match replaced
          case ReplaceStore(s) =>
            assert |store| <= |s| && p < |s|;
            assert KidsOk(s, p);
            forall k: nat | k < |s[p].childIds|
              ensures s[p].childIds[k] < |s|
            {
            }
            var placed := TakeFrom(s[p].childIds, q, |value.list.items|);
            TakeInStore(s, s[p].childIds, q, |value.list.items|);
            ItemsSurvive(store, s, list.items);
            SpliceInStore(s, list.items, i, placed);
            WithItems(store, s, list, SpliceItems(list.items, i, placed))
          case ReplaceTypeError => (store, list)
          case ReplaceAncestorError => (store, list)
    else if store[id].parent.Some? then
      var p := store[id].parent.value;
      var found := IndexOf(store[p].childIds, id);
      match found
      case None => (store, list)
      case Some(q) =>
        var replaced := XmlReplace(store, p, q, value, 2);
        match replaced
        case ReplaceStore(s) =>
          assert |store| <= |s| && p < |s|;
          if q < |s[p].childIds| then
            assert KidsOk(s, p);
            var nid := s[p].childIds[q];
            assert nid < |s|;
            ItemsSurvive(store, s, list.items);
            UpdateItemInStore(s, list.items, i, nid);
            var items' := list.items[i := nid];
            WithItems(store, s, list, items')
          else Keep(store, s, list)
        case ReplaceTypeError => (store, list)
        case ReplaceAncestorError => (store, list)
    else if asString.Some? then
      var created := AddText(store, asString.value);
      var s1 := created.0;
      var tid := created.1;
      assert tid == |store| && tid < |s1|;
      ItemsSurvive(store, s1, list.items);
      UpdateItemInStore(s1, list.items, i, tid);
      var items' := list.items[i := tid];
      WithItems(store, s1, list, items')
    else if value.VXml? then
      assert value.id < |store|;
      UpdateItemInStore(store, list.items, i, value.id);
      WithItems(store, store, list, list.items[i := value.id])
    else
      var put := XmlPut(store, id, ChildQuery("*", None), value, defaultNs);
      match put
      case PutStore(s) =>
        assert |store| <= |s|;
        Keep(store, s, list)
      case PutTypeError => (store, list)
      case PutAncestorError => (store, list)
  }

  function InsertFresh(store: seq<Slot>, parent: Id, index: nat, child: Id): seq<Slot>
    requires WellFormedStore(store)
    requires parent < |store| && child < |store|
    requires store[parent].kind == Element
    requires store[child].parent.None?
    requires store[child].kind != Attribute
    requires !IsSelfOrAncestor(store, child, parent)
    requires index <= |store[parent].childIds|
    ensures var r := InsertFresh(store, parent, index, child);
      WellFormedStore(r) && |store| <= |r| && parent < |r| && child < |r|
  {
    var inserted := XmlInsert(store, parent, index, VXml(child), 2);
    match inserted
    case InsertStore(s) =>
      assert |store| <= |s| && parent < |s| && child < |s|;
      s
    case InsertTypeError => store
    case InsertAncestorError => store
  }

  // §9.2.1.2 step 2.c.viii. The while loop stops on x[i-1] or on the last
  // child. Insert is at that index plus one. A missing predecessor appends.
  // When the host has no children and the list is not empty, the printed
  // loop leaves j at 0 and [[Insert]]("1") returns without linking. This
  // function appends.
  function ChildPos(store: seq<Slot>, host: Id, items: seq<Id>): nat
    requires WellFormedStore(store) && host < |store| && store[host].kind == Element
    requires ItemsInStore(store, items)
    ensures ChildPos(store, host, items) <= |store[host].childIds|
  {
    if |items| == 0 then |store[host].childIds|
    else
      var prev := items[|items| - 1];
      var found := IndexOf(store[host].childIds, prev);
      if found.None? then |store[host].childIds|
      else
        assert found.value < |store[host].childIds|;
        found.value + 1
  }

  function FinishChild(
    store: seq<Slot>, list: HList, host: Id, y: Id, v: HValue, defaultNs: string
  ): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    requires ValueInStore(store, v)
    requires host < |store| && y < |store|
    requires store[host].kind == Element
    requires store[y].parent.None?
    requires store[y].kind != Attribute
    requires !IsSelfOrAncestor(store, y, host)
    ensures var r := FinishChild(store, list, host, y, v, defaultNs);
      WellFormedStore(r.0) && |store| <= |r.0| && ListGrounded(r.0, r.1)
  {
    OpenList(store, list);
    var pos := ChildPos(store, host, list.items);
    var s2 := InsertFresh(store, host, pos, y);
    assert |store| <= |s2| && y < |s2|;
    ListSurvives(store, s2, list);
    AppendXmlGrounded(s2, list, y);
    var list2 := ListAppend(list, VXml(y));
    assert list2.items == list.items + [y];
    assert |list2.items| == |list.items| + 1;
    ValueSurvives(store, s2, v);
    WriteAt(s2, list2, |list.items|, v, defaultNs)
  }

  function CreateForIndex(
    store: seq<Slot>, list: HList, host: Id, v: HValue, defaultNs: string
  ): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    requires host < |store| && store[host].kind == Element
    requires list.prop.PropKey?
    requires list.prop.key.ChildQuery?
    requires list.prop.key.localName != "*"
    requires ValueInStore(store, v)
    ensures var r := CreateForIndex(store, list, host, v, defaultNs);
      WellFormedStore(r.0) && |store| <= |r.0| && ListGrounded(r.0, r.1)
  {
    var key := list.prop.key;
    var created := AddElement(store, key.uri, key.localName);
    var s1 := created.0;
    var y := created.1;
    assert y == |store| && s1[y].parent.None? && s1[y].kind == Element;
    forall j: nat | j < |store|
      ensures s1[j] == store[j]
    {
    }
    assert s1[host].kind == Element;
    assert y < |s1|;
    PrefixClosed(store, s1);
    FreshNotAncestor(s1, |store|, y, host);
    ListSurvives(store, s1, list);
    ValueSurvives(store, s1, v);
    FinishChild(s1, list, host, y, v, defaultNs)
  }

  // §9.2.1.2 step 2.c.v. [[Name]] stays null.
  function TextForIndex(
    store: seq<Slot>, list: HList, host: Id, v: HValue, defaultNs: string
  ): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    requires host < |store| && store[host].kind == Element
    requires ValueInStore(store, v)
    ensures var r := TextForIndex(store, list, host, v, defaultNs);
      WellFormedStore(r.0) && |store| <= |r.0| && ListGrounded(r.0, r.1)
  {
    var created := AddText(store, "");
    var s1 := created.0;
    var y := created.1;
    assert y == |store| && s1[y].parent.None? && s1[y].kind == Text;
    forall j: nat | j < |store|
      ensures s1[j] == store[j]
    {
    }
    assert s1[host].kind == Element;
    assert y < |s1|;
    PrefixClosed(store, s1);
    FreshNotAncestor(s1, |store|, y, host);
    ListSurvives(store, s1, list);
    ValueSurvives(store, s1, v);
    FinishChild(s1, list, host, y, v, defaultNs)
  }

  // §9.2.1.2 step 2.c.iv. An existing attribute returns the list unchanged.
  // A local name that is not an NCName, including "*", does not allocate one:
  // [[Put]] step 6.a would leave [[Get]] empty.
  function AttributeForIndex(
    store: seq<Slot>, list: HList, host: Id, v: HValue, defaultNs: string
  ): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    requires host < |store| && store[host].kind == Element
    requires list.prop.PropKey?
    requires list.prop.key.AttrQuery?
    requires ValueInStore(store, v)
    ensures var r := AttributeForIndex(store, list, host, v, defaultNs);
      WellFormedStore(r.0) && |store| <= |r.0| && ListGrounded(r.0, r.1)
  {
    var key := list.prop.key;
    if !IsXmlName(key.localName) then (store, list)
    else
      var existing := HeapGet(store, host, AttrQuery(key.localName, key.uri));
      if |existing.items| > 0 then (store, list)
      else
        var created := AddAttribute(store, key.uri, key.localName, "");
        var s1 := created.0;
        var y := created.1;
        assert y == |store| && s1[y].parent.None? && s1[y].kind == Attribute;
        forall j: nat | j < |store|
          ensures s1[j] == store[j]
        {
        }
        assert s1[host].kind == Element;
        assert y < |s1|;
        PrefixClosed(store, s1);
        FreshNotAncestor(s1, |store|, y, host);
        var s2 := Attach(s1, host, |s1[host].attributeIds|, y, true);
        assert |s2| == |s1| && y < |s2|;
        assert s2[y].parent == Some(host) && s2[y].kind == Attribute;
        ListSurvives(store, s2, list);
        AppendXmlGrounded(s2, list, y);
        var list2 := ListAppend(list, VXml(y));
        assert list2.items == list.items + [y];
        assert |list2.items| == |list.items| + 1;
        ValueSurvives(store, s2, v);
        WriteAt(s2, list2, |list.items|, v, defaultNs)
  }

  function ExtendHost(
    store: seq<Slot>, list: HList, host: Id, v: HValue, defaultNs: string
  ): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    requires ValueInStore(store, v)
    requires host < |store|
    ensures var r := ExtendHost(store, list, host, v, defaultNs);
      WellFormedStore(r.0) && |store| <= |r.0| && ListGrounded(r.0, r.1)
  {
    if store[host].kind != Element then (store, list)
    else if list.prop.PropKey? && list.prop.key.AttrQuery? then
      AttributeForIndex(store, list, host, v, defaultNs)
    else if list.prop.PropKey? && list.prop.key.ChildQuery? && list.prop.key.localName != "*" then
      CreateForIndex(store, list, host, v, defaultNs)
    else
      TextForIndex(store, list, host, v, defaultNs)
  }

  // §9.2.1.2 step 2.a. r is [[ResolveValue]] of [[TargetObject]].
  function ResolveTarget(
    store: seq<Slot>, list: HList, defaultNs: string, fuel: nat
  ): ResolveOutcome
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    ensures var r := ResolveTarget(store, list, defaultNs, fuel);
      WellFormedStore(r.store) && |store| <= |r.store| &&
      (r.ResolvedList? ==> ListGrounded(r.store, r.list)) &&
      (r.ResolvedXml? ==> r.id < |r.store|)
    decreases fuel, 0
  {
    if list.target.TargetNone? || fuel == 0 then ResolveNull(store)
    else
      match list.target
      case TargetNone => ResolveNull(store)
      case TargetXml(id) =>
        OpenList(store, list);
        assert list.target == TargetXml(id);
        XmlTargetBounded(store, id);
        ResolvedXml(store, id)
      case TargetList(inner) =>
        OpenList(store, list);
        assert list.target == TargetList(inner);
        InnerGrounded(store, inner);
        ListResolve(store, inner, defaultNs, fuel - 1)
  }

  function ListPut(
    store: seq<Slot>, list: HList, key: XMLPropertyKey, v: HValue, defaultNs: string, fuel: nat
  ): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    requires ValueInStore(store, v)
    ensures var r := ListPut(store, list, key, v, defaultNs, fuel);
      WellFormedStore(r.0) && |store| <= |r.0| && ListGrounded(r.0, r.1)
    decreases fuel, 2
  {
    if fuel == 0 then
      assert ListGrounded(store, list);
      (store, list)
    else
      match key
      case NumericKey(i) =>
        if i < |list.items| then
          if list.target.TargetList? then
            var resolved := ResolveTarget(store, list, defaultNs, fuel);
            assert |store| <= |resolved.store|;
            (match resolved
            case ResolveNull(s) => Keep(store, s, list)
            case ResolvedXml(s, _) =>
              ListSurvives(store, s, list);
              ValueSurvives(store, s, v);
              WriteAt(s, list, i, v, defaultNs)
            case ResolvedList(s, _) =>
              ListSurvives(store, s, list);
              ValueSurvives(store, s, v);
              WriteAt(s, list, i, v, defaultNs))
          else WriteAt(store, list, i, v, defaultNs)
        else if list.target.TargetNone? then (store, list)
        else
          var resolved := ResolveTarget(store, list, defaultNs, fuel);
          assert |store| <= |resolved.store|;
          (match resolved
          case ResolveNull(s) => Keep(store, s, list)
          case ResolvedXml(s, id) =>
            ListSurvives(store, s, list);
            ValueSurvives(store, s, v);
            if id >= |s| then Keep(store, s, list)
            else ExtendHost(s, list, id, v, defaultNs)
          case ResolvedList(s, got) =>
            if |got.items| != 1 then Keep(store, s, list)
            else
              var id := got.items[0];
              ListSurvives(store, s, list);
              ValueSurvives(store, s, v);
              if id >= |s| then Keep(store, s, list)
              else ExtendHost(s, list, id, v, defaultNs))
      case AttrQuery(_, _) => PutOnItems(store, list, key, v, defaultNs, fuel)
      case ChildQuery(_, _) => PutOnItems(store, list, key, v, defaultNs, fuel)
  }

  function PutOnItems(
    store: seq<Slot>, list: HList, key: XMLPropertyKey, v: HValue, defaultNs: string, fuel: nat
  ): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    requires ValueInStore(store, v)
    requires !key.NumericKey?
    ensures var r := PutOnItems(store, list, key, v, defaultNs, fuel);
      WellFormedStore(r.0) && |store| <= |r.0| && ListGrounded(r.0, r.1)
    decreases fuel, 1
  {
    if |list.items| > 1 then
      assert ListGrounded(store, list);
      (store, list)
    else if |list.items| == 1 then
      var id := list.items[0];
      var put := XmlPut(store, id, key, v, defaultNs);
      match put
      case PutStore(s) =>
        assert |store| <= |s|;
        Keep(store, s, list)
      case PutTypeError => (store, list)
      case PutAncestorError => (store, list)
    else
      var resolved := ListResolve(store, list, defaultNs, fuel);
      assert |store| <= |resolved.store|;
      match resolved
      case ResolveNull(s) => Keep(store, s, list)
      case ResolvedXml(s, id) =>
        assert id < |s|;
        if |s[id].childIds| != 1 then Keep(store, s, list)
        else
          ListSurvives(store, s, list);
          ValueSurvives(store, s, v);
          AppendXmlGrounded(s, list, id);
          var list2 := ListAppend(list, VXml(id));
          assert list2.items == list.items + [id];
          var put := XmlPut(s, id, key, v, defaultNs);
          (match put
          case PutStore(s2) =>
            assert |s| <= |s2|;
            ListSurvives(s, s2, list2);
            (s2, list2)
          case PutTypeError => (s, list2)
          case PutAncestorError => (s, list2))
      case ResolvedList(s, got) =>
        if |got.items| != 1 then Keep(store, s, list)
        else
          assert ListGrounded(s, got);
          OpenList(s, got);
          var id := got.items[0];
          assert id < |s|;
          ValueSurvives(store, s, v);
          var list2 := ListAppend(list, VList(got));
          assert |list.items| == 0;
          assert list2.items == list.items + got.items;
          assert list.items + got.items == got.items;
          assert list2.items == got.items;
          assert list2.target == got.target && list2.prop == got.prop;
          assert list2 == got;
          var put := XmlPut(s, id, key, v, defaultNs);
          match put
          case PutStore(s2) =>
            assert |s| <= |s2|;
            ListSurvives(s, s2, list2);
            (s2, list2)
          case PutTypeError => (s, list2)
          case PutAncestorError => (s, list2)
  }

  // §11.6.2 assignment when the base is an XMLList. fuel 4 covers a target
  // chain of that depth. A cyclic target is not a spec value.
  function AssignList(
    store: seq<Slot>, list: HList, key: XMLPropertyKey, v: HValue, defaultNs: string
  ): (seq<Slot>, HList)
    requires WellFormedStore(store)
    requires ListGrounded(store, list)
    requires ValueInStore(store, v)
    ensures WellFormedStore(AssignList(store, list, key, v, defaultNs).0)
  {
    ListPut(store, list, key, v, defaultNs, 4)
  }
}

// §13.4.4.35 step 7.b lives beside the other heap updates. Its
// specifications are not part of E4XHeapMut: a seq<Slot> function added
// there makes the existing proofs time out.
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

}
