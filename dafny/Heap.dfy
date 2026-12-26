// Heap.dfy — ECMA-357 2nd Edition (December 2005), Phase 3
//
// Specification: references/ECMA-357_2nd_edition_december_2005.pdf
//
// [[Parent]] and object identity live here. XMLNode stays parentless.
// A slot is the XML internal properties plus parent: Option<Id> and
// childIds: seq<Id>. Id is an index into the store. Structural equality
// is not identity.
//
// depth is the number of parent steps to None. Each Some parent has a
// strictly smaller depth, so the chain reaches None and does not repeat.
// This module does not assume Acyclic. The two axioms in E4xMutations.dfy
// stay in that file. This module does not replace Xdm.dfy and uses
// E4XTypes.QName, so None and Some("") stay distinct.
//
// A value is an XML id, an XMLList, or a string. A string is ToString of
// a string. Boolean, Number, and Object are not accepted. Where step
// 12.b.i of [[Put]] calls GetDefaultNamespace(), the caller passes the
// context uri. The scope chain is not walked.
//
// [[InScopeNamespaces]] stays the per-node sequence. The walks in
// §13.4.4.17, §13.4.4.23, and §13.4.4.24 follow parent ids. The
// parent-null functions in Names.dfy stay the one-step case.

module E4XHeap {

  import opened E4XTypes
  import opened E4XNames
  import opened E4XSerialise
  import opened E4XInternal

  type Id = nat

  // -------------------------------------------------------------------------
  // Store
  // -------------------------------------------------------------------------

  datatype Slot = Slot(
    kind: NodeKind,
    name: Option<QName>,
    value: string,
    parent: Option<Id>,
    childIds: seq<Id>,
    attributeIds: seq<Id>,
    inScopeNamespaces: seq<Namespace>,
    depth: nat
  )

  datatype HProp = PropNone | PropKey(key: XMLPropertyKey)

  datatype HList = HList(items: seq<Id>, target: HTarget, prop: HProp)

  datatype HTarget = TargetNone | TargetXml(id: Id) | TargetList(list: HList)

  datatype HValue = VXml(id: Id) | VList(list: HList) | VString(text: string)

  datatype PutOutcome = PutStore(store: seq<Slot>) | PutTypeError | PutAncestorError
  datatype DeleteOutcome = DeleteStore(store: seq<Slot>) | DeleteTypeError
  datatype InsertOutcome = InsertStore(store: seq<Slot>) | InsertTypeError | InsertAncestorError
  datatype ReplaceOutcome = ReplaceStore(store: seq<Slot>) | ReplaceTypeError | ReplaceAncestorError
  // Outcome of §9.2.1.2 XMLList.[[Put]](P, V) and §11.6.2 XMLList assignment.
  // Propagates TypeError and AncestorError from underlying [[Put]] / [[Replace]]
  // calls rather than silently discarding failures.
  datatype ListPutOutcome =
    | ListPutStore(store: seq<Slot>, list: HList)
    | ListPutTypeError
    | ListPutAncestorError
  // [[ResolveValue]] of an XML object is ResolvedXml. A non-empty list is
  // ResolvedList. Step 2.a of the list method returns null; that is
  // ResolveNull, not an empty list.
  datatype ResolveOutcome =
    | ResolvedXml(store: seq<Slot>, id: Id)
    | ResolvedList(store: seq<Slot>, list: HList)
    | ResolveNull(store: seq<Slot>)
  datatype CallOutcome =
    | CallStore(store: seq<Slot>, id: Id)
    | CallUndefined(store: seq<Slot>)
    | CallTypeError
    | CallAncestorError
  datatype ParentOutcome = ParentNode(id: Id) | ParentIsNull | ParentMissing

  function EmptyStore(): seq<Slot> { [] }

  ghost predicate ShapeOk(s: Slot) {
    match s.kind
    case Element =>
      s.name.Some? && s.value == ""
    case Attribute =>
      s.name.Some? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == []
    case Text =>
      s.name.None? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == []
    case Comment =>
      s.name.None? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == []
    case ProcessingInstruction =>
      s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == []
  }

  ghost predicate ChainOk(store: seq<Slot>, id: Id)
    requires id < |store|
    decreases store[id].depth
  {
    var s := store[id];
    if s.parent.None? then s.depth == 0
    else
      s.parent.value < |store| &&
      store[s.parent.value].kind == Element &&
      s.depth == store[s.parent.value].depth + 1 &&
      ChainOk(store, s.parent.value)
  }

  ghost predicate Listed(ids: seq<Id>, id: Id) {
    exists i | 0 <= i < |ids| :: ids[i] == id
  }

  ghost predicate KidsOk(store: seq<Slot>, id: Id)
    requires id < |store|
  {
    var s := store[id];
    (forall i | 0 <= i < |s.childIds| ::
      s.childIds[i] < |store| &&
      store[s.childIds[i]].kind != Attribute &&
      store[s.childIds[i]].parent == Some(id) &&
      store[s.childIds[i]].depth == s.depth + 1) &&
    (forall i | 0 <= i < |s.attributeIds| ::
      s.attributeIds[i] < |store| &&
      store[s.attributeIds[i]].kind == Attribute &&
      store[s.attributeIds[i]].parent == Some(id) &&
      store[s.attributeIds[i]].depth == s.depth + 1) &&
    (forall i, j | 0 <= i < j < |s.childIds| :: s.childIds[i] != s.childIds[j]) &&
    (forall i, j | 0 <= i < j < |s.attributeIds| :: s.attributeIds[i] != s.attributeIds[j]) &&
    (s.kind != Element ==> s.childIds == [] && s.attributeIds == [])
  }

  // If B's parent is A, B is in A's childIds or attributeIds.
  ghost predicate ParentListed(store: seq<Slot>, id: Id)
    requires id < |store|
  {
    var s := store[id];
    s.parent.None? || (
      s.parent.value < |store| &&
      (Listed(store[s.parent.value].childIds, id) ||
       Listed(store[s.parent.value].attributeIds, id)))
  }

  ghost predicate WellFormedStore(store: seq<Slot>) {
    forall id: nat | id < |store| ::
      ShapeOk(store[id]) &&
      ChainOk(store, id) &&
      KidsOk(store, id) &&
      ParentListed(store, id)
  }

  lemma ChainOkAppend(store: seq<Slot>, extra: Slot, j: nat)
    requires WellFormedStore(store)
    requires j < |store|
    ensures ChainOk(store + [extra], j)
    decreases store[j].depth
  {
    var store' := store + [extra];
    assert store'[j] == store[j];
    if store[j].parent.Some? {
      var p := store[j].parent.value;
      assert p < |store| && store'[p] == store[p];
      ChainOkAppend(store, extra, p);
    }
  }

  lemma FrameAppend(store: seq<Slot>, extra: Slot, j: nat)
    requires WellFormedStore(store)
    requires j < |store|
    ensures var store' := store + [extra];
      ShapeOk(store'[j]) && ChainOk(store', j) &&
      KidsOk(store', j) && ParentListed(store', j)
  {
    var store' := store + [extra];
    ChainOkAppend(store, extra, j);
    assert store'[j] == store[j];
    forall i | 0 <= i < |store[j].childIds|
      ensures store[j].childIds[i] < |store|
      ensures store'[store[j].childIds[i]] == store[store[j].childIds[i]]
    {
      var c := store[j].childIds[i];
      assert c < |store|;
    }
    forall i | 0 <= i < |store[j].attributeIds|
      ensures store[j].attributeIds[i] < |store|
      ensures store'[store[j].attributeIds[i]] == store[store[j].attributeIds[i]]
    {
      var a := store[j].attributeIds[i];
      assert a < |store|;
    }
  }

  function IndexOf(ids: seq<Id>, id: Id): Option<nat>
    ensures IndexOf(ids, id).Some? ==>
      IndexOf(ids, id).value < |ids| && ids[IndexOf(ids, id).value] == id
    decreases |ids|
  {
    if |ids| == 0 then None
    else if ids[0] == id then Some(0)
    else
      var tail := IndexOf(ids[1..], id);
      if tail.None? then None else Some(tail.value + 1)
  }

  lemma IndexFound(ids: seq<Id>, id: Id, j: nat)
    requires j < |ids| && ids[j] == id
    ensures IndexOf(ids, id).Some? && IndexOf(ids, id).value <= j
    decreases j
  {
    if j == 0 {
      assert ids[0] == id;
    } else if ids[0] == id {
    } else {
      IndexFound(ids[1..], id, j - 1);
    }
  }

  // Walk from node up. True when anc is node or a parent of node.
  predicate IsSelfOrAncestor(store: seq<Slot>, anc: Id, node: Id)
    requires WellFormedStore(store)
    requires anc < |store| && node < |store|
    decreases store[node].depth
  {
    node == anc || (
      store[node].parent.Some? &&
      IsSelfOrAncestor(store, anc, store[node].parent.value))
  }

  function MaxDepth(store: seq<Slot>): nat
    decreases |store|
  {
    if |store| == 0 then 0
    else
      var m := MaxDepth(store[..|store| - 1]);
      var d := store[|store| - 1].depth;
      if d > m then d else m
  }

  lemma MaxDepthGe(store: seq<Slot>, id: Id)
    requires id < |store|
    ensures store[id].depth <= MaxDepth(store)
    decreases |store|
  {
    if |store| == 0 {
    } else if id == |store| - 1 {
    } else {
      MaxDepthGe(store[..|store| - 1], id);
      assert store[..|store| - 1][id] == store[id];
    }
  }

  // fuel is large enough to walk every descendant. Children sit one depth
  // lower, so fuel - 1 covers them when fuel exceeds the gap to MaxDepth.
  ghost predicate FuelOk(store: seq<Slot>, id: Id, fuel: nat)
    requires id < |store|
    decreases fuel
  {
    fuel > 0 &&
    (forall i | 0 <= i < |store[id].childIds| ::
      store[id].childIds[i] < |store| &&
      FuelOk(store, store[id].childIds[i], fuel - 1)) &&
    (forall i | 0 <= i < |store[id].attributeIds| ::
      store[id].attributeIds[i] < |store| &&
      FuelOk(store, store[id].attributeIds[i], fuel - 1))
  }

  lemma FuelFromDepth(store: seq<Slot>, id: Id, fuel: nat)
    requires WellFormedStore(store) && id < |store|
    requires fuel > 0
    requires store[id].depth + fuel > MaxDepth(store)
    ensures FuelOk(store, id, fuel)
    decreases fuel
  {
    var s := store[id];
    if |s.childIds| == 0 && |s.attributeIds| == 0 {
    } else {
      MaxDepthGe(store, id);
      if |s.childIds| > 0 {
        var c := s.childIds[0];
        MaxDepthGe(store, c);
        assert store[c].depth == s.depth + 1;
        assert fuel > 1;
      }
      forall i | 0 <= i < |s.childIds|
        ensures FuelOk(store, s.childIds[i], fuel - 1)
      {
        var c := s.childIds[i];
        MaxDepthGe(store, c);
        assert store[c].depth == s.depth + 1;
        assert s.depth + fuel > MaxDepth(store);
        assert c < |store|;
        FuelFromDepth(store, c, fuel - 1);
      }
      forall i | 0 <= i < |s.attributeIds|
        ensures FuelOk(store, s.attributeIds[i], fuel - 1)
      {
        var a := s.attributeIds[i];
        MaxDepthGe(store, a);
        assert store[a].depth == s.depth + 1;
        assert a < |store|;
        FuelFromDepth(store, a, fuel - 1);
      }
    }
  }

  // -------------------------------------------------------------------------
  // Allocation of a detached node. depth is 0 and parent is None.
  // -------------------------------------------------------------------------

  function Alloc(store: seq<Slot>, slot: Slot): (seq<Slot>, Id)
    requires slot.parent.None? && slot.depth == 0 && ShapeOk(slot)
    requires slot.childIds == [] && slot.attributeIds == []
    requires WellFormedStore(store)
    ensures WellFormedStore(Alloc(store, slot).0)
    ensures Alloc(store, slot).1 == |store|
    ensures |Alloc(store, slot).0| == |store| + 1
    ensures Alloc(store, slot).0[|store|] == slot
    ensures forall j: nat {:trigger Alloc(store, slot).0[j]} | j < |store| ::
      Alloc(store, slot).0[j] == store[j]
  {
    var id := |store|;
    var store' := store + [slot];
    assert store'[id] == slot;
    forall j: nat | j < |store|
      ensures store'[j] == store[j]
    {
      assert store'[j] == store[j];
    }
    forall j: nat | j < |store'|
      ensures ShapeOk(store'[j])
      ensures ChainOk(store', j)
      ensures KidsOk(store', j)
      ensures ParentListed(store', j)
    {
      if j < |store| {
        FrameAppend(store, slot, j);
        assert store' == store + [slot];
      } else {
        assert j == id;
        assert store'[j].parent.None?;
        assert store'[j].depth == 0;
        assert store'[j].childIds == [];
        assert store'[j].attributeIds == [];
      }
    }
    (store', id)
  }

  function AddText(store: seq<Slot>, text: string): (seq<Slot>, Id)
    requires WellFormedStore(store)
    ensures WellFormedStore(AddText(store, text).0)
    ensures AddText(store, text).1 == |store|
    ensures AddText(store, text).0[AddText(store, text).1] ==
      Slot(Text, None, text, None, [], [], [], 0)
    ensures forall j: nat {:trigger AddText(store, text).0[j]} | j < |store| ::
      AddText(store, text).0[j] == store[j]
  {
    Alloc(store, Slot(Text, None, text, None, [], [], [], 0))
  }

  function AddElement(store: seq<Slot>, uri: Option<string>, localName: string): (seq<Slot>, Id)
    requires WellFormedStore(store)
    ensures WellFormedStore(AddElement(store, uri, localName).0)
    ensures AddElement(store, uri, localName).1 == |store|
    ensures AddElement(store, uri, localName).0[AddElement(store, uri, localName).1] ==
      Slot(Element, Some(QName(uri, localName)), "", None, [], [], [], 0)
    ensures forall j: nat {:trigger AddElement(store, uri, localName).0[j]} | j < |store| ::
      AddElement(store, uri, localName).0[j] == store[j]
  {
    Alloc(store, Slot(Element, Some(QName(uri, localName)), "", None, [], [], [], 0))
  }

  function AddElementSlot(store: seq<Slot>, name: QName, nss: seq<Namespace>): (seq<Slot>, Id)
    requires WellFormedStore(store)
    ensures WellFormedStore(AddElementSlot(store, name, nss).0)
    ensures AddElementSlot(store, name, nss).1 == |store|
    ensures AddElementSlot(store, name, nss).0[AddElementSlot(store, name, nss).1] ==
      Slot(Element, Some(name), "", None, [], [], nss, 0)
    ensures forall j: nat {:trigger AddElementSlot(store, name, nss).0[j]} | j < |store| ::
      AddElementSlot(store, name, nss).0[j] == store[j]
  {
    Alloc(store, Slot(Element, Some(name), "", None, [], [], nss, 0))
  }

  function AddAttribute(store: seq<Slot>, uri: Option<string>, localName: string, text: string): (seq<Slot>, Id)
    requires WellFormedStore(store)
    ensures WellFormedStore(AddAttribute(store, uri, localName, text).0)
    ensures AddAttribute(store, uri, localName, text).1 == |store|
    ensures AddAttribute(store, uri, localName, text).0[AddAttribute(store, uri, localName, text).1] ==
      Slot(Attribute, Some(QName(uri, localName)), text, None, [], [], [], 0)
    ensures forall j: nat {:trigger AddAttribute(store, uri, localName, text).0[j]} | j < |store| ::
      AddAttribute(store, uri, localName, text).0[j] == store[j]
  {
    Alloc(store, Slot(Attribute, Some(QName(uri, localName)), text, None, [], [], [], 0))
  }

  function AddComment(store: seq<Slot>, text: string): (seq<Slot>, Id)
    requires WellFormedStore(store)
    ensures WellFormedStore(AddComment(store, text).0)
    ensures AddComment(store, text).1 == |store|
    ensures forall j: nat {:trigger AddComment(store, text).0[j]} | j < |store| ::
      AddComment(store, text).0[j] == store[j]
  {
    Alloc(store, Slot(Comment, None, text, None, [], [], [], 0))
  }

  function AddPI(store: seq<Slot>, target: string, text: string): (seq<Slot>, Id)
    requires WellFormedStore(store)
    ensures WellFormedStore(AddPI(store, target, text).0)
    ensures AddPI(store, target, text).1 == |store|
    ensures forall j: nat {:trigger AddPI(store, target, text).0[j]} | j < |store| ::
      AddPI(store, target, text).0[j] == store[j]
  {
    // §9.1 gives a processing-instruction a name whose uri is the empty string.
    Alloc(store, Slot(ProcessingInstruction, Some(QName(Some(""), target)), text, None, [], [], [], 0))
  }

  // -------------------------------------------------------------------------
  // Project a slot tree to XMLNode so ToString and [[AddInScopeNamespace]]
  // stay the functions already verified for the parentless tree.
  // -------------------------------------------------------------------------

  function MaterializeF(store: seq<Slot>, id: Id, fuel: nat): XMLNode
    requires WellFormedStore(store) && id < |store|
    requires FuelOk(store, id, fuel)
    ensures WellFormed(MaterializeF(store, id, fuel))
    ensures MaterializeF(store, id, fuel).kind == store[id].kind
    decreases fuel, 0, 0
  {
    var s := store[id];
    var kids := MaterializeSeq(store, s.childIds, fuel - 1);
    var attrs := MaterializeSeq(store, s.attributeIds, fuel - 1);
    var node := XMLNode(s.kind, s.name, s.value, kids, attrs, s.inScopeNamespaces);
    forall i | 0 <= i < |kids|
      ensures WellFormed(kids[i]) && kids[i].kind == store[s.childIds[i]].kind
    {
      assert kids[i] == MaterializeSeq(store, s.childIds, fuel - 1)[i];
    }
    forall i | 0 <= i < |attrs|
      ensures WellFormed(attrs[i]) && attrs[i].kind == store[s.attributeIds[i]].kind
    {
      assert attrs[i] == MaterializeSeq(store, s.attributeIds, fuel - 1)[i];
    }
    node
  }

  function MaterializeSeq(store: seq<Slot>, ids: seq<Id>, fuel: nat): seq<XMLNode>
    requires WellFormedStore(store)
    requires forall i | 0 <= i < |ids| :: ids[i] < |store| && FuelOk(store, ids[i], fuel)
    ensures |MaterializeSeq(store, ids, fuel)| == |ids|
    ensures forall i | 0 <= i < |ids| ::
      WellFormed(MaterializeSeq(store, ids, fuel)[i]) &&
      MaterializeSeq(store, ids, fuel)[i].kind == store[ids[i]].kind
    decreases fuel, 1, |ids|
  {
    if |ids| == 0 then []
    else
      var head := MaterializeF(store, ids[0], fuel);
      var tail := MaterializeSeq(store, ids[1..], fuel);
      [head] + tail
  }

  function Materialize(store: seq<Slot>, id: Id): XMLNode
    requires WellFormedStore(store) && id < |store|
    ensures WellFormed(Materialize(store, id))
  {
    var fuel := MaxDepth(store) + 1;
    MaxDepthGe(store, id);
    assert store[id].depth + fuel > MaxDepth(store);
    FuelFromDepth(store, id, fuel);
    MaterializeF(store, id, fuel)
  }

  function HeapToString(store: seq<Slot>, id: Id): string
    requires WellFormedStore(store) && id < |store|
  {
    var node := Materialize(store, id);
    ToString(node, ElemDepth(node))
  }

  function HeapToStringSeq(store: seq<Slot>, ids: seq<Id>): string
    requires WellFormedStore(store)
    requires forall i | 0 <= i < |ids| :: ids[i] < |store|
    decreases |ids|
  {
    if |ids| == 0 then ""
    else HeapToString(store, ids[0]) + HeapToStringSeq(store, ids[1..])
  }

  // §9.1.1.2 step 6.b. Space-separated ToString of each item.
  function JoinToString(store: seq<Slot>, ids: seq<Id>): string
    requires WellFormedStore(store)
    requires forall i | 0 <= i < |ids| :: ids[i] < |store|
    decreases |ids|
  {
    if |ids| == 0 then ""
    else if |ids| == 1 then HeapToString(store, ids[0])
    else HeapToString(store, ids[0]) + " " + JoinToString(store, ids[1..])
  }

  // -------------------------------------------------------------------------
  // §13.4.4.7 childIndex, §13.4.4.27 parent, §13.5.4.17 parent
  // -------------------------------------------------------------------------

  function ChildIndex(store: seq<Slot>, id: Id): int
    requires WellFormedStore(store) && id < |store|
    ensures store[id].parent.None? || store[id].kind == Attribute ==> ChildIndex(store, id) == -1
    ensures ChildIndex(store, id) >= -1
  {
    if store[id].parent.None? || store[id].kind == Attribute then -1
    else
      var p := store[id].parent.value;
      var found := IndexOf(store[p].childIds, id);
      if found.None? then -1 else found.value as int
  }

  function ParentOf(store: seq<Slot>, id: Id): ParentOutcome
    requires WellFormedStore(store) && id < |store|
    ensures store[id].parent.None? ==> ParentOf(store, id) == ParentIsNull
    ensures store[id].parent.Some? ==> ParentOf(store, id) == ParentNode(store[id].parent.value)
  {
    match store[id].parent
    case None => ParentIsNull
    case Some(p) => ParentNode(p)
  }

  predicate SameParent(store: seq<Slot>, items: seq<Id>, parent: Option<Id>)
    requires WellFormedStore(store)
    requires forall i | 0 <= i < |items| :: items[i] < |store|
    decreases |items|
  {
    if |items| == 0 then true
    else store[items[0]].parent == parent && SameParent(store, items[1..], parent)
  }

  function ListParent(store: seq<Slot>, items: seq<Id>): ParentOutcome
    requires WellFormedStore(store)
    requires forall i | 0 <= i < |items| :: items[i] < |store|
    ensures |items| == 0 ==> ListParent(store, items) == ParentMissing
  {
    if |items| == 0 then ParentMissing
    else
      var parent := store[items[0]].parent;
      if SameParent(store, items, parent) then
        match parent
        case None => ParentIsNull
        case Some(p) => ParentNode(p)
      else ParentMissing
  }

  // -------------------------------------------------------------------------
  // §13.4.4.17, §13.4.4.23, §13.4.4.24 with the parent loop
  //
  // VisibleFrom keeps the first namespace of each prefix. The walk starts
  // at this node and then follows [[Parent]]. namespaceDeclarations reads
  // the ancestors only, then keeps an own namespace when no ancestor has
  // both the same prefix and the same uri.
  // -------------------------------------------------------------------------

  function InScopeWalk(store: seq<Slot>, id: Id, acc: seq<Namespace>): seq<Namespace>
    requires WellFormedStore(store) && id < |store|
    decreases store[id].depth
  {
    var acc2 := VisibleFrom(acc, store[id].inScopeNamespaces);
    if store[id].parent.None? then acc2
    else InScopeWalk(store, store[id].parent.value, acc2)
  }

  function InScopeNamespacesOf(store: seq<Slot>, id: Id): seq<Namespace>
    requires WellFormedStore(store) && id < |store|
    ensures InScopeNamespacesOf(store, id) == InScopeWalk(store, id, [])
  {
    InScopeWalk(store, id, [])
  }

  function AncestorWalk(store: seq<Slot>, id: Id, acc: seq<Namespace>): seq<Namespace>
    requires WellFormedStore(store) && id < |store|
    decreases store[id].depth
  {
    if store[id].parent.None? then acc
    else InScopeWalk(store, store[id].parent.value, acc)
  }

  predicate BindingSeen(nss: seq<Namespace>, ns: Namespace)
    decreases |nss|
  {
    if |nss| == 0 then false
    else (nss[0].prefix == ns.prefix && nss[0].uri == ns.uri) || BindingSeen(nss[1..], ns)
  }

  function DeclarationsFrom(own: seq<Namespace>, ancestors: seq<Namespace>): seq<Namespace>
    decreases |own|
  {
    if |own| == 0 then []
    else if BindingSeen(ancestors, own[0]) then DeclarationsFrom(own[1..], ancestors)
    else [own[0]] + DeclarationsFrom(own[1..], ancestors)
  }

  function NamespaceDeclarationsOf(store: seq<Slot>, id: Id): seq<Namespace>
    requires WellFormedStore(store) && id < |store|
    ensures store[id].kind != Element ==> NamespaceDeclarationsOf(store, id) == []
  {
    if store[id].kind != Element then []
    else DeclarationsFrom(store[id].inScopeNamespaces, AncestorWalk(store, id, []))
  }

  function NamespaceOfOmitted(store: seq<Slot>, id: Id): NamespaceQuery
    requires WellFormedStore(store) && id < |store|
    ensures store[id].kind == Text || store[id].kind == Comment || store[id].kind == ProcessingInstruction ==>
      NamespaceOfOmitted(store, id) == NqNull
  {
    var s := store[id];
    match s.kind
    case Text | Comment | ProcessingInstruction => NqNull
    case Element | Attribute =>
      if s.name.None? || s.name.value.uri.None? then NqTypeError
      else NqNamespace(GetNamespace(s.name.value, InScopeNamespacesOf(store, id)))
  }

  function NamespaceOfPrefix(store: seq<Slot>, id: Id, prefix: string): NamespaceQuery
    requires WellFormedStore(store) && id < |store|
    ensures NamespaceOfPrefix(store, id, prefix).NqNamespace? ==>
      NamespaceOfPrefix(store, id, prefix).ns.prefix == Some(prefix)
  {
    var visible := InScopeNamespacesOf(store, id);
    var found := FirstPrefixIndex(visible, Some(prefix));
    if found.Some? then NqNamespace(visible[found.value])
    else NqUndefined
  }

  // -------------------------------------------------------------------------
  // Child and attribute name tests. These are the conditions in §9.1.1.1
  // step 5 and §9.1.1.2 steps 6 and 11. A null uri matches any namespace.
  // A non-null uri matches only an element or attribute with that uri.
  // -------------------------------------------------------------------------

  predicate ChildHit(store: seq<Slot>, id: Id, localName: string, uri: Option<string>)
    requires id < |store|
  {
    (localName == "*" ||
      (store[id].kind == Element && store[id].name.Some? &&
       store[id].name.value.localName == localName)) &&
    (uri.None? ||
      (store[id].kind == Element && store[id].name.Some? &&
       uri == store[id].name.value.uri))
  }

  predicate AttrHit(store: seq<Slot>, id: Id, localName: string, uri: Option<string>)
    requires id < |store|
  {
    store[id].kind == Attribute &&
    store[id].name.Some? &&
    (localName == "*" || store[id].name.value.localName == localName) &&
    (uri.None? || uri == store[id].name.value.uri)
  }

  function FilterChildren(store: seq<Slot>, ids: seq<Id>, localName: string, uri: Option<string>): seq<Id>
    requires forall i | 0 <= i < |ids| :: ids[i] < |store|
    ensures forall i | 0 <= i < |FilterChildren(store, ids, localName, uri)| ::
      FilterChildren(store, ids, localName, uri)[i] < |store|
    decreases |ids|
  {
    if |ids| == 0 then []
    else if ChildHit(store, ids[0], localName, uri) then
      [ids[0]] + FilterChildren(store, ids[1..], localName, uri)
    else FilterChildren(store, ids[1..], localName, uri)
  }

  function FilterAttrs(store: seq<Slot>, ids: seq<Id>, localName: string, uri: Option<string>): seq<Id>
    requires forall i | 0 <= i < |ids| :: ids[i] < |store|
    ensures forall i | 0 <= i < |FilterAttrs(store, ids, localName, uri)| ::
      FilterAttrs(store, ids, localName, uri)[i] < |store|
    decreases |ids|
  {
    if |ids| == 0 then []
    else if AttrHit(store, ids[0], localName, uri) then
      [ids[0]] + FilterAttrs(store, ids[1..], localName, uri)
    else FilterAttrs(store, ids[1..], localName, uri)
  }

  // §9.1.1.1 [[Get]]. The list records [[TargetObject]] and [[TargetProperty]]
  // for a non-numeric name. A numeric name is the length-1 blur: index 0
  // yields this object and any other index yields an empty list.
  function HeapGet(store: seq<Slot>, id: Id, key: XMLPropertyKey): HList
    requires WellFormedStore(store) && id < |store|
    ensures forall i | 0 <= i < |HeapGet(store, id, key).items| ::
      HeapGet(store, id, key).items[i] < |store|
    ensures key.NumericKey? ==> HeapGet(store, id, key).target.TargetNone?
    ensures !key.NumericKey? ==> HeapGet(store, id, key).target == TargetXml(id)
  {
    match key
    case NumericKey(i) =>
      if i == 0 then HList([id], TargetNone, PropNone)
      else HList([], TargetNone, PropNone)
    case AttrQuery(localName, uri) =>
      HList(FilterAttrs(store, store[id].attributeIds, localName, uri), TargetXml(id), PropKey(key))
    case ChildQuery(localName, uri) =>
      HList(FilterChildren(store, store[id].childIds, localName, uri), TargetXml(id), PropKey(key))
  }

  function AppendItems(store: seq<Slot>, acc: seq<Id>, ids: seq<Id>): seq<Id>
    requires forall i | 0 <= i < |acc| :: acc[i] < |store|
    requires forall i | 0 <= i < |ids| :: ids[i] < |store|
    ensures forall i | 0 <= i < |AppendItems(store, acc, ids)| ::
      AppendItems(store, acc, ids)[i] < |store|
    decreases |ids|
  {
    if |ids| == 0 then acc
    else AppendItems(store, acc + [ids[0]], ids[1..])
  }

  function ListGetItems(store: seq<Slot>, items: seq<Id>, key: XMLPropertyKey): seq<Id>
    requires WellFormedStore(store)
    requires forall i | 0 <= i < |items| :: items[i] < |store|
    ensures forall i | 0 <= i < |ListGetItems(store, items, key)| ::
      ListGetItems(store, items, key)[i] < |store|
    decreases |items|
  {
    if |items| == 0 then []
    else if store[items[0]].kind != Element then ListGetItems(store, items[1..], key)
    else
      var got := HeapGet(store, items[0], key);
      AppendItems(store, got.items, ListGetItems(store, items[1..], key))
  }

  // §9.2.1.1 [[Get]] for a non-numeric name. A numeric name is the item at
  // that index, or an empty list when the index is past the end.
  function ListGet(store: seq<Slot>, list: HList, key: XMLPropertyKey): HList
    requires WellFormedStore(store)
    requires forall i | 0 <= i < |list.items| :: list.items[i] < |store|
    ensures forall i | 0 <= i < |ListGet(store, list, key).items| ::
      ListGet(store, list, key).items[i] < |store|
    ensures key.NumericKey? ==> ListGet(store, list, key).target.TargetNone?
    ensures !key.NumericKey? ==> ListGet(store, list, key).target == TargetList(list)
  {
    match key
    case NumericKey(i) =>
      if i < |list.items| then HList([list.items[i]], TargetNone, PropNone)
      else HList([], TargetNone, PropNone)
    case AttrQuery(_, _) =>
      HList(ListGetItems(store, list.items, key), TargetList(list), PropKey(key))
    case ChildQuery(_, _) =>
      HList(ListGetItems(store, list.items, key), TargetList(list), PropKey(key))
  }
}
