// Heap operations for ECMA-357 2nd Edition (December 2005), Phase 3.
//
// depth is the acyclicity witness. Nothing here assumes Acyclic.
//
// Readings that differ from a literal step are marked "Reading:".
// - §9.1.1.2 step 6.e.ii deletes attribute j from [[Attributes]]. The
//   printed call is [[Delete]](j.[[Name]]), which would delete elements.
// - §9.1.1.11 with i greater than [[Length]] leaves the store unchanged.
//   The downto range is empty and the clause stores past the new length.
// - §9.1.1.11 step 10 checks each item the way step 4 checks one XML
//   value, and detaches an item from its old parent before linking it.
//   §9.1 gives a node one parent.
// - An attribute keeps [[Class]] attribute, so a list item whose class
//   is attribute is attached as an attribute. childIds cannot hold one.
// - §9.1.1.12 step 4, when i is past [[Length]], appends. It does not
//   keep a gap.
// - List [[Put]] step 2.c.viii.2 does not copy a name onto a text node.
//   §9.1 gives text no name.
// - A text node created for a list item with no XML parent has parent
//   null. The list is not an XML object.
// - [[ResolveValue]] with fuel 0 returns null.

module E4XHeapOps {

  import opened E4XTypes
  import opened E4XNames
  import opened E4XSerialise
  import opened E4XInternal
  import opened E4XHeap

// -------------------------------------------------------------------------
// Sequence and slot framing
// -------------------------------------------------------------------------

function DropAt(ids: seq<Id>, index: nat): seq<Id>
  requires index < |ids|
  ensures |DropAt(ids, index)| == |ids| - 1
  ensures forall k: nat | k < index :: DropAt(ids, index)[k] == ids[k]
  ensures forall k: nat | index <= k < |DropAt(ids, index)| ::
    DropAt(ids, index)[k] == ids[k + 1]
{
  ids[..index] + ids[index + 1..]
}

function InsertIds(ids: seq<Id>, index: nat, extra: seq<Id>): seq<Id>
  requires index <= |ids|
  ensures |InsertIds(ids, index, extra)| == |ids| + |extra|
  ensures forall k: nat | k < index :: InsertIds(ids, index, extra)[k] == ids[k]
  ensures forall k: nat | k < |extra| :: InsertIds(ids, index, extra)[index + k] == extra[k]
  ensures forall k: nat | index <= k < |ids| ::
    InsertIds(ids, index, extra)[k + |extra|] == ids[k]
{
  ids[..index] + extra + ids[index..]
}

ghost predicate SlotAgrees(a: Slot, b: Slot, depth: nat) {
  a.kind == b.kind &&
  a.name == b.name &&
  a.value == b.value &&
  a.parent == b.parent &&
  a.childIds == b.childIds &&
  a.attributeIds == b.attributeIds &&
  a.inScopeNamespaces == b.inScopeNamespaces &&
  a.depth == depth
}

lemma ChainOkSame(store: seq<Slot>, store': seq<Slot>, j: nat)
  requires |store'| == |store|
  requires j < |store|
  requires ChainOk(store, j)
  requires forall k: nat {:trigger store'[k]} | k < |store| ::
    store'[k].parent == store[k].parent &&
    store'[k].depth == store[k].depth &&
    store'[k].kind == store[k].kind
  ensures ChainOk(store', j)
  decreases store[j].depth
{
  if store[j].parent.Some? {
    var p := store[j].parent.value;
    ChainOkSame(store, store', p);
  }
}

lemma FrameLocal(store: seq<Slot>, id: Id, slot: Slot)
  requires WellFormedStore(store) && id < |store|
  requires slot.kind == store[id].kind
  requires slot.parent == store[id].parent
  requires slot.depth == store[id].depth
  requires slot.childIds == store[id].childIds
  requires slot.attributeIds == store[id].attributeIds
  requires ShapeOk(slot)
  ensures WellFormedStore(store[id := slot])
{
  var store' := store[id := slot];
  forall k: nat | k < |store|
    ensures store'[k].parent == store[k].parent
    ensures store'[k].depth == store[k].depth
    ensures store'[k].kind == store[k].kind
  {
    if k == id {
    } else {
      assert store'[k] == store[k];
    }
  }
  forall j: nat | j < |store'|
    ensures ShapeOk(store'[j])
    ensures ChainOk(store', j)
    ensures KidsOk(store', j)
    ensures ParentListed(store', j)
  {
    if j == id {
      ChainOkSame(store, store', j);
      var s := store[id];
      forall i | 0 <= i < |slot.childIds|
        ensures slot.childIds[i] < |store'|
        ensures store'[slot.childIds[i]].kind != Attribute
        ensures store'[slot.childIds[i]].parent == Some(id)
        ensures store'[slot.childIds[i]].depth == slot.depth + 1
      {
        var c := slot.childIds[i];
        assert c == s.childIds[i];
        assert store'[c].parent == store[c].parent;
        assert store'[c].depth == store[c].depth;
        assert store'[c].kind == store[c].kind;
      }
      forall i | 0 <= i < |slot.attributeIds|
        ensures slot.attributeIds[i] < |store'|
        ensures store'[slot.attributeIds[i]].kind == Attribute
        ensures store'[slot.attributeIds[i]].parent == Some(id)
        ensures store'[slot.attributeIds[i]].depth == slot.depth + 1
      {
        var a := slot.attributeIds[i];
        assert store'[a].parent == store[a].parent;
        assert store'[a].depth == store[a].depth;
        assert store'[a].kind == store[a].kind;
      }
    } else {
      assert store'[j] == store[j];
      ChainOkSame(store, store', j);
      forall i | 0 <= i < |store[j].childIds|
        ensures store[j].childIds[i] < |store'|
        ensures store'[store[j].childIds[i]].kind != Attribute
        ensures store'[store[j].childIds[i]].parent == Some(j)
        ensures store'[store[j].childIds[i]].depth == store'[j].depth + 1
      {
        var c := store[j].childIds[i];
        assert store'[c].parent == store[c].parent;
        assert store'[c].depth == store[c].depth;
        assert store'[c].kind == store[c].kind;
      }
      forall i | 0 <= i < |store[j].attributeIds|
        ensures store[j].attributeIds[i] < |store'|
        ensures store'[store[j].attributeIds[i]].kind == Attribute
        ensures store'[store[j].attributeIds[i]].parent == Some(j)
        ensures store'[store[j].attributeIds[i]].depth == store'[j].depth + 1
      {
        var a := store[j].attributeIds[i];
        assert store'[a].parent == store[a].parent;
        assert store'[a].depth == store[a].depth;
        assert store'[a].kind == store[a].kind;
      }
      if store[j].parent.Some? {
        var p := store[j].parent.value;
        assert store'[p].childIds == store[p].childIds;
        assert store'[p].attributeIds == store[p].attributeIds;
      }
    }
  }
}

// -------------------------------------------------------------------------
// Depth map. Only depths change. The parent chain is unchanged here.
// -------------------------------------------------------------------------

lemma SubtreeDeeper(store: seq<Slot>, root: Id, node: Id)
  requires WellFormedStore(store)
  requires root < |store| && node < |store|
  requires IsSelfOrAncestor(store, root, node)
  ensures store[node].depth >= store[root].depth
  decreases store[node].depth
{
  if node != root {
    var p := store[node].parent.value;
    SubtreeDeeper(store, root, p);
    assert store[node].depth == store[p].depth + 1;
  }
}

lemma AllDeeper(store: seq<Slot>, root: Id)
  requires WellFormedStore(store) && root < |store|
  ensures forall j: nat {:trigger IsSelfOrAncestor(store, root, j)} | j < |store| ::
    IsSelfOrAncestor(store, root, j) ==> store[j].depth >= store[root].depth
{
  forall j: nat | j < |store|
    ensures IsSelfOrAncestor(store, root, j) ==> store[j].depth >= store[root].depth
  {
    if IsSelfOrAncestor(store, root, j) {
      SubtreeDeeper(store, root, j);
    }
  }
}

function MappedDepth(store: seq<Slot>, root: Id, delta: nat, add: bool, j: nat): nat
  requires WellFormedStore(store) && root < |store| && j < |store|
  requires add || (IsSelfOrAncestor(store, root, j) ==> store[j].depth >= delta)
{
  if !IsSelfOrAncestor(store, root, j) then store[j].depth
  else if add then store[j].depth + delta
  else store[j].depth - delta
}

function MapBuild(store: seq<Slot>, k: nat, root: Id, delta: nat, add: bool): seq<Slot>
  requires WellFormedStore(store) && root < |store|
  requires k <= |store|
  requires add || (forall j: nat {:trigger IsSelfOrAncestor(store, root, j)} | k <= j < |store| ::
    IsSelfOrAncestor(store, root, j) ==> store[j].depth >= delta)
  ensures |MapBuild(store, k, root, delta, add)| == |store| - k
  ensures forall i: nat {:trigger MapBuild(store, k, root, delta, add)[i]} |
      i < |MapBuild(store, k, root, delta, add)| ::
    SlotAgrees(MapBuild(store, k, root, delta, add)[i], store[k + i],
      MappedDepth(store, root, delta, add, k + i))
  decreases |store| - k
{
  if k == |store| then []
  else
    var d := MappedDepth(store, root, delta, add, k);
    var head := store[k].(depth := d);
    var tail := MapBuild(store, k + 1, root, delta, add);
    var result := [head] + tail;
    forall i: nat | i < |result|
      ensures SlotAgrees(result[i], store[k + i], MappedDepth(store, root, delta, add, k + i))
    {
      if i == 0 {
        assert result[0] == head;
      } else {
        assert result[i] == tail[i - 1];
        assert k + i == (k + 1) + (i - 1);
      }
    }
    result
}

function MapStore(store: seq<Slot>, root: Id, delta: nat, add: bool): seq<Slot>
  requires WellFormedStore(store) && root < |store|
  requires add || (forall j: nat {:trigger IsSelfOrAncestor(store, root, j)} | j < |store| ::
    IsSelfOrAncestor(store, root, j) ==> store[j].depth >= delta)
  ensures |MapStore(store, root, delta, add)| == |store|
  ensures forall j: nat {:trigger MapStore(store, root, delta, add)[j]} | j < |store| ::
    SlotAgrees(MapStore(store, root, delta, add)[j], store[j],
      MappedDepth(store, root, delta, add, j))
{
  var r := MapBuild(store, 0, root, delta, add);
  forall j: nat | j < |store|
    ensures SlotAgrees(r[j], store[j], MappedDepth(store, root, delta, add, j))
  {
    assert r[j] == MapBuild(store, 0, root, delta, add)[j];
    assert 0 + j == j;
  }
  r
}

lemma OnlyRootDetached(store: seq<Slot>, root: Id, node: Id)
  requires WellFormedStore(store)
  requires root < |store| && node < |store|
  requires IsSelfOrAncestor(store, root, node)
  requires store[node].parent.None?
  ensures node == root
{
  if node != root {
    assert store[node].parent.Some?;
    assert false;
  }
}

lemma ParentNotUnder(store: seq<Slot>, node: Id)
  requires WellFormedStore(store)
  requires node < |store| && store[node].parent.Some?
  ensures var p := store[node].parent.value;
    p != node && !IsSelfOrAncestor(store, node, p)
{
  var p := store[node].parent.value;
  if p == node {
    assert store[node].depth == store[node].depth + 1;
    assert false;
  } else if IsSelfOrAncestor(store, node, p) {
    SubtreeDeeper(store, node, p);
    assert store[p].depth >= store[node].depth;
    assert store[node].depth == store[p].depth + 1;
    assert false;
  }
}

lemma DetachedUnlisted(store: seq<Slot>, parent: Id, child: Id)
  requires WellFormedStore(store)
  requires parent < |store| && child < |store|
  requires store[child].parent.None?
  ensures IndexOf(store[parent].childIds, child).None?
  ensures IndexOf(store[parent].attributeIds, child).None?
{
  var kids := store[parent].childIds;
  var found := IndexOf(kids, child);
  if found.Some? {
    assert kids[found.value] == child;
    assert store[child].parent == Some(parent);
  }
  var attrs := store[parent].attributeIds;
  var foundA := IndexOf(attrs, child);
  if foundA.Some? {
    assert attrs[foundA.value] == child;
    assert store[child].parent == Some(parent);
  }
}

lemma StepUnder(store: seq<Slot>, root: Id, node: Id)
  requires WellFormedStore(store)
  requires root < |store| && node < |store| && node != root
  requires IsSelfOrAncestor(store, root, node)
  ensures store[node].parent.Some?
  ensures IsSelfOrAncestor(store, root, store[node].parent.value)
{
}

lemma OutsideClosed(store: seq<Slot>, root: Id, node: Id)
  requires WellFormedStore(store)
  requires root < |store| && node < |store|
  requires !IsSelfOrAncestor(store, root, node)
  requires store[node].parent.Some?
  ensures !IsSelfOrAncestor(store, root, store[node].parent.value)
{
  var p := store[node].parent.value;
  if IsSelfOrAncestor(store, root, p) {
    assert IsSelfOrAncestor(store, root, node);
    assert false;
  }
}

// s2 keeps every parent pointer except root's, and every depth is the
// mapped depth. Kinds stay. ChainOk follows because a subtree shifts by
// one delta and the root's new parent sits just above the new root depth.
lemma ChainFinal(
  orig: seq<Slot>, s2: seq<Slot>, root: Id, delta: nat, add: bool,
  newParent: Option<Id>, j: nat
)
  requires WellFormedStore(orig)
  requires root < |orig| && |s2| == |orig| && j < |orig|
  requires add || (forall k: nat {:trigger IsSelfOrAncestor(orig, root, k)} | k < |orig| ::
    IsSelfOrAncestor(orig, root, k) ==> orig[k].depth >= delta)
  requires forall k: nat {:trigger s2[k].depth} | k < |orig| ::
    s2[k].depth == MappedDepth(orig, root, delta, add, k) &&
    s2[k].kind == orig[k].kind &&
    (k == root ==> s2[k].parent == newParent) &&
    (k != root ==> s2[k].parent == orig[k].parent)
  requires newParent.None? ==> s2[root].depth == 0
  requires newParent.Some? ==>
    newParent.value < |orig| &&
    newParent.value != root &&
    s2[newParent.value].kind == Element &&
    s2[root].depth == s2[newParent.value].depth + 1
  ensures ChainOk(s2, j)
  decreases s2[j].depth
{
  if j == root {
    if newParent.Some? {
      var p := newParent.value;
      assert s2[j].parent == Some(p);
      ChainFinal(orig, s2, root, delta, add, newParent, p);
    }
  } else if orig[j].parent.None? {
    assert s2[j].parent.None?;
    if IsSelfOrAncestor(orig, root, j) {
      OnlyRootDetached(orig, root, j);
    }
    assert s2[j].depth == orig[j].depth;
    assert orig[j].depth == 0;
  } else {
    var p := orig[j].parent.value;
    assert s2[j].parent == Some(p);
    assert orig[j].depth == orig[p].depth + 1;
    if IsSelfOrAncestor(orig, root, j) {
      StepUnder(orig, root, j);
      assert IsSelfOrAncestor(orig, root, p);
      if add {
        assert MappedDepth(orig, root, delta, add, j) == orig[j].depth + delta;
        assert MappedDepth(orig, root, delta, add, p) == orig[p].depth + delta;
        assert s2[j].depth == orig[j].depth + delta;
        assert s2[p].depth == orig[p].depth + delta;
      } else {
        assert orig[j].depth >= delta;
        assert orig[p].depth >= delta;
        assert MappedDepth(orig, root, delta, add, j) == orig[j].depth - delta;
        assert MappedDepth(orig, root, delta, add, p) == orig[p].depth - delta;
        assert s2[j].depth == orig[j].depth - delta;
        assert s2[p].depth == orig[p].depth - delta;
      }
      assert s2[j].depth == s2[p].depth + 1;
    } else {
      OutsideClosed(orig, root, j);
      assert !IsSelfOrAncestor(orig, root, p);
      assert s2[j].depth == orig[j].depth;
      assert s2[p].depth == orig[p].depth;
      assert s2[j].depth == s2[p].depth + 1;
    }
    ChainFinal(orig, s2, root, delta, add, newParent, p);
  }
}

lemma IndexMiss(ids: seq<Id>, id: Id, j: nat)
  requires j < |ids|
  requires IndexOf(ids, id).None?
  ensures ids[j] != id
{
  if ids[j] == id {
    IndexFound(ids, id, j);
  }
}

lemma NoneMeansAbsent(ids: seq<Id>, id: Id)
  requires IndexOf(ids, id).None?
  ensures forall a: nat | a < |ids| :: ids[a] != id
{
  forall a: nat | a < |ids|
    ensures ids[a] != id
  {
    IndexMiss(ids, id, a);
  }
}

lemma UniqueAfterInsert(ids: seq<Id>, index: nat, id: Id)
  requires index <= |ids|
  requires forall a, b | 0 <= a < b < |ids| :: ids[a] != ids[b]
  requires forall a: nat | a < |ids| :: ids[a] != id
  ensures var r := InsertIds(ids, index, [id]);
    forall a, b | 0 <= a < b < |r| :: r[a] != r[b]
{
  var r := InsertIds(ids, index, [id]);
  forall a, b | 0 <= a < b < |r|
    ensures r[a] != r[b]
  {
    if a == index {
      assert b > 0;
      assert index <= b - 1 < |ids|;
      assert r[a] == id;
      assert r[b] == ids[b - 1];
      assert ids[b - 1] != id;
    } else if b == index {
      assert a < index;
      assert r[a] == ids[a];
      assert r[b] == id;
      assert ids[a] != id;
    } else if a < index && b < index {
      assert r[a] == ids[a];
      assert r[b] == ids[b];
    } else if a > index && b > index {
      assert a > 0 && b > 0;
      assert index <= a - 1 < b - 1 < |ids|;
      assert r[a] == ids[a - 1];
      assert r[b] == ids[b - 1];
    } else {
      assert a < index && b > index;
      assert b > 0;
      assert index <= b - 1 < |ids|;
      assert a < b - 1;
      assert r[a] == ids[a];
      assert r[b] == ids[b - 1];
    }
  }
}

lemma ChildInSubtree(store: seq<Slot>, root: Id, node: Id, c: Id)
  requires WellFormedStore(store)
  requires root < |store| && node < |store| && c < |store|
  requires store[c].parent == Some(node)
  requires IsSelfOrAncestor(store, root, node)
  ensures IsSelfOrAncestor(store, root, c)
{
  assert store[c].parent.Some?;
  assert store[c].parent.value == node;
  assert IsSelfOrAncestor(store, root, store[c].parent.value);
}

lemma ChildNotInSubtree(store: seq<Slot>, root: Id, node: Id, c: Id)
  requires WellFormedStore(store)
  requires root < |store| && node < |store| && c < |store|
  requires c != root
  requires store[c].parent == Some(node)
  requires !IsSelfOrAncestor(store, root, node)
  ensures !IsSelfOrAncestor(store, root, c)
{
  if IsSelfOrAncestor(store, root, c) {
    StepUnder(store, root, c);
    assert store[c].parent.value == node;
    assert IsSelfOrAncestor(store, root, node);
    assert false;
  }
}

// Link a detached tree at child under an element. delta shifts the subtree
// so the root sits one step below the element. Nodes outside that subtree
// keep their slots, except the parent's id list, which gains child.
function Attach(store: seq<Slot>, parent: Id, index: nat, child: Id, asAttr: bool): seq<Slot>
  requires WellFormedStore(store)
  requires parent < |store| && child < |store|
  requires store[parent].kind == Element
  requires store[child].parent.None?
  requires !IsSelfOrAncestor(store, child, parent)
  requires asAttr ==> store[child].kind == Attribute
  requires !asAttr ==> store[child].kind != Attribute
  requires asAttr ==> index <= |store[parent].attributeIds|
  requires !asAttr ==> index <= |store[parent].childIds|
  ensures WellFormedStore(Attach(store, parent, index, child, asAttr))
  ensures |Attach(store, parent, index, child, asAttr)| == |store|
  ensures Attach(store, parent, index, child, asAttr)[child].parent == Some(parent)
  ensures Attach(store, parent, index, child, asAttr)[child].depth == store[parent].depth + 1
  ensures Attach(store, parent, index, child, asAttr)[parent].depth == store[parent].depth
  ensures Attach(store, parent, index, child, asAttr)[parent].parent == store[parent].parent
  ensures Attach(store, parent, index, child, asAttr)[parent].kind == Element
  ensures asAttr ==>
    Attach(store, parent, index, child, asAttr)[parent].attributeIds ==
      InsertIds(store[parent].attributeIds, index, [child]) &&
    Attach(store, parent, index, child, asAttr)[parent].childIds == store[parent].childIds
  ensures !asAttr ==>
    Attach(store, parent, index, child, asAttr)[parent].childIds ==
      InsertIds(store[parent].childIds, index, [child]) &&
    Attach(store, parent, index, child, asAttr)[parent].attributeIds == store[parent].attributeIds
  ensures forall j: nat {:trigger Attach(store, parent, index, child, asAttr)[j].kind} | j < |store| ::
    Attach(store, parent, index, child, asAttr)[j].kind == store[j].kind &&
    Attach(store, parent, index, child, asAttr)[j].name == store[j].name &&
    Attach(store, parent, index, child, asAttr)[j].value == store[j].value &&
    Attach(store, parent, index, child, asAttr)[j].inScopeNamespaces == store[j].inScopeNamespaces
  ensures forall j: nat {:trigger Attach(store, parent, index, child, asAttr)[j].parent} |
      j < |store| && j != child ::
    Attach(store, parent, index, child, asAttr)[j].parent == store[j].parent
  ensures forall j: nat {:trigger Attach(store, parent, index, child, asAttr)[j].childIds} |
      j < |store| && j != parent ::
    Attach(store, parent, index, child, asAttr)[j].childIds == store[j].childIds &&
    Attach(store, parent, index, child, asAttr)[j].attributeIds == store[j].attributeIds
  ensures forall j: nat {:trigger Attach(store, parent, index, child, asAttr)[j]} |
      j < |store| && !IsSelfOrAncestor(store, child, j) && j != parent ::
    Attach(store, parent, index, child, asAttr)[j] == store[j]
{
  var delta := store[parent].depth + 1;
  var mapped := MapStore(store, child, delta, true);
  var s1 := mapped[child := mapped[child].(parent := Some(parent))];
  var pslot := s1[parent];
  var p2 :=
    if asAttr then pslot.(attributeIds := InsertIds(pslot.attributeIds, index, [child]))
    else pslot.(childIds := InsertIds(pslot.childIds, index, [child]));
  var s2 := s1[parent := p2];
  assert parent != child;
  assert store[child].depth == 0;
  assert !IsSelfOrAncestor(store, child, parent);
  assert MappedDepth(store, child, delta, true, child) == delta;
  assert MappedDepth(store, child, delta, true, parent) == store[parent].depth;
  assert s1[parent] == mapped[parent];
  assert mapped[parent].childIds == store[parent].childIds;
  assert mapped[parent].attributeIds == store[parent].attributeIds;
  assert pslot == mapped[parent];
  assert s2[parent] == p2;
  forall k: nat | k < |store|
    ensures s2[k].depth == MappedDepth(store, child, delta, true, k)
    ensures s2[k].kind == store[k].kind
    ensures s2[k].name == store[k].name
    ensures s2[k].value == store[k].value
    ensures s2[k].inScopeNamespaces == store[k].inScopeNamespaces
    ensures k == child ==> s2[k].parent == Some(parent)
    ensures k != child ==> s2[k].parent == store[k].parent
    ensures k != parent ==>
      s2[k].childIds == store[k].childIds && s2[k].attributeIds == store[k].attributeIds
    ensures !IsSelfOrAncestor(store, child, k) && k != parent ==> s2[k] == store[k]
    ensures k == parent && asAttr ==>
      s2[k].attributeIds == InsertIds(store[parent].attributeIds, index, [child]) &&
      s2[k].childIds == store[parent].childIds
    ensures k == parent && !asAttr ==>
      s2[k].childIds == InsertIds(store[parent].childIds, index, [child]) &&
      s2[k].attributeIds == store[parent].attributeIds
  {
    assert SlotAgrees(mapped[k], store[k], MappedDepth(store, child, delta, true, k));
    if k == child {
      assert s1[k].depth == mapped[k].depth;
      assert s1[k].kind == mapped[k].kind;
      assert s1[k].name == mapped[k].name;
      assert s1[k].value == mapped[k].value;
      assert s1[k].inScopeNamespaces == mapped[k].inScopeNamespaces;
      assert s1[k].childIds == mapped[k].childIds;
      assert s1[k].attributeIds == mapped[k].attributeIds;
      assert s1[k].parent == Some(parent);
      assert s2[k] == s1[k];
    } else if k == parent {
      assert s1[k] == mapped[k];
      assert s2[k] == p2;
      assert p2.depth == mapped[k].depth;
      assert p2.kind == mapped[k].kind;
      assert p2.name == mapped[k].name;
      assert p2.value == mapped[k].value;
      assert p2.parent == mapped[k].parent;
      assert p2.inScopeNamespaces == mapped[k].inScopeNamespaces;
      if asAttr {
        assert p2.attributeIds == InsertIds(pslot.attributeIds, index, [child]);
        assert p2.childIds == pslot.childIds;
        assert pslot.attributeIds == store[parent].attributeIds;
        assert pslot.childIds == store[parent].childIds;
      } else {
        assert p2.childIds == InsertIds(pslot.childIds, index, [child]);
        assert p2.attributeIds == pslot.attributeIds;
        assert pslot.childIds == store[parent].childIds;
        assert pslot.attributeIds == store[parent].attributeIds;
      }
    } else {
      assert s1[k] == mapped[k];
      assert s2[k] == mapped[k];
      assert mapped[k].childIds == store[k].childIds;
      assert mapped[k].attributeIds == store[k].attributeIds;
      if !IsSelfOrAncestor(store, child, k) {
        assert MappedDepth(store, child, delta, true, k) == store[k].depth;
        assert mapped[k].depth == store[k].depth;
        assert mapped[k].kind == store[k].kind;
        assert mapped[k].name == store[k].name;
        assert mapped[k].value == store[k].value;
        assert mapped[k].parent == store[k].parent;
        assert mapped[k].inScopeNamespaces == store[k].inScopeNamespaces;
        assert mapped[k] == store[k];
      }
    }
  }
  assert asAttr ==>
    s2[parent].attributeIds == InsertIds(store[parent].attributeIds, index, [child]) &&
    s2[parent].childIds == store[parent].childIds;
  assert !asAttr ==>
    s2[parent].childIds == InsertIds(store[parent].childIds, index, [child]) &&
    s2[parent].attributeIds == store[parent].attributeIds;
  assert s2[child].depth == delta;
  assert s2[parent].depth == store[parent].depth;
  assert s2[parent].kind == Element;
  assert s2[child].depth == s2[parent].depth + 1;
  forall k: nat | k < |store|
    ensures IsSelfOrAncestor(store, child, k) ==>
      s2[k].depth == store[k].depth + delta
    ensures !IsSelfOrAncestor(store, child, k) ==>
      s2[k].depth == store[k].depth
  {
    assert s2[k].depth == MappedDepth(store, child, delta, true, k);
    if IsSelfOrAncestor(store, child, k) {
      assert MappedDepth(store, child, delta, true, k) == store[k].depth + delta;
    } else {
      assert MappedDepth(store, child, delta, true, k) == store[k].depth;
    }
  }
  forall j: nat | j < |store|
    ensures ChainOk(s2, j)
  {
    ChainFinal(store, s2, child, delta, true, Some(parent), j);
  }
  ProveKidsAttach(store, s2, parent, child, index, asAttr);
  forall j: nat | j < |store|
    ensures ShapeOk(s2[j])
    ensures ParentListed(s2, j)
  {
    ProveShapeListed(store, s2, parent, child, index, asAttr, j);
  }
  s2
}

lemma ProveKidsAttach(orig: seq<Slot>, s2: seq<Slot>, parent: Id, child: Id, index: nat, asAttr: bool)
  requires WellFormedStore(orig)
  requires parent < |orig| && child < |orig| && |s2| == |orig|
  requires orig[parent].kind == Element
  requires orig[child].parent.None?
  requires !IsSelfOrAncestor(orig, child, parent)
  requires asAttr ==> orig[child].kind == Attribute
  requires !asAttr ==> orig[child].kind != Attribute
  requires asAttr ==> index <= |orig[parent].attributeIds|
  requires !asAttr ==> index <= |orig[parent].childIds|
  requires forall k: nat {:trigger s2[k].kind} | k < |orig| ::
    s2[k].kind == orig[k].kind &&
    (k == child ==> s2[k].parent == Some(parent)) &&
    (k != child ==> s2[k].parent == orig[k].parent)
  requires s2[child].depth == orig[parent].depth + 1
  requires s2[parent].depth == orig[parent].depth
  requires forall k: nat {:trigger s2[k].depth} | k < |orig| && !IsSelfOrAncestor(orig, child, k) ::
    s2[k].depth == orig[k].depth
  requires forall k: nat {:trigger s2[k].childIds} | k < |orig| && k != parent ::
    s2[k].childIds == orig[k].childIds && s2[k].attributeIds == orig[k].attributeIds
  requires asAttr ==> s2[parent].attributeIds == InsertIds(orig[parent].attributeIds, index, [child])
  requires asAttr ==> s2[parent].childIds == orig[parent].childIds
  requires !asAttr ==> s2[parent].childIds == InsertIds(orig[parent].childIds, index, [child])
  requires !asAttr ==> s2[parent].attributeIds == orig[parent].attributeIds
  requires forall k: nat {:trigger s2[k].depth} | k < |orig| && IsSelfOrAncestor(orig, child, k) ::
    s2[k].depth == orig[k].depth + (orig[parent].depth + 1)
  ensures forall j: nat {:trigger KidsOk(s2, j)} | j < |orig| :: KidsOk(s2, j)
{
  // Each child list is the original list, or that list with child inserted.
  // Depths inside the attached tree moved by one delta.
  forall j: nat | j < |orig|
    ensures KidsOk(s2, j)
  {
    var delta := orig[parent].depth + 1;
    assert KidsOk(orig, j);
    if j != parent {
      assert s2[j].childIds == orig[j].childIds;
      assert s2[j].attributeIds == orig[j].attributeIds;
      DetachedUnlisted(orig, j, child);
      var kids := s2[j].childIds;
      forall i | 0 <= i < |kids|
        ensures kids[i] < |s2|
        ensures s2[kids[i]].kind != Attribute
        ensures s2[kids[i]].parent == Some(j)
        ensures s2[kids[i]].depth == s2[j].depth + 1
      {
        var c := kids[i];
        assert c == orig[j].childIds[i];
        assert c < |orig|;
        assert orig[c].kind != Attribute;
        assert orig[c].parent == Some(j);
        assert orig[c].depth == orig[j].depth + 1;
        IndexMiss(kids, child, i);
        assert c != child;
        assert s2[c].kind == orig[c].kind;
        assert s2[c].parent == orig[c].parent;
        if IsSelfOrAncestor(orig, child, j) {
          ChildInSubtree(orig, child, j, c);
          assert IsSelfOrAncestor(orig, child, c);
          assert s2[c].depth == orig[c].depth + delta;
          assert s2[j].depth == orig[j].depth + delta;
        } else {
          ChildNotInSubtree(orig, child, j, c);
          assert !IsSelfOrAncestor(orig, child, c);
          assert s2[c].depth == orig[c].depth;
          assert s2[j].depth == orig[j].depth;
        }
        assert s2[c].depth == s2[j].depth + 1;
      }
      var attrs := s2[j].attributeIds;
      forall i | 0 <= i < |attrs|
        ensures attrs[i] < |s2|
        ensures s2[attrs[i]].kind == Attribute
        ensures s2[attrs[i]].parent == Some(j)
        ensures s2[attrs[i]].depth == s2[j].depth + 1
      {
        var a := attrs[i];
        assert a == orig[j].attributeIds[i];
        assert a < |orig|;
        assert orig[a].kind == Attribute;
        assert orig[a].parent == Some(j);
        assert orig[a].depth == orig[j].depth + 1;
        IndexMiss(attrs, child, i);
        assert a != child;
        assert s2[a].kind == orig[a].kind;
        assert s2[a].parent == orig[a].parent;
        if IsSelfOrAncestor(orig, child, j) {
          ChildInSubtree(orig, child, j, a);
          assert IsSelfOrAncestor(orig, child, a);
          assert s2[a].depth == orig[a].depth + delta;
          assert s2[j].depth == orig[j].depth + delta;
        } else {
          ChildNotInSubtree(orig, child, j, a);
          assert !IsSelfOrAncestor(orig, child, a);
          assert s2[a].depth == orig[a].depth;
          assert s2[j].depth == orig[j].depth;
        }
        assert s2[a].depth == s2[j].depth + 1;
      }
      assert forall a, b | 0 <= a < b < |kids| :: kids[a] != kids[b];
      assert forall a, b | 0 <= a < b < |attrs| :: attrs[a] != attrs[b];
      if s2[j].kind != Element {
        assert orig[j].childIds == [];
        assert orig[j].attributeIds == [];
      }
    } else if asAttr {
      assert s2[j].kind == Element;
      assert s2[j].childIds == orig[j].childIds;
      assert s2[parent].attributeIds == InsertIds(orig[parent].attributeIds, index, [child]);
      DetachedUnlisted(orig, parent, child);
      var kids := s2[j].childIds;
      forall i | 0 <= i < |kids|
        ensures kids[i] < |s2|
        ensures s2[kids[i]].kind != Attribute
        ensures s2[kids[i]].parent == Some(j)
        ensures s2[kids[i]].depth == s2[j].depth + 1
      {
        var c := kids[i];
        assert c == orig[j].childIds[i];
        assert c < |orig|;
        assert orig[c].kind != Attribute;
        assert orig[c].parent == Some(j);
        assert orig[c].depth == orig[j].depth + 1;
        IndexMiss(kids, child, i);
        assert c != child;
        ChildNotInSubtree(orig, child, parent, c);
        assert !IsSelfOrAncestor(orig, child, c);
        assert s2[c].kind == orig[c].kind;
        assert s2[c].parent == orig[c].parent;
        assert s2[c].depth == orig[c].depth;
        assert s2[j].depth == orig[j].depth;
      }
      var prev := orig[j].attributeIds;
      var attrs := s2[j].attributeIds;
      assert attrs == InsertIds(prev, index, [child]);
      NoneMeansAbsent(prev, child);
      assert forall a, b | 0 <= a < b < |prev| :: prev[a] != prev[b];
      UniqueAfterInsert(prev, index, child);
      forall i | 0 <= i < |attrs|
        ensures attrs[i] < |s2|
        ensures s2[attrs[i]].kind == Attribute
        ensures s2[attrs[i]].parent == Some(j)
        ensures s2[attrs[i]].depth == s2[j].depth + 1
      {
        var a := attrs[i];
        if i == index {
          assert a == child;
          assert s2[a].kind == Attribute;
          assert s2[a].parent == Some(parent);
          assert s2[a].depth == orig[parent].depth + 1;
          assert s2[j].depth == orig[parent].depth;
        } else if i < index {
          assert a == prev[i];
          assert a < |orig|;
          assert orig[a].kind == Attribute;
          assert orig[a].parent == Some(j);
          assert orig[a].depth == orig[j].depth + 1;
          assert a != child;
          ChildNotInSubtree(orig, child, parent, a);
          assert !IsSelfOrAncestor(orig, child, a);
          assert s2[a].kind == orig[a].kind;
          assert s2[a].parent == orig[a].parent;
          assert s2[a].depth == orig[a].depth;
          assert s2[j].depth == orig[j].depth;
        } else {
          assert i >= index + 1;
          assert index <= i - 1 < |prev|;
          assert a == prev[i - 1];
          assert a < |orig|;
          assert orig[a].kind == Attribute;
          assert orig[a].parent == Some(j);
          assert orig[a].depth == orig[j].depth + 1;
          assert a != child;
          ChildNotInSubtree(orig, child, parent, a);
          assert !IsSelfOrAncestor(orig, child, a);
          assert s2[a].kind == orig[a].kind;
          assert s2[a].parent == orig[a].parent;
          assert s2[a].depth == orig[a].depth;
          assert s2[j].depth == orig[j].depth;
        }
      }
      assert forall a, b | 0 <= a < b < |kids| :: kids[a] != kids[b];
      assert forall a, b | 0 <= a < b < |attrs| :: attrs[a] != attrs[b];
    } else {
      assert s2[j].kind == Element;
      assert s2[j].attributeIds == orig[j].attributeIds;
      assert s2[parent].childIds == InsertIds(orig[parent].childIds, index, [child]);
      DetachedUnlisted(orig, parent, child);
      var attrs := s2[j].attributeIds;
      forall i | 0 <= i < |attrs|
        ensures attrs[i] < |s2|
        ensures s2[attrs[i]].kind == Attribute
        ensures s2[attrs[i]].parent == Some(j)
        ensures s2[attrs[i]].depth == s2[j].depth + 1
      {
        var a := attrs[i];
        assert a == orig[j].attributeIds[i];
        assert a < |orig|;
        assert orig[a].kind == Attribute;
        assert orig[a].parent == Some(j);
        assert orig[a].depth == orig[j].depth + 1;
        IndexMiss(attrs, child, i);
        assert a != child;
        ChildNotInSubtree(orig, child, parent, a);
        assert !IsSelfOrAncestor(orig, child, a);
        assert s2[a].kind == orig[a].kind;
        assert s2[a].parent == orig[a].parent;
        assert s2[a].depth == orig[a].depth;
        assert s2[j].depth == orig[j].depth;
      }
      var prev := orig[j].childIds;
      var kids := s2[j].childIds;
      assert kids == InsertIds(prev, index, [child]);
      NoneMeansAbsent(prev, child);
      assert forall a, b | 0 <= a < b < |prev| :: prev[a] != prev[b];
      UniqueAfterInsert(prev, index, child);
      forall i | 0 <= i < |kids|
        ensures kids[i] < |s2|
        ensures s2[kids[i]].kind != Attribute
        ensures s2[kids[i]].parent == Some(j)
        ensures s2[kids[i]].depth == s2[j].depth + 1
      {
        var c := kids[i];
        if i == index {
          assert c == child;
          assert s2[c].parent == Some(parent);
          assert s2[c].kind != Attribute;
          assert s2[c].depth == orig[parent].depth + 1;
          assert s2[j].depth == orig[parent].depth;
        } else if i < index {
          assert c == prev[i];
          assert c < |orig|;
          assert orig[c].kind != Attribute;
          assert orig[c].parent == Some(j);
          assert orig[c].depth == orig[j].depth + 1;
          assert c != child;
          ChildNotInSubtree(orig, child, parent, c);
          assert !IsSelfOrAncestor(orig, child, c);
          assert s2[c].kind == orig[c].kind;
          assert s2[c].parent == orig[c].parent;
          assert s2[c].depth == orig[c].depth;
          assert s2[j].depth == orig[j].depth;
        } else {
          assert i >= index + 1;
          assert index <= i - 1 < |prev|;
          assert c == prev[i - 1];
          assert c < |orig|;
          assert orig[c].kind != Attribute;
          assert orig[c].parent == Some(j);
          assert orig[c].depth == orig[j].depth + 1;
          assert c != child;
          ChildNotInSubtree(orig, child, parent, c);
          assert !IsSelfOrAncestor(orig, child, c);
          assert s2[c].kind == orig[c].kind;
          assert s2[c].parent == orig[c].parent;
          assert s2[c].depth == orig[c].depth;
          assert s2[j].depth == orig[j].depth;
        }
      }
      assert forall a, b | 0 <= a < b < |kids| :: kids[a] != kids[b];
      assert forall a, b | 0 <= a < b < |attrs| :: attrs[a] != attrs[b];
    }
  }
}

lemma ShapeCopy(a: Slot, b: Slot)
  requires ShapeOk(a)
  requires a.kind == b.kind && a.name == b.name && a.value == b.value
  requires a.childIds == b.childIds && a.attributeIds == b.attributeIds
  requires a.inScopeNamespaces == b.inScopeNamespaces
  ensures ShapeOk(b)
{
}

lemma ShapeElement(b: Slot)
  requires b.kind == Element && b.name.Some? && b.value == ""
  ensures ShapeOk(b)
{
}

lemma ProveShapeListed(
  orig: seq<Slot>, s2: seq<Slot>, parent: Id, child: Id, index: nat, asAttr: bool, j: nat
)
  requires WellFormedStore(orig)
  requires parent < |orig| && child < |orig| && j < |orig| && |s2| == |orig|
  requires orig[parent].kind == Element
  requires orig[child].parent.None?
  requires forall k: nat {:trigger s2[k].kind} | k < |orig| ::
    s2[k].kind == orig[k].kind &&
    s2[k].name == orig[k].name &&
    s2[k].value == orig[k].value &&
    s2[k].inScopeNamespaces == orig[k].inScopeNamespaces &&
    (k == child ==> s2[k].parent == Some(parent)) &&
    (k != child ==> s2[k].parent == orig[k].parent)
  requires forall k: nat {:trigger s2[k].childIds} | k < |orig| && k != parent ::
    s2[k].childIds == orig[k].childIds && s2[k].attributeIds == orig[k].attributeIds
  requires asAttr ==> index <= |orig[parent].attributeIds|
  requires !asAttr ==> index <= |orig[parent].childIds|
  requires asAttr ==> s2[parent].attributeIds == InsertIds(orig[parent].attributeIds, index, [child])
  requires asAttr ==> s2[parent].childIds == orig[parent].childIds
  requires !asAttr ==> s2[parent].childIds == InsertIds(orig[parent].childIds, index, [child])
  requires !asAttr ==> s2[parent].attributeIds == orig[parent].attributeIds
  ensures ShapeOk(s2[j])
  ensures ParentListed(s2, j)
{
  assert s2[j].kind == orig[j].kind;
  assert s2[j].name == orig[j].name;
  assert s2[j].value == orig[j].value;
  assert s2[j].inScopeNamespaces == orig[j].inScopeNamespaces;
  if j == parent {
    assert s2[j].kind == Element;
    assert orig[j].name.Some? && orig[j].value == "";
    assert s2[j].name.Some? && s2[j].value == "";
    ShapeElement(s2[j]);
  } else {
    assert s2[j].childIds == orig[j].childIds;
    assert s2[j].attributeIds == orig[j].attributeIds;
    ShapeCopy(orig[j], s2[j]);
  }
  if s2[j].parent.None? {
  } else {
    var p := s2[j].parent.value;
    assert p < |s2|;
    if j == child {
      assert p == parent;
      if asAttr {
        var ids := s2[parent].attributeIds;
        assert ids == InsertIds(orig[parent].attributeIds, index, [child]);
        assert ids[index] == child;
        assert Listed(ids, child);
      } else {
        var ids := s2[parent].childIds;
        assert ids == InsertIds(orig[parent].childIds, index, [child]);
        assert ids[index] == child;
        assert Listed(ids, child);
      }
    } else {
      assert s2[j].parent == orig[j].parent;
      assert ParentListed(orig, j);
      assert Listed(orig[p].childIds, j) || Listed(orig[p].attributeIds, j);
      if p != parent {
        assert s2[p].childIds == orig[p].childIds;
        assert s2[p].attributeIds == orig[p].attributeIds;
        if Listed(orig[p].childIds, j) {
          assert Listed(s2[p].childIds, j);
        } else {
          assert Listed(orig[p].attributeIds, j);
          assert Listed(s2[p].attributeIds, j);
        }
      } else if Listed(orig[parent].childIds, j) {
        var prev := orig[parent].childIds;
        var i :| 0 <= i < |prev| && prev[i] == j;
        if asAttr {
          assert s2[parent].childIds == prev;
          assert s2[parent].childIds[i] == j;
          assert Listed(s2[parent].childIds, j);
        } else {
          var now := s2[parent].childIds;
          assert now == InsertIds(prev, index, [child]);
          if i < index {
            assert now[i] == prev[i];
            assert now[i] == j;
          } else {
            assert index <= i < |prev|;
            assert now[i + 1] == prev[i];
            assert now[i + 1] == j;
          }
          assert Listed(now, j);
        }
      } else {
        assert Listed(orig[parent].attributeIds, j);
        var prev := orig[parent].attributeIds;
        var i :| 0 <= i < |prev| && prev[i] == j;
        if !asAttr {
          assert s2[parent].attributeIds == prev;
          assert s2[parent].attributeIds[i] == j;
          assert Listed(s2[parent].attributeIds, j);
        } else {
          var now := s2[parent].attributeIds;
          assert now == InsertIds(prev, index, [child]);
          if i < index {
            assert now[i] == prev[i];
            assert now[i] == j;
          } else {
            assert index <= i < |prev|;
            assert now[i + 1] == prev[i];
            assert now[i + 1] == j;
          }
          assert Listed(now, j);
        }
      }
    }
  }
}

// A detached node is an ancestor only of itself.
lemma DetachedNotUnder(store: seq<Slot>, root: Id, node: Id)
  requires WellFormedStore(store)
  requires root < |store| && node < |store|
  requires store[node].parent.None?
  requires node != root
  ensures !IsSelfOrAncestor(store, root, node)
{
  if IsSelfOrAncestor(store, root, node) {
    OnlyRootDetached(store, root, node);
    assert false;
  }
}

// child is listed under its parent, so it is absent from every other list.
lemma ParentElsewhere(store: seq<Slot>, host: Id, child: Id)
  requires WellFormedStore(store)
  requires host < |store| && child < |store|
  requires store[child].parent.Some? && store[child].parent.value != host
  ensures IndexOf(store[host].childIds, child).None?
  ensures IndexOf(store[host].attributeIds, child).None?
{
  var kids := store[host].childIds;
  var found := IndexOf(kids, child);
  if found.Some? {
    assert kids[found.value] == child;
    assert store[child].parent == Some(host);
  }
  var attrs := store[host].attributeIds;
  var foundA := IndexOf(attrs, child);
  if foundA.Some? {
    assert attrs[foundA.value] == child;
    assert store[child].parent == Some(host);
  }
}

lemma UniqueAfterDrop(ids: seq<Id>, index: nat)
  requires index < |ids|
  requires forall a, b | 0 <= a < b < |ids| :: ids[a] != ids[b]
  ensures var r := DropAt(ids, index);
    forall a, b | 0 <= a < b < |r| :: r[a] != r[b]
{
  var r := DropAt(ids, index);
  forall a, b | 0 <= a < b < |r|
    ensures r[a] != r[b]
  {
    if a < index && b < index {
      assert r[a] == ids[a];
      assert r[b] == ids[b];
    } else if a < index {
      assert b >= index;
      assert b + 1 < |ids|;
      assert a < b + 1;
      assert r[a] == ids[a];
      assert r[b] == ids[b + 1];
    } else {
      assert a + 1 < b + 1 < |ids|;
      assert r[a] == ids[a + 1];
      assert r[b] == ids[b + 1];
    }
  }
}

function ChildAt(store: seq<Slot>, parent: Id, index: nat, asAttr: bool): Id
  requires parent < |store|
  requires asAttr ==> index < |store[parent].attributeIds|
  requires !asAttr ==> index < |store[parent].childIds|
  ensures asAttr ==> ChildAt(store, parent, index, asAttr) == store[parent].attributeIds[index]
  ensures !asAttr ==> ChildAt(store, parent, index, asAttr) == store[parent].childIds[index]
{
  if asAttr then store[parent].attributeIds[index]
  else store[parent].childIds[index]
}

lemma ChildAtOk(store: seq<Slot>, parent: Id, index: nat, asAttr: bool)
  requires WellFormedStore(store)
  requires parent < |store| && store[parent].kind == Element
  requires asAttr ==> index < |store[parent].attributeIds|
  requires !asAttr ==> index < |store[parent].childIds|
  ensures var child := ChildAt(store, parent, index, asAttr);
    child < |store| &&
    store[child].parent == Some(parent) &&
    store[child].depth == store[parent].depth + 1 &&
    child != parent &&
    !IsSelfOrAncestor(store, child, parent) &&
    (asAttr ==> store[child].kind == Attribute) &&
    (!asAttr ==> store[child].kind != Attribute)
{
  var child := ChildAt(store, parent, index, asAttr);
  assert KidsOk(store, parent);
  if asAttr {
    assert child == store[parent].attributeIds[index];
    assert store[child].kind == Attribute;
    assert store[child].parent == Some(parent);
    assert store[child].depth == store[parent].depth + 1;
  } else {
    assert child == store[parent].childIds[index];
    assert store[child].kind != Attribute;
    assert store[child].parent == Some(parent);
    assert store[child].depth == store[parent].depth + 1;
  }
  ParentNotUnder(store, child);
}

// Unlink the child at index. Its subtree is rebased so the root has
// depth 0 and parent null. §9.1 gives a node one parent.
function DetachAt(store: seq<Slot>, parent: Id, index: nat, asAttr: bool): seq<Slot>
  requires WellFormedStore(store)
  requires parent < |store| && store[parent].kind == Element
  requires asAttr ==> index < |store[parent].attributeIds|
  requires !asAttr ==> index < |store[parent].childIds|
  ensures WellFormedStore(DetachAt(store, parent, index, asAttr))
  ensures |DetachAt(store, parent, index, asAttr)| == |store|
  ensures DetachAt(store, parent, index, asAttr)[ChildAt(store, parent, index, asAttr)].parent.None?
  ensures DetachAt(store, parent, index, asAttr)[ChildAt(store, parent, index, asAttr)].depth == 0
  ensures DetachAt(store, parent, index, asAttr)[parent].depth == store[parent].depth
  ensures DetachAt(store, parent, index, asAttr)[parent].parent == store[parent].parent
  ensures DetachAt(store, parent, index, asAttr)[parent].kind == Element
  ensures asAttr ==>
    DetachAt(store, parent, index, asAttr)[parent].attributeIds ==
      DropAt(store[parent].attributeIds, index) &&
    DetachAt(store, parent, index, asAttr)[parent].childIds == store[parent].childIds
  ensures !asAttr ==>
    DetachAt(store, parent, index, asAttr)[parent].childIds ==
      DropAt(store[parent].childIds, index) &&
    DetachAt(store, parent, index, asAttr)[parent].attributeIds == store[parent].attributeIds
  ensures forall j: nat {:trigger DetachAt(store, parent, index, asAttr)[j].kind} | j < |store| ::
    DetachAt(store, parent, index, asAttr)[j].kind == store[j].kind &&
    DetachAt(store, parent, index, asAttr)[j].name == store[j].name &&
    DetachAt(store, parent, index, asAttr)[j].value == store[j].value &&
    DetachAt(store, parent, index, asAttr)[j].inScopeNamespaces == store[j].inScopeNamespaces
  ensures forall j: nat {:trigger DetachAt(store, parent, index, asAttr)[j].parent} |
      j < |store| && j != ChildAt(store, parent, index, asAttr) ::
    DetachAt(store, parent, index, asAttr)[j].parent == store[j].parent
  ensures forall j: nat {:trigger DetachAt(store, parent, index, asAttr)[j].childIds} |
      j < |store| && j != parent ::
    DetachAt(store, parent, index, asAttr)[j].childIds == store[j].childIds &&
    DetachAt(store, parent, index, asAttr)[j].attributeIds == store[j].attributeIds
  ensures forall j: nat {:trigger DetachAt(store, parent, index, asAttr)[j]} |
      j < |store| && !IsSelfOrAncestor(store, ChildAt(store, parent, index, asAttr), j) && j != parent ::
    DetachAt(store, parent, index, asAttr)[j] == store[j]
{
  ChildAtOk(store, parent, index, asAttr);
  var child := ChildAt(store, parent, index, asAttr);
  var delta := store[child].depth;
  AllDeeper(store, child);
  assert forall j: nat {:trigger IsSelfOrAncestor(store, child, j)} | j < |store| ::
    IsSelfOrAncestor(store, child, j) ==> store[j].depth >= delta;
  var mapped := MapStore(store, child, delta, false);
  var s1 := mapped[child := mapped[child].(parent := None)];
  var pslot := s1[parent];
  var p2 :=
    if asAttr then pslot.(attributeIds := DropAt(pslot.attributeIds, index))
    else pslot.(childIds := DropAt(pslot.childIds, index));
  var s2 := s1[parent := p2];
  assert parent != child;
  assert !IsSelfOrAncestor(store, child, parent);
  assert store[child].depth == delta;
  assert MappedDepth(store, child, delta, false, child) == 0;
  assert MappedDepth(store, child, delta, false, parent) == store[parent].depth;
  assert s1[parent] == mapped[parent];
  assert mapped[parent].childIds == store[parent].childIds;
  assert mapped[parent].attributeIds == store[parent].attributeIds;
  assert pslot == mapped[parent];
  assert s2[parent] == p2;
  forall k: nat | k < |store|
    ensures s2[k].depth == MappedDepth(store, child, delta, false, k)
    ensures s2[k].kind == store[k].kind
    ensures s2[k].name == store[k].name
    ensures s2[k].value == store[k].value
    ensures s2[k].inScopeNamespaces == store[k].inScopeNamespaces
    ensures k == child ==> s2[k].parent.None?
    ensures k != child ==> s2[k].parent == store[k].parent
    ensures k != parent ==>
      s2[k].childIds == store[k].childIds && s2[k].attributeIds == store[k].attributeIds
    ensures !IsSelfOrAncestor(store, child, k) && k != parent ==> s2[k] == store[k]
    ensures k == parent && asAttr ==>
      s2[k].attributeIds == DropAt(store[parent].attributeIds, index) &&
      s2[k].childIds == store[parent].childIds
    ensures k == parent && !asAttr ==>
      s2[k].childIds == DropAt(store[parent].childIds, index) &&
      s2[k].attributeIds == store[parent].attributeIds
  {
    assert SlotAgrees(mapped[k], store[k], MappedDepth(store, child, delta, false, k));
    if k == child {
      assert s1[k].depth == mapped[k].depth;
      assert s1[k].kind == mapped[k].kind;
      assert s1[k].name == mapped[k].name;
      assert s1[k].value == mapped[k].value;
      assert s1[k].inScopeNamespaces == mapped[k].inScopeNamespaces;
      assert s1[k].childIds == mapped[k].childIds;
      assert s1[k].attributeIds == mapped[k].attributeIds;
      assert s1[k].parent.None?;
      assert s2[k] == s1[k];
    } else if k == parent {
      assert s1[k] == mapped[k];
      assert s2[k] == p2;
      assert p2.depth == mapped[k].depth;
      assert p2.kind == mapped[k].kind;
      assert p2.name == mapped[k].name;
      assert p2.value == mapped[k].value;
      assert p2.parent == mapped[k].parent;
      assert p2.inScopeNamespaces == mapped[k].inScopeNamespaces;
      if asAttr {
        assert p2.attributeIds == DropAt(pslot.attributeIds, index);
        assert p2.childIds == pslot.childIds;
        assert pslot.attributeIds == store[parent].attributeIds;
        assert pslot.childIds == store[parent].childIds;
      } else {
        assert p2.childIds == DropAt(pslot.childIds, index);
        assert p2.attributeIds == pslot.attributeIds;
        assert pslot.childIds == store[parent].childIds;
        assert pslot.attributeIds == store[parent].attributeIds;
      }
    } else {
      assert s1[k] == mapped[k];
      assert s2[k] == mapped[k];
      assert mapped[k].childIds == store[k].childIds;
      assert mapped[k].attributeIds == store[k].attributeIds;
      if !IsSelfOrAncestor(store, child, k) {
        assert MappedDepth(store, child, delta, false, k) == store[k].depth;
        assert mapped[k].depth == store[k].depth;
        assert mapped[k].kind == store[k].kind;
        assert mapped[k].name == store[k].name;
        assert mapped[k].value == store[k].value;
        assert mapped[k].parent == store[k].parent;
        assert mapped[k].inScopeNamespaces == store[k].inScopeNamespaces;
        assert mapped[k] == store[k];
      }
    }
  }
  assert asAttr ==>
    s2[parent].attributeIds == DropAt(store[parent].attributeIds, index) &&
    s2[parent].childIds == store[parent].childIds;
  assert !asAttr ==>
    s2[parent].childIds == DropAt(store[parent].childIds, index) &&
    s2[parent].attributeIds == store[parent].attributeIds;
  assert s2[child].depth == 0;
  assert s2[parent].depth == store[parent].depth;
  assert s2[parent].kind == Element;
  forall k: nat | k < |store|
    ensures IsSelfOrAncestor(store, child, k) ==>
      s2[k].depth == store[k].depth - delta
    ensures !IsSelfOrAncestor(store, child, k) ==>
      s2[k].depth == store[k].depth
  {
    assert s2[k].depth == MappedDepth(store, child, delta, false, k);
    if IsSelfOrAncestor(store, child, k) {
      assert store[k].depth >= delta;
      assert MappedDepth(store, child, delta, false, k) == store[k].depth - delta;
    } else {
      assert MappedDepth(store, child, delta, false, k) == store[k].depth;
    }
  }
  forall j: nat | j < |store|
    ensures ChainOk(s2, j)
  {
    ChainFinal(store, s2, child, delta, false, None, j);
  }
  ProveKidsDetach(store, s2, parent, child, index, asAttr);
  forall j: nat | j < |store|
    ensures ShapeOk(s2[j])
    ensures ParentListed(s2, j)
  {
    ProveShapeDetach(store, s2, parent, child, index, asAttr, j);
  }
  s2
}

lemma ProveKidsDetach(orig: seq<Slot>, s2: seq<Slot>, parent: Id, child: Id, index: nat, asAttr: bool)
  requires WellFormedStore(orig)
  requires parent < |orig| && child < |orig| && |s2| == |orig|
  requires orig[parent].kind == Element
  requires orig[child].parent == Some(parent)
  requires !IsSelfOrAncestor(orig, child, parent)
  requires child != parent
  requires asAttr ==> orig[child].kind == Attribute
  requires !asAttr ==> orig[child].kind != Attribute
  requires var delta := orig[child].depth;
    s2[child].depth == 0 &&
    s2[parent].depth == orig[parent].depth &&
    orig[child].depth == orig[parent].depth + 1 &&
    (forall k: nat {:trigger s2[k].depth} | k < |orig| && IsSelfOrAncestor(orig, child, k) ::
      orig[k].depth >= delta && s2[k].depth == orig[k].depth - delta) &&
    (forall k: nat {:trigger s2[k].depth} | k < |orig| && !IsSelfOrAncestor(orig, child, k) ::
      s2[k].depth == orig[k].depth)
  requires forall k: nat {:trigger s2[k].kind} | k < |orig| ::
    s2[k].kind == orig[k].kind &&
    (k == child ==> s2[k].parent.None?) &&
    (k != child ==> s2[k].parent == orig[k].parent)
  requires forall k: nat {:trigger s2[k].childIds} | k < |orig| && k != parent ::
    s2[k].childIds == orig[k].childIds && s2[k].attributeIds == orig[k].attributeIds
  requires asAttr ==> index < |orig[parent].attributeIds|
  requires !asAttr ==> index < |orig[parent].childIds|
  requires asAttr ==> child == orig[parent].attributeIds[index]
  requires !asAttr ==> child == orig[parent].childIds[index]
  requires asAttr ==> s2[parent].attributeIds == DropAt(orig[parent].attributeIds, index)
  requires asAttr ==> s2[parent].childIds == orig[parent].childIds
  requires !asAttr ==> s2[parent].childIds == DropAt(orig[parent].childIds, index)
  requires !asAttr ==> s2[parent].attributeIds == orig[parent].attributeIds
  ensures forall j: nat {:trigger KidsOk(s2, j)} | j < |orig| :: KidsOk(s2, j)
{
  var delta := orig[child].depth;
  forall j: nat | j < |orig|
    ensures KidsOk(s2, j)
  {
    assert KidsOk(orig, j);
    if j != parent {
      assert s2[j].childIds == orig[j].childIds;
      assert s2[j].attributeIds == orig[j].attributeIds;
      ParentElsewhere(orig, j, child);
      var kids := s2[j].childIds;
      forall i | 0 <= i < |kids|
        ensures kids[i] < |s2|
        ensures s2[kids[i]].kind != Attribute
        ensures s2[kids[i]].parent == Some(j)
        ensures s2[kids[i]].depth == s2[j].depth + 1
      {
        var c := kids[i];
        assert c == orig[j].childIds[i];
        assert c < |orig|;
        assert orig[c].kind != Attribute;
        assert orig[c].parent == Some(j);
        assert orig[c].depth == orig[j].depth + 1;
        IndexMiss(kids, child, i);
        assert c != child;
        assert s2[c].kind == orig[c].kind;
        assert s2[c].parent == orig[c].parent;
        if IsSelfOrAncestor(orig, child, j) {
          ChildInSubtree(orig, child, j, c);
          assert IsSelfOrAncestor(orig, child, c);
          assert orig[c].depth >= delta && orig[j].depth >= delta;
          assert s2[c].depth == orig[c].depth - delta;
          assert s2[j].depth == orig[j].depth - delta;
          assert orig[c].depth - delta == orig[j].depth - delta + 1;
        } else {
          ChildNotInSubtree(orig, child, j, c);
          assert !IsSelfOrAncestor(orig, child, c);
          assert s2[c].depth == orig[c].depth;
          assert s2[j].depth == orig[j].depth;
        }
        assert s2[c].depth == s2[j].depth + 1;
      }
      var attrs := s2[j].attributeIds;
      forall i | 0 <= i < |attrs|
        ensures attrs[i] < |s2|
        ensures s2[attrs[i]].kind == Attribute
        ensures s2[attrs[i]].parent == Some(j)
        ensures s2[attrs[i]].depth == s2[j].depth + 1
      {
        var a := attrs[i];
        assert a == orig[j].attributeIds[i];
        assert a < |orig|;
        assert orig[a].kind == Attribute;
        assert orig[a].parent == Some(j);
        assert orig[a].depth == orig[j].depth + 1;
        IndexMiss(attrs, child, i);
        assert a != child;
        assert s2[a].kind == orig[a].kind;
        assert s2[a].parent == orig[a].parent;
        if IsSelfOrAncestor(orig, child, j) {
          ChildInSubtree(orig, child, j, a);
          assert IsSelfOrAncestor(orig, child, a);
          assert orig[a].depth >= delta && orig[j].depth >= delta;
          assert s2[a].depth == orig[a].depth - delta;
          assert s2[j].depth == orig[j].depth - delta;
          assert orig[a].depth - delta == orig[j].depth - delta + 1;
        } else {
          ChildNotInSubtree(orig, child, j, a);
          assert !IsSelfOrAncestor(orig, child, a);
          assert s2[a].depth == orig[a].depth;
          assert s2[j].depth == orig[j].depth;
        }
        assert s2[a].depth == s2[j].depth + 1;
      }
      assert forall a, b | 0 <= a < b < |kids| :: kids[a] != kids[b];
      assert forall a, b | 0 <= a < b < |attrs| :: attrs[a] != attrs[b];
      if s2[j].kind != Element {
        assert orig[j].childIds == [];
        assert orig[j].attributeIds == [];
      }
    } else if asAttr {
      assert s2[j].kind == Element;
      assert s2[j].childIds == orig[j].childIds;
      var kids := s2[j].childIds;
      forall i | 0 <= i < |kids|
        ensures kids[i] < |s2|
        ensures s2[kids[i]].kind != Attribute
        ensures s2[kids[i]].parent == Some(j)
        ensures s2[kids[i]].depth == s2[j].depth + 1
      {
        var c := kids[i];
        assert c == orig[j].childIds[i];
        assert c < |orig|;
        assert orig[c].kind != Attribute;
        assert orig[c].parent == Some(j);
        assert orig[c].depth == orig[j].depth + 1;
        assert orig[child].kind == Attribute;
        assert c != child;
        ChildNotInSubtree(orig, child, parent, c);
        assert !IsSelfOrAncestor(orig, child, c);
        assert s2[c].kind == orig[c].kind;
        assert s2[c].parent == orig[c].parent;
        assert s2[c].depth == orig[c].depth;
        assert s2[j].depth == orig[j].depth;
      }
      var prev := orig[j].attributeIds;
      var attrs := s2[j].attributeIds;
      assert attrs == DropAt(prev, index);
      assert forall a, b | 0 <= a < b < |prev| :: prev[a] != prev[b];
      UniqueAfterDrop(prev, index);
      forall i | 0 <= i < |attrs|
        ensures attrs[i] < |s2|
        ensures s2[attrs[i]].kind == Attribute
        ensures s2[attrs[i]].parent == Some(j)
        ensures s2[attrs[i]].depth == s2[j].depth + 1
      {
        var a := attrs[i];
        assert prev[index] == child;
        if i < index {
          assert a == prev[i];
          assert prev[i] != prev[index];
        } else {
          assert i + 1 < |prev|;
          assert a == prev[i + 1];
          assert index < i + 1;
          assert prev[index] != prev[i + 1];
        }
        assert a != child;
        assert a < |orig|;
        assert orig[a].kind == Attribute;
        assert orig[a].parent == Some(j);
        assert orig[a].depth == orig[j].depth + 1;
        ChildNotInSubtree(orig, child, parent, a);
        assert !IsSelfOrAncestor(orig, child, a);
        assert s2[a].kind == orig[a].kind;
        assert s2[a].parent == orig[a].parent;
        assert s2[a].depth == orig[a].depth;
        assert s2[j].depth == orig[j].depth;
      }
      assert forall a, b | 0 <= a < b < |kids| :: kids[a] != kids[b];
      assert forall a, b | 0 <= a < b < |attrs| :: attrs[a] != attrs[b];
    } else {
      assert s2[j].kind == Element;
      assert s2[j].attributeIds == orig[j].attributeIds;
      var attrs := s2[j].attributeIds;
      forall i | 0 <= i < |attrs|
        ensures attrs[i] < |s2|
        ensures s2[attrs[i]].kind == Attribute
        ensures s2[attrs[i]].parent == Some(j)
        ensures s2[attrs[i]].depth == s2[j].depth + 1
      {
        var a := attrs[i];
        assert a == orig[j].attributeIds[i];
        assert a < |orig|;
        assert orig[a].kind == Attribute;
        assert orig[a].parent == Some(j);
        assert orig[a].depth == orig[j].depth + 1;
        assert orig[child].kind != Attribute;
        assert a != child;
        ChildNotInSubtree(orig, child, parent, a);
        assert !IsSelfOrAncestor(orig, child, a);
        assert s2[a].kind == orig[a].kind;
        assert s2[a].parent == orig[a].parent;
        assert s2[a].depth == orig[a].depth;
        assert s2[j].depth == orig[j].depth;
      }
      var prev := orig[j].childIds;
      var kids := s2[j].childIds;
      assert kids == DropAt(prev, index);
      assert forall a, b | 0 <= a < b < |prev| :: prev[a] != prev[b];
      UniqueAfterDrop(prev, index);
      forall i | 0 <= i < |kids|
        ensures kids[i] < |s2|
        ensures s2[kids[i]].kind != Attribute
        ensures s2[kids[i]].parent == Some(j)
        ensures s2[kids[i]].depth == s2[j].depth + 1
      {
        var c := kids[i];
        assert prev[index] == child;
        if i < index {
          assert c == prev[i];
          assert prev[i] != prev[index];
        } else {
          assert i + 1 < |prev|;
          assert c == prev[i + 1];
          assert index < i + 1;
          assert prev[index] != prev[i + 1];
        }
        assert c != child;
        assert c < |orig|;
        assert orig[c].kind != Attribute;
        assert orig[c].parent == Some(j);
        assert orig[c].depth == orig[j].depth + 1;
        ChildNotInSubtree(orig, child, parent, c);
        assert !IsSelfOrAncestor(orig, child, c);
        assert s2[c].kind == orig[c].kind;
        assert s2[c].parent == orig[c].parent;
        assert s2[c].depth == orig[c].depth;
        assert s2[j].depth == orig[j].depth;
      }
      assert forall a, b | 0 <= a < b < |kids| :: kids[a] != kids[b];
      assert forall a, b | 0 <= a < b < |attrs| :: attrs[a] != attrs[b];
    }
  }
}

lemma ProveShapeDetach(
  orig: seq<Slot>, s2: seq<Slot>, parent: Id, child: Id, index: nat, asAttr: bool, j: nat
)
  requires WellFormedStore(orig)
  requires parent < |orig| && child < |orig| && j < |orig| && |s2| == |orig|
  requires orig[parent].kind == Element
  requires orig[child].parent == Some(parent)
  requires child != parent
  requires forall k: nat {:trigger s2[k].kind} | k < |orig| ::
    s2[k].kind == orig[k].kind &&
    s2[k].name == orig[k].name &&
    s2[k].value == orig[k].value &&
    s2[k].inScopeNamespaces == orig[k].inScopeNamespaces &&
    (k == child ==> s2[k].parent.None?) &&
    (k != child ==> s2[k].parent == orig[k].parent)
  requires forall k: nat {:trigger s2[k].childIds} | k < |orig| && k != parent ::
    s2[k].childIds == orig[k].childIds && s2[k].attributeIds == orig[k].attributeIds
  requires asAttr ==> index < |orig[parent].attributeIds|
  requires !asAttr ==> index < |orig[parent].childIds|
  requires asAttr ==> child == orig[parent].attributeIds[index]
  requires !asAttr ==> child == orig[parent].childIds[index]
  requires asAttr ==> s2[parent].attributeIds == DropAt(orig[parent].attributeIds, index)
  requires asAttr ==> s2[parent].childIds == orig[parent].childIds
  requires !asAttr ==> s2[parent].childIds == DropAt(orig[parent].childIds, index)
  requires !asAttr ==> s2[parent].attributeIds == orig[parent].attributeIds
  ensures ShapeOk(s2[j])
  ensures ParentListed(s2, j)
{
  assert s2[j].kind == orig[j].kind;
  assert s2[j].name == orig[j].name;
  assert s2[j].value == orig[j].value;
  assert s2[j].inScopeNamespaces == orig[j].inScopeNamespaces;
  if j == parent {
    assert s2[j].kind == Element;
    assert orig[j].name.Some? && orig[j].value == "";
    assert s2[j].name.Some? && s2[j].value == "";
    ShapeElement(s2[j]);
  } else {
    assert s2[j].childIds == orig[j].childIds;
    assert s2[j].attributeIds == orig[j].attributeIds;
    ShapeCopy(orig[j], s2[j]);
  }
  if s2[j].parent.None? {
  } else {
    var p := s2[j].parent.value;
    assert j != child;
    assert s2[j].parent == orig[j].parent;
    assert ParentListed(orig, j);
    assert p < |s2|;
    assert Listed(orig[p].childIds, j) || Listed(orig[p].attributeIds, j);
    if p != parent {
      assert s2[p].childIds == orig[p].childIds;
      assert s2[p].attributeIds == orig[p].attributeIds;
      if Listed(orig[p].childIds, j) {
        assert Listed(s2[p].childIds, j);
      } else {
        assert Listed(orig[p].attributeIds, j);
        assert Listed(s2[p].attributeIds, j);
      }
    } else if Listed(orig[parent].childIds, j) {
      var prev := orig[parent].childIds;
      var i :| 0 <= i < |prev| && prev[i] == j;
      if asAttr {
        assert s2[parent].childIds == prev;
        assert Listed(s2[parent].childIds, j);
      } else {
        var now := s2[parent].childIds;
        assert now == DropAt(prev, index);
        if i == index {
          assert prev[index] == child;
          assert j == child;
          assert false;
        } else if i < index {
          assert now[i] == prev[i];
          assert now[i] == j;
        } else {
          assert i >= index + 1;
          assert now[i - 1] == prev[i];
          assert now[i - 1] == j;
        }
        assert Listed(now, j);
      }
    } else {
      assert Listed(orig[parent].attributeIds, j);
      var prev := orig[parent].attributeIds;
      var i :| 0 <= i < |prev| && prev[i] == j;
      if !asAttr {
        assert s2[parent].attributeIds == prev;
        assert Listed(s2[parent].attributeIds, j);
      } else {
        var now := s2[parent].attributeIds;
        assert now == DropAt(prev, index);
        if i == index {
          assert prev[index] == child;
          assert j == child;
          assert false;
        } else if i < index {
          assert now[i] == prev[i];
          assert now[i] == j;
        } else {
          assert i >= index + 1;
          assert now[i - 1] == prev[i];
          assert now[i - 1] == j;
        }
        assert Listed(now, j);
      }
    }
  }
}

lemma FreshNotAncestor(store: seq<Slot>, bound: nat, root: Id, node: Id)
  requires WellFormedStore(store)
  requires bound <= root < |store| && node < bound
  requires forall j: nat {:trigger store[j].parent} | j < bound && store[j].parent.Some? ::
    store[j].parent.value < bound
  ensures !IsSelfOrAncestor(store, root, node)
  decreases store[node].depth
{
  if node == root {
    assert node < bound <= root;
    assert false;
  } else if store[node].parent.Some? && IsSelfOrAncestor(store, root, node) {
    var p := store[node].parent.value;
    assert p < bound;
    FreshNotAncestor(store, bound, root, p);
    assert false;
  }
}

lemma PrefixClosed(acc0: seq<Slot>, acc: seq<Slot>)
  requires WellFormedStore(acc0) && WellFormedStore(acc)
  requires |acc0| <= |acc|
  requires forall j: nat {:trigger acc[j]} | j < |acc0| :: acc[j] == acc0[j]
  ensures forall j: nat {:trigger acc[j].parent} | j < |acc0| && acc[j].parent.Some? ::
    acc[j].parent.value < |acc0|
{
  forall j: nat | j < |acc0| && acc[j].parent.Some?
    ensures acc[j].parent.value < |acc0|
  {
    assert acc0[j] == acc[j];
    assert ChainOk(acc0, j);
    assert acc0[j].parent.value < |acc0|;
  }
}

function DepthGap(shape: seq<Slot>, id: Id): nat
  requires id < |shape|
{
  MaxDepthGe(shape, id);
  MaxDepth(shape) - shape[id].depth
}

function GapBelow(shape: seq<Slot>, parentDepth: nat): nat
  requires parentDepth < MaxDepth(shape)
{
  MaxDepth(shape) - parentDepth - 1
}

lemma HasRoom(shape: seq<Slot>, id: Id)
  requires WellFormedStore(shape) && id < |shape|
  requires |shape[id].childIds| > 0 || |shape[id].attributeIds| > 0
  ensures shape[id].depth < MaxDepth(shape)
{
  assert KidsOk(shape, id);
  if |shape[id].childIds| > 0 {
    var c := shape[id].childIds[0];
    assert shape[c].depth == shape[id].depth + 1;
    MaxDepthGe(shape, c);
  } else {
    var a := shape[id].attributeIds[0];
    assert shape[a].depth == shape[id].depth + 1;
    MaxDepthGe(shape, a);
  }
}

lemma HasRoomOrEmpty(shape: seq<Slot>, id: Id)
  requires WellFormedStore(shape) && id < |shape|
  ensures |shape[id].childIds| > 0 || |shape[id].attributeIds| > 0 ==>
    shape[id].depth < MaxDepth(shape)
{
  if |shape[id].childIds| > 0 || |shape[id].attributeIds| > 0 {
    HasRoom(shape, id);
  }
}

lemma CloneOk(s: Slot)
  requires ShapeOk(s) && s.kind != Element
  ensures var slot := Slot(s.kind, s.name, s.value, None, [], [], s.inScopeNamespaces, 0);
    ShapeOk(slot)
{
  var slot := Slot(s.kind, s.name, s.value, None, [], [], s.inScopeNamespaces, 0);
  match s.kind
  case Element =>
  case Attribute =>
    assert s.name.Some? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
  case Text =>
    assert s.name.None? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
  case Comment =>
    assert s.name.None? && s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
  case ProcessingInstruction =>
    assert s.childIds == [] && s.attributeIds == [] && s.inScopeNamespaces == [];
}

function AllocLeaf(store: seq<Slot>, s: Slot): (seq<Slot>, Id)
  requires WellFormedStore(store)
  requires ShapeOk(s) && s.kind != Element
  ensures var (store', id) := AllocLeaf(store, s);
    WellFormedStore(store') &&
    id == |store| &&
    store'[id] == Slot(s.kind, s.name, s.value, None, [], [], s.inScopeNamespaces, 0) &&
    (forall j: nat {:trigger store'[j]} | j < |store| :: store'[j] == store[j])
{
  var slot := Slot(s.kind, s.name, s.value, None, [], [], s.inScopeNamespaces, 0);
  CloneOk(s);
  Alloc(store, slot)
}

function LinkCopy(acc: seq<Slot>, parentId: Id, nid: Id, asAttr: bool): seq<Slot>
  requires WellFormedStore(acc)
  requires parentId < |acc| && nid < |acc| && parentId != nid
  requires acc[parentId].kind == Element
  requires acc[parentId].parent.None?
  requires acc[nid].parent.None?
  requires asAttr ==> acc[nid].kind == Attribute
  requires !asAttr ==> acc[nid].kind != Attribute
  ensures WellFormedStore(LinkCopy(acc, parentId, nid, asAttr))
  ensures |LinkCopy(acc, parentId, nid, asAttr)| == |acc|
  ensures LinkCopy(acc, parentId, nid, asAttr)[parentId].parent.None?
  ensures LinkCopy(acc, parentId, nid, asAttr)[parentId].kind == Element
  ensures LinkCopy(acc, parentId, nid, asAttr)[parentId].depth == acc[parentId].depth
  ensures LinkCopy(acc, parentId, nid, asAttr)[parentId].name == acc[parentId].name
  ensures LinkCopy(acc, parentId, nid, asAttr)[parentId].value == acc[parentId].value
  ensures LinkCopy(acc, parentId, nid, asAttr)[parentId].inScopeNamespaces ==
    acc[parentId].inScopeNamespaces
  ensures forall j: nat {:trigger LinkCopy(acc, parentId, nid, asAttr)[j]} |
      j < |acc| && !IsSelfOrAncestor(acc, nid, j) && j != parentId ::
    LinkCopy(acc, parentId, nid, asAttr)[j] == acc[j]
{
  DetachedNotUnder(acc, nid, parentId);
  var index := if asAttr then |acc[parentId].attributeIds| else |acc[parentId].childIds|;
  Attach(acc, parentId, index, nid, asAttr)
}

function CopySeq(
  shape: seq<Slot>, acc: seq<Slot>, ids: seq<Id>,
  parentId: Id, parentDepth: nat, asAttr: bool
): seq<Slot>
  requires WellFormedStore(shape) && WellFormedStore(acc)
  requires parentId < |acc|
  requires acc[parentId].kind == Element
  requires acc[parentId].parent.None?
  requires parentDepth < MaxDepth(shape)
  requires forall i | 0 <= i < |ids| ::
    ids[i] < |shape| &&
    shape[ids[i]].depth == parentDepth + 1 &&
    (asAttr ==> shape[ids[i]].kind == Attribute) &&
    (!asAttr ==> shape[ids[i]].kind != Attribute)
  ensures WellFormedStore(CopySeq(shape, acc, ids, parentId, parentDepth, asAttr))
  ensures |CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)| >= |acc|
  ensures parentId < |CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)|
  ensures CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)[parentId].parent.None?
  ensures CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)[parentId].kind == Element
  ensures CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)[parentId].depth ==
    acc[parentId].depth
  ensures CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)[parentId].name ==
    acc[parentId].name
  ensures CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)[parentId].value ==
    acc[parentId].value
  ensures CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)[parentId].inScopeNamespaces ==
    acc[parentId].inScopeNamespaces
  ensures forall j: nat {:trigger CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)[j]} |
      j < |acc| && j != parentId ::
    CopySeq(shape, acc, ids, parentId, parentDepth, asAttr)[j] == acc[j]
  decreases GapBelow(shape, parentDepth), |ids|
{
  if |ids| == 0 then acc
  else
    var pair := HeapDeepCopy(shape, acc, ids[0]);
    var acc1 := pair.0;
    var nid := pair.1;
    assert shape[ids[0]].depth == parentDepth + 1;
    assert DepthGap(shape, ids[0]) == GapBelow(shape, parentDepth);
    assert |acc| <= nid < |acc1|;
    assert parentId < |acc| <= nid;
    assert parentId != nid;
    assert forall j: nat | j < |acc| :: acc1[j] == acc[j];
    assert acc1[parentId] == acc[parentId];
    assert acc1[parentId].parent.None?;
    assert acc1[parentId].kind == Element;
    assert acc1[nid].parent.None?;
    assert acc1[nid].kind == shape[ids[0]].kind;
    PrefixClosed(acc, acc1);
    FreshNotAncestor(acc1, |acc|, nid, parentId);
    var acc2 := LinkCopy(acc1, parentId, nid, asAttr);
    assert acc2[parentId].parent.None?;
    assert acc2[parentId].kind == Element;
    assert acc2[parentId].depth == acc1[parentId].depth;
    assert acc1[parentId].depth == acc[parentId].depth;
    forall j: nat | j < |acc| && j != parentId
      ensures acc2[j] == acc[j]
    {
      FreshNotAncestor(acc1, |acc|, nid, j);
      assert !IsSelfOrAncestor(acc1, nid, j);
      assert acc2[j] == acc1[j];
      assert acc1[j] == acc[j];
    }
    var rest := CopySeq(shape, acc2, ids[1..], parentId, parentDepth, asAttr);
    forall j: nat | j < |acc| && j != parentId
      ensures rest[j] == acc[j]
    {
      assert j < |acc2|;
      assert rest[j] == acc2[j];
    }
    rest
}

function HeapDeepCopy(shape: seq<Slot>, acc: seq<Slot>, id: Id): (seq<Slot>, Id)
  requires WellFormedStore(shape) && WellFormedStore(acc) && id < |shape|
  ensures var (acc', nid) := HeapDeepCopy(shape, acc, id);
    WellFormedStore(acc') &&
    |acc| <= nid < |acc'| &&
    acc'[nid].parent.None? &&
    acc'[nid].depth == 0 &&
    acc'[nid].kind == shape[id].kind &&
    acc'[nid].name == shape[id].name &&
    acc'[nid].value == shape[id].value &&
    acc'[nid].inScopeNamespaces == shape[id].inScopeNamespaces &&
    (forall j: nat {:trigger acc'[j]} | j < |acc| :: acc'[j] == acc[j])
  decreases DepthGap(shape, id), 0
{
  MaxDepthGe(shape, id);
  HasRoomOrEmpty(shape, id);
  if shape[id].kind != Element then
    AllocLeaf(acc, shape[id])
  else
    assert shape[id].name.Some?;
    var pair := AddElementSlot(acc, shape[id].name.value, shape[id].inScopeNamespaces);
    var acc1 := pair.0;
    var nid := pair.1;
    assert nid == |acc|;
    assert acc1[nid].parent.None?;
    assert acc1[nid].depth == 0;
    assert acc1[nid].kind == Element;
    assert acc1[nid].name == shape[id].name;
    assert acc1[nid].value == "";
    assert acc1[nid].inScopeNamespaces == shape[id].inScopeNamespaces;
    var kids := shape[id].childIds;
    var acc2 :=
      if |kids| == 0 then acc1
      else
        assert shape[id].depth < MaxDepth(shape);
        assert KidsOk(shape, id);
        CopySeq(shape, acc1, kids, nid, shape[id].depth, false);
    var attrs := shape[id].attributeIds;
    var acc3 :=
      if |attrs| == 0 then acc2
      else
        assert shape[id].depth < MaxDepth(shape);
        assert KidsOk(shape, id);
        CopySeq(shape, acc2, attrs, nid, shape[id].depth, true);
    assert acc3[nid].parent.None?;
    assert acc3[nid].depth == 0;
    assert acc3[nid].kind == Element;
    assert acc3[nid].name == shape[id].name;
    assert acc3[nid].value == shape[id].value;
    assert acc3[nid].inScopeNamespaces == shape[id].inScopeNamespaces;
    forall j: nat | j < |acc|
      ensures acc3[j] == acc[j]
    {
      assert j != nid;
      if |kids| == 0 && |attrs| == 0 {
        assert acc3 == acc1;
        assert acc1[j] == acc[j];
      }
    }
    (acc3, nid)
}

}

