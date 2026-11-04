// XDM Reference Model — dafny/Xdm.dfy
//
// Formal specification of the shared E4X/XDM node model.
// This file contains no E4X-specific choices; it is the neutral reference layer.
//
// ROLE: sidecar test oracle, not the production runtime.
// The production E4X runtime uses DOM nodes (per DESIGN.md). lib/node-model.js
// (compiled from this file + E4xMutations.dfy) is a conformance test oracle for
// the DOM adapter layer.
//
// See E4xMutations.dfy for E4X-specific divergences (LocalNsBindings, mutations).

module Xdm {

  // ---- Primitive types ----

  // NodeId: stable identity key. Corresponds to XDM node identity.
  type NodeId = nat

  // Option<T>
  datatype Option<T> = None | Some(v: T)

  // QName: identity is (uri, localName). prefix is informational only and
  // MUST NOT be used in equality tests — always use QNamesMatch below.
  // WARNING: Dafny structural == on QName compares prefix too. Never use ==
  // directly on QName values anywhere in this spec.
  datatype QName = QName(uri: string, localName: string, prefix: string)

  // The only approved equality predicate for QName identity.
  // Consistent with Namespaces in XML 1.0 §2.3 and XDM xs:QName equality.
  predicate QNamesMatch(a: QName, b: QName) {
    a.uri == b.uri && a.localName == b.localName
  }

  // NamespaceBinding: a (prefix → uri) pair stored on a node.
  // prefix == "" is the default namespace.
  datatype NamespaceBinding = NSBinding(prefix: string, uri: string)

  // ---- Node data ----
  // Constructors are Xdm-prefixed to avoid collision with DOM globals
  // (Text, Comment, Element, ProcessingInstruction, Attr) in compiled JS output.
  // childIds / attrIds use the Id suffix to distinguish NodeId references from
  // DOM collection types (Node.childNodes, Element.attributes).

  datatype XdmNodeData =
    | XdmElemNode(
        name    : QName,
        childIds: seq<NodeId>,
        attrIds : seq<NodeId>,
        nsBind  : set<NamespaceBinding>,
        parent  : Option<NodeId>
      )
    | XdmAttrNode(name: QName, value: string, parent: Option<NodeId>)
    | XdmTextNode(value: string, parent: Option<NodeId>)
    | XdmCommentNode(value: string, parent: Option<NodeId>)
    | XdmPINode(target: string, content: string, parent: Option<NodeId>)

  // NodeStore: the whole tree without cyclic references in the datatype itself.
  type NodeStore = map<NodeId, XdmNodeData>

  // Helper: extract the parent pointer from any node variant.
  function NodeParent(n: XdmNodeData): Option<NodeId> {
    match n
    case XdmElemNode(_, _, _, _, p) => p
    case XdmAttrNode(_, _, p)       => p
    case XdmTextNode(_, p)          => p
    case XdmCommentNode(_, p)       => p
    case XdmPINode(_, _, p)         => p
  }

  // Helper: true iff nid appears in a seq<NodeId>.
  predicate InSeq(nid: NodeId, s: seq<NodeId>) {
    exists i | 0 <= i < |s| :: s[i] == nid
  }

  // ---- WellFormed sub-predicates ----

  // 1. RefsExist: every NodeId referenced in childIds, attrIds, or parent exists
  //    in the store.
  predicate RefsExist(store: NodeStore) {
    forall id <- store ::
      (NodeParent(store[id]).Some? ==> NodeParent(store[id]).v in store) &&
      (store[id].XdmElemNode? ==>
        (forall i | 0 <= i < |store[id].childIds| :: store[id].childIds[i] in store) &&
        (forall i | 0 <= i < |store[id].attrIds|  :: store[id].attrIds[i]  in store))
  }

  // 2. ParentConsistency: if B's parent is A, then B appears in A's childIds or attrIds.
  predicate ParentConsistency(store: NodeStore)
    requires RefsExist(store)
  {
    forall id <- store ::
      match NodeParent(store[id])
      case None    => true
      case Some(p) =>
        p in store && store[p].XdmElemNode? &&
        (InSeq(id, store[p].childIds) || InSeq(id, store[p].attrIds))
  }

  // 3. AttrsAreAttributes: every id in an element's attrIds maps to an XdmAttrNode.
  predicate AttrsAreAttributes(store: NodeStore)
    requires RefsExist(store)
  {
    forall id <- store ::
      store[id].XdmElemNode? ==>
        forall i | 0 <= i < |store[id].attrIds| ::
          store[store[id].attrIds[i]].XdmAttrNode?
  }

  // 4. ChildrenAreNonAttributes: no childId maps to an XdmAttrNode.
  predicate ChildrenAreNonAttributes(store: NodeStore)
    requires RefsExist(store)
  {
    forall id <- store ::
      store[id].XdmElemNode? ==>
        forall i | 0 <= i < |store[id].childIds| ::
          !store[store[id].childIds[i]].XdmAttrNode?
  }

  // 5. UniqueAttrNames: within an element, no two attrIds share a QName under QNamesMatch.
  predicate UniqueAttrNames(store: NodeStore)
    requires RefsExist(store)
    requires AttrsAreAttributes(store)
  {
    forall id <- store ::
      store[id].XdmElemNode? ==>
        forall i, j |
          0 <= i < j < |store[id].attrIds| ::
          !QNamesMatch(
            store[store[id].attrIds[i]].name,
            store[store[id].attrIds[j]].name)
  }

  // 6. ChildrenHaveCorrectParent: if c is in e's childIds, then c's parent is e.
  // Reverse direction of ParentConsistency. Together they make parent↔child pointers bijective.
  predicate ChildrenHaveCorrectParent(store: NodeStore)
    requires RefsExist(store)
  {
    forall e <- store, i |
      store[e].XdmElemNode? &&
      0 <= i < |store[e].childIds| ::
      NodeParent(store[store[e].childIds[i]]) == Some(e)
  }

  // 7. AttrsHaveCorrectParent: if a is in e's attrIds, then a's parent is e.
  predicate AttrsHaveCorrectParent(store: NodeStore)
    requires RefsExist(store)
  {
    forall e <- store, i |
      store[e].XdmElemNode? &&
      0 <= i < |store[e].attrIds| ::
      NodeParent(store[store[e].attrIds[i]]) == Some(e)
  }

  // 8. UniqueChildIds: within an element, no two childIds entries are the same node.
  // Needed to prove that removing a child at one index doesn't expose the same child
  // at another index.
  predicate UniqueChildIds(store: NodeStore)
    requires RefsExist(store)
  {
    forall e <- store ::
      store[e].XdmElemNode? ==>
        forall i, j | 0 <= i < j < |store[e].childIds| ::
          store[e].childIds[i] != store[e].childIds[j]
  }

  // Bundled predicate without the acyclicity check.
  // Required first so that AncestorCount can be defined before WellFormed.
  predicate WellFormed_NoDepth(store: NodeStore) {
    RefsExist(store) &&
    ParentConsistency(store) &&
    ChildrenHaveCorrectParent(store) &&
    AttrsHaveCorrectParent(store) &&
    AttrsAreAttributes(store) &&
    ChildrenAreNonAttributes(store) &&
    UniqueAttrNames(store) &&
    UniqueChildIds(store)
  }

  // ---- Acyclicity via fuel-bounded ancestor walk ----
  // AncestorCount walks up the parent chain for at most `fuel` steps and
  // returns the number of steps taken before reaching a None parent.
  // If fuel runs out before reaching None, it returns fuel+1 (a sentinel).
  // Acyclicity is expressed as: for every node, fuel = |store| is sufficient.

  function AncestorCount(store: NodeStore, id: NodeId, fuel: nat): nat
    requires WellFormed_NoDepth(store)
    requires id in store
    decreases fuel
  {
    match NodeParent(store[id])
    case None    => 0
    case Some(p) =>
      if fuel == 0 then fuel + 1  // sentinel: cycle detected or fuel exhausted
      else 1 + AncestorCount(store, p, fuel - 1)
  }

  // 6. Acyclic: for every node, the parent chain reaches None within |store| steps.
  predicate Acyclic(store: NodeStore)
    requires WellFormed_NoDepth(store)
  {
    forall id <- store :: AncestorCount(store, id, |store|) <= |store|
  }

  // Full WellFormed predicate.
  predicate WellFormed(store: NodeStore) {
    WellFormed_NoDepth(store) && Acyclic(store)
  }

  // Depth of a node: number of ancestors. Equal to AncestorCount with |store| fuel
  // when the store is well-formed (acyclic).
  ghost function Depth(store: NodeStore, id: NodeId): nat
    requires WellFormed(store)
    requires id in store
  {
    AncestorCount(store, id, |store|)
  }

  // Key lemma: if node id has parent p, then Depth(p) < Depth(id).
  // Proof: AncestorCount(id, n) = 1 + AncestorCount(p, n-1) by unrolling.
  // AncestorCount is non-decreasing in fuel, so Depth(p) = AncestorCount(p, n)
  // <= AncestorCount(p, n-1) + 1... but we need strict < Depth(id).
  // We prove this by induction on Depth(id) using AncestorCountStabilize.
  lemma DepthDecreases(store: NodeStore, id: NodeId)
    requires WellFormed(store)
    requires id in store
    requires NodeParent(store[id]).Some?
    ensures Depth(store, NodeParent(store[id]).v) < Depth(store, id)
  {
    var p := NodeParent(store[id]).v;
    var n := |store|;
    assert p in store;
    assert n >= 1;  // id is in store
    // Unroll: AncestorCount(id, n) = 1 + AncestorCount(p, n-1)
    // (n >= 1 so we take the else branch)
    assert AncestorCount(store, id, n) == 1 + AncestorCount(store, p, n - 1);
    // Depth(p) = AncestorCount(p, n) and Depth(id) = 1 + AncestorCount(p, n-1).
    // We need AncestorCount(p, n) < 1 + AncestorCount(p, n-1),
    // i.e., AncestorCount(p, n) <= AncestorCount(p, n-1).
    // This holds because AncestorCount(p, n-1) already gives the true depth
    // (Acyclic guarantees no cycle, so n-1 >= actual depth of p).
    AncestorCountStabilize(store, p, n - 1);
  }

  // Stabilize lemma: adding one extra fuel unit doesn't change the count
  // once the existing fuel already reaches None (no sentinel triggered).
  lemma AncestorCountStabilize(store: NodeStore, id: NodeId, fuel: nat)
    requires WellFormed(store)
    requires id in store
    requires AncestorCount(store, id, fuel) <= fuel  // fuel sufficient: no sentinel
    ensures  AncestorCount(store, id, fuel + 1) == AncestorCount(store, id, fuel)
    decreases fuel
  {
    match NodeParent(store[id])
    case None => {}  // both sides = 0
    case Some(p) => {
      // AncestorCount(id, fuel) = 1 + AncestorCount(p, fuel-1)  [fuel >= 1 from <= fuel]
      // AncestorCount(id, fuel+1) = 1 + AncestorCount(p, fuel)
      // Need: AncestorCount(p, fuel) == AncestorCount(p, fuel-1)
      // Precondition: AncestorCount(p, fuel-1) <= fuel - 1  [from AncestorCount(id,fuel) <= fuel]
      if fuel == 0 {
        // AncestorCount(id, 0) = 1 (sentinel), 1 <= 0 is false — contradiction
        assert AncestorCount(store, id, 0) == 1;
        assert false;  // premise AncestorCount(id,0) <= 0 is impossible when id has parent
      } else {
        assert AncestorCount(store, id, fuel) == 1 + AncestorCount(store, p, fuel - 1);
        assert AncestorCount(store, p, fuel - 1) <= fuel - 1;
        AncestorCountStabilize(store, p, fuel - 1);
      }
    }
  }

  // AncestorCount is monotone non-decreasing in fuel.
  lemma AncestorCountMonotone(store: NodeStore, id: NodeId, lo: nat, hi: nat)
    requires WellFormed_NoDepth(store)
    requires id in store
    requires lo <= hi
    ensures AncestorCount(store, id, lo) <= AncestorCount(store, id, hi)
    decreases hi
  {
    if lo == hi { return; }
    match NodeParent(store[id])
    case None => {}
    case Some(p) => {
      if lo == 0 { /* AncestorCount(id,0)=1; AncestorCount(id,hi)=1+...>=1 */ }
      else { AncestorCountMonotone(store, p, lo - 1, hi - 1); }
    }
  }

  // If a node is its own parent, its AncestorCount equals fuel+1 (always hits sentinel).
  lemma SelfParentCycles(store: NodeStore, id: NodeId, fuel: nat)
    requires WellFormed_NoDepth(store)
    requires id in store
    requires NodeParent(store[id]) == Some(id)
    ensures AncestorCount(store, id, fuel) == fuel + 1
    decreases fuel
  {
    if fuel == 0 { return; }
    SelfParentCycles(store, id, fuel - 1);
  }

  // No node in a well-formed store is its own parent (that would create a cycle
  // and violate Acyclic: AncestorCount would equal |store|+1 > |store|).
  lemma NotOwnAncestor(store: NodeStore, id: NodeId)
    requires WellFormed(store)
    requires id in store
    ensures NodeParent(store[id]) != Some(id)
  {
    if NodeParent(store[id]) == Some(id) {
      SelfParentCycles(store, id, |store|);
      assert AncestorCount(store, id, |store|) == |store| + 1;
      assert AncestorCount(store, id, |store|) <= |store|;
      assert false;
    }
  }

  // ---- DepthBound supporting machinery ----

  // The ancestor chain starting at `id`, walking parent pointers for `fuel` steps.
  //
  // Length invariant: |AncestorSeq(id, fuel)| == AncestorCount(id, fuel) + 1.
  //
  // For the fuel=0 sentinel case (NodeParent=Some(p), fuel=0):
  //   AncestorCount=1, so |seq| must be 2.  We include p as seq[1] so the
  //   parent relation seq[k]->seq[k+1] holds for k < AncestorCount.
  ghost function AncestorSeq(store: NodeStore, id: NodeId, fuel: nat): seq<NodeId>
    requires WellFormed_NoDepth(store)
    requires id in store
    decreases fuel
  {
    match NodeParent(store[id])
    case None    => [id]
    case Some(p) =>
      if fuel == 0 then [id, p]   // sentinel: include p so |seq|=2=AncestorCount+1
      else [id] + AncestorSeq(store, p, fuel - 1)
  }

  // ---- Supporting lemmas for DepthBound ----

  // |AncestorSeq(id, fuel)| == AncestorCount(id, fuel) + 1
  lemma AncestorSeqLen(store: NodeStore, id: NodeId, fuel: nat)
    requires WellFormed_NoDepth(store)
    requires id in store
    ensures |AncestorSeq(store, id, fuel)| == AncestorCount(store, id, fuel) + 1
    decreases fuel
  {
    match NodeParent(store[id])
    case None => {}  // |[id]| = 1 = 0+1
    case Some(p) =>
      if fuel == 0 {}  // |[id,p]| = 2 = 1+1
      else { AncestorSeqLen(store, p, fuel - 1); }
  }

  // All nodes in AncestorSeq are in the store.
  lemma AncestorSeqInStore(store: NodeStore, id: NodeId, fuel: nat)
    requires WellFormed_NoDepth(store)
    requires id in store
    ensures forall k | 0 <= k < |AncestorSeq(store, id, fuel)| ::
              AncestorSeq(store, id, fuel)[k] in store
    decreases fuel
  {
    match NodeParent(store[id])
    case None => {}
    case Some(p) =>
      if fuel == 0 {
        // seq = [id, p].  p in store from RefsExist.
        assert RefsExist(store);
        assert p in store;
      } else {
        AncestorSeqInStore(store, p, fuel - 1);
      }
  }

  // For k < AncestorCount: seq[k] and seq[k+1] are in store,
  // and NodeParent(store[seq[k]]) == Some(seq[k+1]).
  lemma AncestorSeqParent(store: NodeStore, id: NodeId, fuel: nat, k: nat)
    requires WellFormed_NoDepth(store)
    requires id in store
    requires k < AncestorCount(store, id, fuel)
    ensures k + 1 < |AncestorSeq(store, id, fuel)|
    ensures AncestorSeq(store, id, fuel)[k]     in store
    ensures AncestorSeq(store, id, fuel)[k + 1] in store
    ensures NodeParent(store[AncestorSeq(store, id, fuel)[k]]) ==
              Some(AncestorSeq(store, id, fuel)[k + 1])
    decreases fuel
  {
    AncestorSeqLen(store, id, fuel);
    match NodeParent(store[id])
    case None =>
      assert AncestorCount(store, id, fuel) == 0;
      assert false;   // k < 0 is impossible
    case Some(p) =>
      if fuel == 0 {
        // AncestorCount(id,0)=1; seq=[id,p]; only k=0 possible.
        assert k == 0;
        assert AncestorSeq(store, id, 0) == [id, p];
        assert RefsExist(store);
        assert p in store;
      } else {
        // AncestorSeq(id,fuel) = [id] + AncestorSeq(p, fuel-1)
        if k == 0 {
          AncestorSeqInStore(store, p, fuel - 1);
        } else {
          // chain[k] = AncestorSeq(p,fuel-1)[k-1]
          // k-1 < AncestorCount(p, fuel-1)  [since k < 1 + AncestorCount(p, fuel-1)]
          AncestorSeqParent(store, p, fuel - 1, k - 1);
        }
      }
  }

  // Pigeonhole: a sequence of length > |S| with all elements in a finite set S has a duplicate.
  lemma SeqHasDuplicate(s: seq<NodeId>, S: set<NodeId>)
    requires |s| > |S|
    requires forall k | 0 <= k < |s| :: s[k] in S
    ensures exists i, j :: 0 <= i < j < |s| && s[i] == s[j]
    decreases |S|
  {
    if |S| == 0 {
      // |s| > 0 but s[0] in S = {} — impossible.
      assert s[0] in S; assert false;
    }
    // Does s[0] appear later in s?
    if exists j :: 1 <= j < |s| && s[j] == s[0] {
      var j :| 1 <= j < |s| && s[j] == s[0];
      assert 0 < j < |s| && s[0] == s[j];
    } else {
      // s[0] does not appear in s[1..]. Elements of s[1..] are in S \ {s[0]}.
      var S' := S - {s[0]};
      assert s[0] in S;
      assert |S'| == |S| - 1;
      assert |s[1..]| == |s| - 1 > |S| - 1 == |S'|;
      assert forall k | 0 <= k < |s[1..]| :: s[1..][k] in S' by {
        forall k | 0 <= k < |s[1..]| ensures s[1..][k] in S' {
          assert s[1..][k] == s[k + 1];
          assert s[k + 1] in S;
          assert s[k + 1] != s[0];  // s[0] doesn't appear in s[1..]
        }
      }
      SeqHasDuplicate(s[1..], S');
      var i', j' :| 0 <= i' < j' < |s[1..]| && s[1..][i'] == s[1..][j'];
      assert s[i' + 1] == s[j' + 1];
      assert 0 <= i' + 1 < j' + 1 < |s|;
    }
  }

  // For any node at position `pos` in a cycle (chain[cs]..chain[ce], chain[cs]=chain[ce]),
  // AncestorCount of that node equals fuel+1 for every fuel.
  //
  // Proof: the node always has a parent (the next node in the cycle), so
  // AncestorCount never terminates naturally; by induction on fuel it always hits
  // the sentinel at every fuel level.
  lemma CyclePosGivesBigCount(
    store: NodeStore,
    chain: seq<NodeId>,
    cs: nat, ce: nat,  // cycle start (inclusive) and end positions
    pos: nat,
    fuel: nat
  )
    requires WellFormed_NoDepth(store)
    requires cs < ce < |chain|
    requires chain[cs] == chain[ce]          // the cycle: same node at both ends
    requires chain[cs]      in store
    requires chain[ce - 1]  in store
    requires NodeParent(store[chain[ce - 1]]) == Some(chain[cs])  // closing link
    requires forall k | cs <= k < ce - 1 ::
               chain[k] in store && NodeParent(store[chain[k]]) == Some(chain[k + 1])
    requires cs <= pos < ce
    requires chain[pos] in store
    ensures AncestorCount(store, chain[pos], fuel) == fuel + 1
    decreases fuel
  {
    // The next node in the cycle (wrapping around):
    var nextPos := if pos + 1 < ce then pos + 1 else cs;
    var nextNode := chain[nextPos];
    // Establish chain[pos] has parent nextNode:
    if pos < ce - 1 {
      assert NodeParent(store[chain[pos]]) == Some(chain[pos + 1]);
      assert nextNode == chain[pos + 1];
    } else {
      // pos == ce - 1: closing link
      assert NodeParent(store[chain[pos]]) == Some(chain[cs]);
      assert nextNode == chain[cs];
    }
    // Establish nextNode in store:
    if nextPos < ce - 1 { assert nextNode in store; }  // from forall
    else if nextPos == ce - 1 { assert nextNode in store; }  // chain[ce-1]
    else { assert nextNode == chain[cs]; assert nextNode in store; }  // chain[cs]
    if fuel == 0 {
      // NodeParent(chain[pos]) = Some(nextNode) ≠ None → AncestorCount = 1. ✓
    } else {
      CyclePosGivesBigCount(store, chain, cs, ce, nextPos, fuel - 1);
    }
  }

  // The depth of any node is strictly less than the store size.
  //
  // Proof (by contradiction):
  //   Assume AncestorCount(id, n) = n.  Then AncestorSeq(id, n) has n+1 nodes,
  //   all in a store of size n.  By pigeonhole two positions share the same node,
  //   forming a cycle.  Any node in a cycle has AncestorCount = fuel+1 for every
  //   fuel (CyclePosGivesBigCount).  Setting fuel = n gives AncestorCount = n+1 > n,
  //   contradicting Acyclic.
  lemma DepthBound(store: NodeStore, id: NodeId)
    requires WellFormed(store)
    requires id in store
    ensures AncestorCount(store, id, |store|) < |store|
  {
    var n := |store|;
    if AncestorCount(store, id, n) == n {
      // Build the ancestor chain of length n+1.
      AncestorSeqLen(store, id, n);
      var chain := AncestorSeq(store, id, n);
      assert |chain| == n + 1;
      // All chain nodes are in store (size n).
      AncestorSeqInStore(store, id, n);
      assert forall k | 0 <= k < |chain| :: chain[k] in store.Keys;
      // Pigeonhole: two positions must share the same node.
      SeqHasDuplicate(chain, store.Keys);
      var ci, cj :| 0 <= ci < cj < |chain| && chain[ci] == chain[cj];
      // ci < cj ≤ n.  Establish the cycle boundaries:
      var cs := ci;
      var ce := cj;  // ce ≤ n, so ce - 1 ≤ n - 1 < n = AncestorCount
      // Parent links for positions cs .. ce-2:
      forall k | cs <= k < ce - 1
        ensures chain[k] in store && NodeParent(store[chain[k]]) == Some(chain[k + 1])
      {
        // k ≤ ce - 2 ≤ n - 2 < n = AncestorCount(id, n)
        AncestorSeqParent(store, id, n, k);
      }
      // Closing link: chain[ce-1] → chain[ce] = chain[cs].
      // ce - 1 ≤ n - 1 < n = AncestorCount, so AncestorSeqParent applies.
      AncestorSeqParent(store, id, n, ce - 1);
      assert NodeParent(store[chain[ce - 1]]) == Some(chain[ce]);
      assert chain[ce] == chain[cs];
      // chain[cs] and chain[ce-1] are in store (from AncestorSeqInStore).
      assert chain[cs]     in store;
      assert chain[ce - 1] in store;
      // Apply cycle-count lemma at position cs:
      CyclePosGivesBigCount(store, chain, cs, ce, cs, n);
      // Gives AncestorCount(chain[cs], n) = n + 1.
      assert AncestorCount(store, chain[cs], n) == n + 1;
      // Acyclic gives AncestorCount(chain[cs], n) ≤ n.  Contradiction.
      assert chain[cs] in store;  // chain[cs] is in store for Acyclic to apply
      assert AncestorCount(store, chain[cs], n) <= n;  // from Acyclic
      assert false;
    }
  }

  // Stub — kept for API compatibility; delegates to CyclePosGivesBigCount.
  lemma CycleCountForNode(store: NodeStore, id: NodeId, outerFuel: nat,
                          i: nat, j: nat, innerFuel: nat)
    requires WellFormed_NoDepth(store)
    requires id in store
    requires i < j < |AncestorSeq(store, id, outerFuel)|
    requires AncestorSeq(store, id, outerFuel)[i] == AncestorSeq(store, id, outerFuel)[j]
    requires i < AncestorCount(store, id, outerFuel)
    requires j < AncestorCount(store, id, outerFuel)
    requires AncestorSeq(store, id, outerFuel)[i] in store
    ensures AncestorCount(store, AncestorSeq(store, id, outerFuel)[i], innerFuel) == innerFuel + 1
    decreases innerFuel
  {
    var cs := i; var ce := j;
    var chain := AncestorSeq(store, id, outerFuel);
    forall k | cs <= k < ce - 1
      ensures chain[k] in store && NodeParent(store[chain[k]]) == Some(chain[k + 1])
    { AncestorSeqParent(store, id, outerFuel, k); }
    AncestorSeqParent(store, id, outerFuel, ce - 1);
    AncestorSeqInStore(store, id, outerFuel);
    CyclePosGivesBigCount(store, chain, cs, ce, cs, innerFuel);
  }

  // ---- Read accessor ghost functions (XDM dm:* semantics) ----

  // StringValue — XDM dm:string-value()
  // Leaf nodes: returns the stored value.  Element nodes: concatenates text descendants.
  // Uses fuel for termination; (fuel,0) vs (fuel,|ids|) decreases pair with StringValueSeq.
  ghost function StringValue(store: NodeStore, id: NodeId, fuel: nat): string
    requires WellFormed(store)
    requires id in store
    decreases fuel, 0
  {
    match store[id]
    case XdmTextNode(v, _)          => v
    case XdmAttrNode(_, v, _)       => v
    case XdmCommentNode(v, _)       => v
    case XdmPINode(_, content, _)   => content
    case XdmElemNode(_, childIds, _, _, _) =>
      if fuel == 0 then ""
      else StringValueSeq(store, childIds, fuel - 1)
  }

  // Concatenate StringValue over a sequence of child NodeIds.
  // decreases (fuel, |ids|): calls StringValue with same fuel but |ids| > 0 = second component.
  ghost function StringValueSeq(store: NodeStore, ids: seq<NodeId>, fuel: nat): string
    requires WellFormed(store)
    requires forall i | 0 <= i < |ids| :: ids[i] in store
    decreases fuel, |ids|
  {
    if |ids| == 0 then ""
    else
      var hd := ids[0];
      // Comments and PIs are excluded from element string-value (XDM §6.4.5).
      var hdStr :=
        if store[hd].XdmCommentNode? || store[hd].XdmPINode? then ""
        else StringValue(store, hd, fuel);  // same fuel, but (fuel,|ids|) > (fuel,0) ✓
      hdStr + StringValueSeq(store, ids[1..], fuel)  // same fuel, |ids| decreases ✓
  }

  // NodeName — XDM dm:node-name()
  // Returns Some(QName) for element and attribute; None for text and comment;
  // for PI the target becomes the local name with empty uri (XDM §6.4.9).
  ghost function NodeName(store: NodeStore, id: NodeId): Option<QName>
    requires WellFormed(store)
    requires id in store
  {
    match store[id]
    case XdmElemNode(name, _, _, _, _) => Some(name)
    case XdmAttrNode(name, _, _)       => Some(name)
    case XdmTextNode(_, _)             => None
    case XdmCommentNode(_, _)          => None
    case XdmPINode(target, _, _)       => Some(QName("", target, ""))
  }

  // ComputedNsBindings — XDM dm:namespace-bindings()
  // Walks the ancestor chain and unions nsBind sets, with inner (closer) bindings
  // taking precedence for any given prefix. This is the XDM-faithful version.
  // Uses explicit fuel for termination (avoids needing Depth as a decreases measure).
  //
  // NOTE: E4X [[InScopeNamespaces]] is NOT this function — see LocalNsBindings
  // in E4xMutations.dfy. E4X §9.1.1.13 does not require inheritance from parent.
  ghost function ComputedNsBindings(store: NodeStore, id: NodeId, fuel: nat): set<NamespaceBinding>
    requires WellFormed(store)
    requires id in store
    decreases fuel
  {
    if !store[id].XdmElemNode? then {}
    else
      var local := store[id].nsBind;
      match NodeParent(store[id])
      case None    => local
      case Some(p) =>
        if fuel == 0 then local  // fuel exhausted; return only local bindings
        else
          // Union with parent bindings; for any prefix in local, the local binding wins.
          var inherited := ComputedNsBindings(store, p, fuel - 1);
          local + (set b | b in inherited && forall l | l in local :: l.prefix != b.prefix)
  }

  // TypedValue — XDM dm:typed-value()
  // Returns xs:untypedAtomic content (= StringValue) for all node kinds.
  // Schema-derived typed values (xs:date, xs:integer, etc.) are deferred to the
  // schema integration phase. Uses |store| as fuel — sufficient for any acyclic tree.
  ghost function TypedValue(store: NodeStore, id: NodeId): string
    requires WellFormed(store)
    requires id in store
  {
    StringValue(store, id, |store|)
  }

  // ---- Empty store is well-formed ----
  lemma EmptyStoreIsWellFormed()
    ensures WellFormed(map[])
  {}

}
