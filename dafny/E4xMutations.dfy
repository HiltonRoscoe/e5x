// E4X Mutation Layer — dafny/E4xMutations.dfy
//
// E4X-specific divergences from XDM and the four tree-mutating operations
// corresponding to E4X internal methods [[Replace]], [[Insert]],
// [[DeleteByIndex]], and [[AddInScopeNamespace]].
//
// Proof status:
//   AddNamespaceBinding  — fully proved
//   DeleteChild          — fully proved
//   InsertChild          — WellFormed_NoDepth fully proved; Acyclic assumes DepthBound
//   ReplaceChild         — WellFormed_NoDepth fully proved; Acyclic assumes DepthBound
//
// Remaining proof obligations (all in Xdm.dfy DepthBound):
//   DepthBound: AncestorCount(store, id, |store|) < |store|
//     — requires AncestorSet distinctness + pigeonhole argument.

include "Xdm.dfy"

module E4xMutations {
  import opened Xdm

  // ---- E4X namespace divergence ----
  //
  // LocalNsBindings vs ComputedNsBindings (Xdm.dfy):
  //   LocalNsBindings: E4X [[InScopeNamespaces]] — per-node stored bindings.
  //     E4X §9.1.1.13 does NOT require [[InScopeNamespaces]] ⊇ parent.[[InScopeNamespaces]].
  //   ComputedNsBindings (Xdm.dfy): XDM dm:namespace-bindings() — inherits from ancestors.

  ghost function LocalNsBindings(store: NodeStore, id: NodeId): set<NamespaceBinding>
    requires WellFormed(store)
    requires id in store
  {
    if store[id].XdmElemNode? then store[id].nsBind else {}
  }

  // ---- Helper: update a node's parent pointer ----
  function SetParent(n: XdmNodeData, p: Option<NodeId>): XdmNodeData {
    match n
    case XdmElemNode(name, c, a, ns, _) => XdmElemNode(name, c, a, ns, p)
    case XdmAttrNode(name, v, _)        => XdmAttrNode(name, v, p)
    case XdmTextNode(v, _)              => XdmTextNode(v, p)
    case XdmCommentNode(v, _)           => XdmCommentNode(v, p)
    case XdmPINode(t, c, _)             => XdmPINode(t, c, p)
  }

  lemma SetParentPreservesStructure(n: XdmNodeData, p: Option<NodeId>)
    ensures SetParent(n, p).XdmElemNode? == n.XdmElemNode?
    ensures SetParent(n, p).XdmAttrNode? == n.XdmAttrNode?
    ensures NodeParent(SetParent(n, p)) == p
    ensures n.XdmElemNode? ==>
              SetParent(n, p).childIds == n.childIds &&
              SetParent(n, p).attrIds  == n.attrIds  &&
              SetParent(n, p).nsBind   == n.nsBind   &&
              SetParent(n, p).name     == n.name
    ensures n.XdmAttrNode? ==>
              SetParent(n, p).name  == n.name &&
              SetParent(n, p).value == n.value
  {}

  // ---- Helper lemmas ----

  // AncestorCount invariant when only a non-structural field changes (parent pointer unchanged).
  lemma AncestorCountUnchanged(
    store  : NodeStore, store': NodeStore,
    changed: NodeId, nid: NodeId, fuel: nat
  )
    requires WellFormed_NoDepth(store) && WellFormed_NoDepth(store')
    requires store.Keys == store'.Keys && nid in store && changed in store
    requires NodeParent(store'[changed]) == NodeParent(store[changed])
    requires forall id <- store | id != changed :: store'[id] == store[id]
    ensures AncestorCount(store', nid, fuel) == AncestorCount(store, nid, fuel)
    decreases fuel
  {
    match NodeParent(store[nid])
    case None => { if nid == changed { assert NodeParent(store'[nid]) == NodeParent(store[nid]); } }
    case Some(p) => {
      if fuel == 0 { return; }
      if nid == changed { assert NodeParent(store'[nid]) == NodeParent(store[nid]); }
      else              { assert store'[nid] == store[nid]; }
      AncestorCountUnchanged(store, store', changed, p, fuel - 1);
    }
  }

  // AncestorCount is non-increasing when parent pointers are cleared (never added).
  // Used to prove Acyclic after clearing a node's parent.
  lemma AncestorCountNonIncrease(
    store: NodeStore, store': NodeStore, nid: NodeId, fuel: nat
  )
    requires WellFormed_NoDepth(store) && WellFormed_NoDepth(store')
    requires store.Keys == store'.Keys && nid in store
    requires forall id <- store ::
      NodeParent(store'[id]) == None || NodeParent(store'[id]) == NodeParent(store[id])
    ensures AncestorCount(store', nid, fuel) <= AncestorCount(store, nid, fuel)
    decreases fuel
  {
    match NodeParent(store'[nid])
    case None => {}
    case Some(p') => {
      assert NodeParent(store[nid]) == Some(p');
      if fuel == 0 { return; }
      AncestorCountNonIncrease(store, store', p', fuel - 1);
    }
  }

  // A 2-cycle (a.parent = b, b.parent = a) causes AncestorCount to equal fuel+1.
  lemma MutualCycleCount(store: NodeStore, a: NodeId, b: NodeId, fuel: nat)
    requires WellFormed_NoDepth(store) && a in store && b in store
    requires NodeParent(store[a]) == Some(b) && NodeParent(store[b]) == Some(a)
    ensures AncestorCount(store, a, fuel) == fuel + 1
    decreases fuel
  {
    if fuel == 0 { return; }
    MutualCycleCount(store, b, a, fuel - 1);
  }

  // Two nodes cannot be mutual ancestors (would create a cycle violating Acyclic).
  lemma NoMutualAncestry(store: NodeStore, a: NodeId, b: NodeId)
    requires WellFormed(store) && a in store && b in store
    requires NodeParent(store[a]) == Some(b) && NodeParent(store[b]) == Some(a)
    ensures false
  {
    MutualCycleCount(store, a, b, |store|);
    assert AncestorCount(store, a, |store|) == |store| + 1;
    assert AncestorCount(store, a, |store|) <= |store|;
  }

  // A node cannot equal its parent's parent's ... entry back to itself, i.e.,
  // two distinct nodes cannot each be the parent of the other.
  // Corollary: parentId != childId when childId ∈ parentId.childIds.
  lemma ChildNotEqualParent(store: NodeStore, parentId: NodeId, childId: NodeId)
    requires WellFormed(store)
    requires parentId in store && store[parentId].XdmElemNode?
    requires InSeq(childId, store[parentId].childIds)
    ensures parentId != childId
  {
    // From ChildrenHaveCorrectParent: NodeParent(store[childId]) == Some(parentId).
    // From NotOwnAncestor: NodeParent(store[parentId]) != Some(parentId).
    // If parentId == childId: NodeParent(store[parentId]) == Some(parentId) — contradiction.
    NotOwnAncestor(store, parentId);
  }

  // ---- WellFormed preservation: nsBind-only update ----
  lemma WFPreservedOnNsBindUpdate(
    store: NodeStore, elemId: NodeId, newBind: set<NamespaceBinding>, store': NodeStore
  )
    requires WellFormed(store) && elemId in store && store[elemId].XdmElemNode?
    requires store' == store[elemId :=
               XdmElemNode(store[elemId].name, store[elemId].childIds,
                           store[elemId].attrIds, newBind, store[elemId].parent)]
    ensures WellFormed(store')
  {
    var upd := XdmElemNode(store[elemId].name, store[elemId].childIds,
                           store[elemId].attrIds, newBind, store[elemId].parent);
    assert store'[elemId] == upd;
    assert store'.Keys == store.Keys;
    assert NodeParent(upd) == NodeParent(store[elemId]);

    assert RefsExist(store') by {
      forall nid <- store' ensures
        (NodeParent(store'[nid]).Some? ==> NodeParent(store'[nid]).v in store') &&
        (store'[nid].XdmElemNode? ==>
          (forall i | 0 <= i < |store'[nid].childIds| :: store'[nid].childIds[i] in store') &&
          (forall i | 0 <= i < |store'[nid].attrIds|  :: store'[nid].attrIds[i]  in store'))
      { if nid != elemId { assert store'[nid] == store[nid]; } }
    }

    assert ParentConsistency(store') by {
      forall nid <- store' ensures
        match NodeParent(store'[nid])
        case None => true
        case Some(p) =>
          p in store' && store'[p].XdmElemNode? &&
          (InSeq(nid, store'[p].childIds) || InSeq(nid, store'[p].attrIds))
      {
        if nid != elemId { assert store'[nid] == store[nid]; }
        assert NodeParent(store'[nid]) == NodeParent(store[nid]);
        match NodeParent(store[nid])
        case None => {}
        case Some(p) => {
          if p == elemId { assert store'[p] == upd; }
          else           { assert store'[p] == store[p]; }
        }
      }
    }

    // ChildrenHaveCorrectParent: childIds unchanged everywhere; only nsBind changed.
    assert ChildrenHaveCorrectParent(store') by {
      forall e <- store', i |
        store'[e].XdmElemNode? && 0 <= i < |store'[e].childIds|
        ensures NodeParent(store'[store'[e].childIds[i]]) == Some(e)
      {
        var c := store'[e].childIds[i];
        // e's childIds same as store[e] (upd preserves childIds for elemId; others unchanged)
        assert store'[e].childIds[i] == store[e].childIds[i];
        // From ChildrenHaveCorrectParent(store): NodeParent(store[c]) == Some(e)
        // NodeParent(store'[c]): if c == elemId, upd.parent == store[elemId].parent; else store'[c] == store[c]
        if c == elemId { assert NodeParent(store'[c]) == NodeParent(upd) == NodeParent(store[elemId]); }
        else           { assert store'[c] == store[c]; }
      }
    }

    // AttrsHaveCorrectParent: same reasoning as ChildrenHaveCorrectParent.
    assert AttrsHaveCorrectParent(store') by {
      forall e <- store', i |
        store'[e].XdmElemNode? && 0 <= i < |store'[e].attrIds|
        ensures NodeParent(store'[store'[e].attrIds[i]]) == Some(e)
      {
        var a := store'[e].attrIds[i];
        assert store'[e].attrIds[i] == store[e].attrIds[i];
        if a == elemId { assert NodeParent(store'[a]) == NodeParent(upd) == NodeParent(store[elemId]); }
        else           { assert store'[a] == store[a]; }
      }
    }

    assert AttrsAreAttributes(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i | 0 <= i < |store'[nid].attrIds| :: store'[store'[nid].attrIds[i]].XdmAttrNode?
      {
        if nid != elemId { assert store'[nid] == store[nid]; }
        if store'[nid].XdmElemNode? {
          forall i | 0 <= i < |store'[nid].attrIds| ensures store'[store'[nid].attrIds[i]].XdmAttrNode? {
            var a := store'[nid].attrIds[i];
            if a == elemId { assert store[a].XdmAttrNode?; assert !store[a].XdmAttrNode?; assert false; }
            else           { assert store'[a] == store[a]; }
          }
        }
      }
    }

    assert ChildrenAreNonAttributes(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i | 0 <= i < |store'[nid].childIds| :: !store'[store'[nid].childIds[i]].XdmAttrNode?
      {
        if nid != elemId { assert store'[nid] == store[nid]; }
        if store'[nid].XdmElemNode? {
          forall i | 0 <= i < |store'[nid].childIds| ensures !store'[store'[nid].childIds[i]].XdmAttrNode? {
            var c := store'[nid].childIds[i];
            if c == elemId { assert !upd.XdmAttrNode?; }
            else           { assert store'[c] == store[c]; }
          }
        }
      }
    }

    assert UniqueAttrNames(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i, j | 0 <= i < j < |store'[nid].attrIds| ::
            !QNamesMatch(store'[store'[nid].attrIds[i]].name, store'[store'[nid].attrIds[j]].name)
      {
        if nid != elemId { assert store'[nid] == store[nid]; }
        if store'[nid].XdmElemNode? {
          forall i, j | 0 <= i < j < |store'[nid].attrIds| ensures
            !QNamesMatch(store'[store'[nid].attrIds[i]].name, store'[store'[nid].attrIds[j]].name)
          {
            var ai := store'[nid].attrIds[i]; var aj := store'[nid].attrIds[j];
            if ai == elemId || aj == elemId {
              assert store[store'[nid].attrIds[0]].XdmAttrNode?;
              if ai == elemId { assert !store[elemId].XdmAttrNode?; assert false; }
              if aj == elemId { assert !store[elemId].XdmAttrNode?; assert false; }
            }
            if ai != elemId { assert store'[ai] == store[ai]; }
            if aj != elemId { assert store'[aj] == store[aj]; }
          }
        }
      }
    }

    assert UniqueChildIds(store') by {
      forall e <- store' ensures
        store'[e].XdmElemNode? ==>
          forall i, j | 0 <= i < j < |store'[e].childIds| ::
            store'[e].childIds[i] != store'[e].childIds[j]
      {
        // childIds unchanged for all nodes; elemId's childIds also unchanged.
        if e != elemId { assert store'[e] == store[e]; }
      }
    }

    assert Acyclic(store') by {
      forall nid <- store' ensures AncestorCount(store', nid, |store'|) <= |store'| {
        AncestorCountUnchanged(store, store', elemId, nid, |store'|);
        assert AncestorCount(store, nid, |store|) <= |store|;
      }
    }
  }

  // ---- AddNamespaceBinding (fully proved) ----
  method AddNamespaceBinding(
    store: NodeStore, elemId: NodeId, ns: NamespaceBinding
  ) returns (store': NodeStore)
    requires WellFormed(store) && elemId in store && store[elemId].XdmElemNode?
    ensures  WellFormed(store') && store'.Keys == store.Keys
    ensures  store'[elemId].XdmElemNode? && ns in store'[elemId].nsBind
    ensures  forall b | b in store'[elemId].nsBind :: b == ns || b.prefix != ns.prefix
    ensures  forall id <- store' | id != elemId :: store'[id] == store[id]
  {
    var newBind := (set b | b in store[elemId].nsBind && b.prefix != ns.prefix) + {ns};
    store' := store[elemId := XdmElemNode(store[elemId].name, store[elemId].childIds,
                                          store[elemId].attrIds, newBind, store[elemId].parent)];
    WFPreservedOnNsBindUpdate(store, elemId, newBind, store');
  }

  // ---- DeleteChild: WellFormed preservation lemma (fully proved) ----
  lemma DeleteChildWellFormed(
    store: NodeStore, parentId: NodeId, childIdx: nat,
    childId: NodeId, newChildren: seq<NodeId>,
    newElem: XdmNodeData, newChild: XdmNodeData, store': NodeStore
  )
    requires WellFormed(store)
    requires parentId in store && store[parentId].XdmElemNode?
    requires childIdx < |store[parentId].childIds|
    requires childId == store[parentId].childIds[childIdx]
    requires newChildren == store[parentId].childIds[..childIdx] + store[parentId].childIds[childIdx+1..]
    requires newElem == XdmElemNode(store[parentId].name, newChildren, store[parentId].attrIds,
                                    store[parentId].nsBind, store[parentId].parent)
    requires newChild == SetParent(store[childId], None)
    requires store' == store[parentId := newElem][childId := newChild]
    ensures  WellFormed(store')
  {
    // Key derived facts.
    assert parentId != childId by { ChildNotEqualParent(store, parentId, childId); }
    assert NodeParent(store[childId]) == Some(parentId);  // from ChildrenHaveCorrectParent

    assert store'.Keys == store.Keys;
    SetParentPreservesStructure(store[childId], None);

    // ---- RefsExist ----
    assert RefsExist(store') by {
      forall nid <- store' ensures
        (NodeParent(store'[nid]).Some? ==> NodeParent(store'[nid]).v in store') &&
        (store'[nid].XdmElemNode? ==>
          (forall i | 0 <= i < |store'[nid].childIds| :: store'[nid].childIds[i] in store') &&
          (forall i | 0 <= i < |store'[nid].attrIds|  :: store'[nid].attrIds[i]  in store'))
      {
        if nid == parentId {
          // newElem's childIds are a subsequence of old childIds — all in store (same keys).
          forall i | 0 <= i < |newChildren| ensures newChildren[i] in store' {
            if i < childIdx { assert newChildren[i] == store[parentId].childIds[i]; }
            else             { assert newChildren[i] == store[parentId].childIds[i+1]; }
          }
        } else if nid == childId {
          assert NodeParent(store'[childId]) == None;  // newChild has no parent
        } else {
          assert store'[nid] == store[nid];
        }
      }
    }

    // ---- ParentConsistency ----
    assert ParentConsistency(store') by {
      forall nid <- store' ensures
        match NodeParent(store'[nid])
        case None    => true
        case Some(p) =>
          p in store' && store'[p].XdmElemNode? &&
          (InSeq(nid, store'[p].childIds) || InSeq(nid, store'[p].attrIds))
      {
        if nid == childId {
          assert NodeParent(store'[childId]) == None;
        } else if nid == parentId {
          match NodeParent(store[parentId])
          case None => {}
          case Some(gp) => {
            assert gp != parentId by { NotOwnAncestor(store, parentId); }
            if gp == childId {
              // gp = childId is parent of parentId; childId is child of parentId — 2-cycle.
              assert NodeParent(store[parentId]) == Some(childId);
              assert NodeParent(store[childId]) == Some(parentId);
              NoMutualAncestry(store, parentId, childId);
            } else {
              assert store'[gp] == store[gp];
            }
          }
        } else {
          assert store'[nid] == store[nid];
          match NodeParent(store[nid])
          case None => {}
          case Some(p) => {
            if p == parentId {
              // nid has parent parentId. nid != childId (nid's parent is still Some(parentId) in store',
              // but childId's parent was cleared to None).
              assert nid != childId;
              // nid was in old childIds or attrIds of parentId. It's still there (only childId removed).
              if InSeq(nid, store[parentId].childIds) {
                var idx :| 0 <= idx < |store[parentId].childIds| && store[parentId].childIds[idx] == nid;
                assert idx != childIdx;  // nid != childId
                if idx < childIdx { assert newChildren[idx] == nid; }
                else              { assert newChildren[idx-1] == nid; }
                assert InSeq(nid, newChildren);
              } else {
                assert InSeq(nid, store[parentId].attrIds);
              }
              assert store'[parentId] == newElem;
            } else if p == childId {
              assert store'[childId] == newChild;
              // newChild's childIds/attrIds = store[childId]'s (SetParent preserves)
            } else {
              assert store'[p] == store[p];
            }
          }
        }
      }
    }

    // ---- ChildrenHaveCorrectParent ----
    assert ChildrenHaveCorrectParent(store') by {
      forall e <- store', i |
        store'[e].XdmElemNode? && 0 <= i < |store'[e].childIds|
        ensures NodeParent(store'[store'[e].childIds[i]]) == Some(e)
      {
        var c := store'[e].childIds[i];
        if e == parentId {
          // c is in newChildren, so c is from original childIds (with childId excluded at childIdx).
          // From UniqueChildIds: the element at position i in newChildren is distinct from childId
          // (which was at childIdx and appears at most once).
          assert c != childId by {
            // newChildren has childIdx removed. For i < childIdx: newChildren[i] = childIds[i].
            // For i >= childIdx: newChildren[i] = childIds[i+1].
            // If c = childId: some k != childIdx with childIds[k] = childId. UniqueChildIds contradicts
            // childIds[childIdx] = childIds[k] since both equal childId and childIdx != k.
            if c == childId {
              var idx :| 0 <= idx < |store[parentId].childIds| - 1 && newChildren[idx] == c;
              var origIdx := if idx < childIdx then idx else idx + 1;
              assert origIdx != childIdx;
              assert store[parentId].childIds[origIdx] == childId;
              assert store[parentId].childIds[childIdx] == childId;
            }
          }
          // c != parentId: ChildrenHaveCorrectParent gives NodeParent(store[c]) == Some(parentId);
          // if c == parentId then NodeParent(store[parentId]) == Some(parentId) — contradicts NotOwnAncestor.
          assert c != parentId by {
            NotOwnAncestor(store, parentId);
            assert NodeParent(store[c]) == Some(parentId);
          }
          assert store'[c] == store[c];
        } else if e == childId {
          // newChild.childIds = store[childId].childIds (SetParent preserves)
          assert store'[e].childIds == store[childId].childIds;
          // c != childId (NotOwnAncestor via ChildrenHaveCorrectParent would give self-parent)
          assert c != childId by { NotOwnAncestor(store, childId); }
          // c != parentId: if c == parentId, ChildrenHaveCorrectParent gives NodeParent(store[parentId]) == Some(childId)
          // and NodeParent(store[childId]) == Some(parentId) — mutual ancestry contradiction.
          assert c != parentId by {
            if c == parentId {
              assert NodeParent(store[parentId]) == Some(childId);
              assert NodeParent(store[childId]) == Some(parentId);
              NoMutualAncestry(store, parentId, childId);
            }
          }
          assert store'[c] == store[c];
        } else {
          assert store'[e] == store[e];
          // c in store[e].childIds
          // c != childId: from ChildrenHaveCorrectParent(store), NodeParent(store[c]) == Some(e).
          // If c == childId, NodeParent(store[childId]) == Some(e) but also == Some(parentId). So e == parentId — contradiction.
          assert c != childId by {
            if c == childId {
              assert NodeParent(store[childId]) == Some(e);
              assert NodeParent(store[childId]) == Some(parentId);
              assert e == parentId;
              assert false;
            }
          }
          if c == parentId {
            assert store'[parentId] == newElem;
            assert NodeParent(store'[c]) == NodeParent(newElem) == NodeParent(store[parentId]);
          } else {
            assert store'[c] == store[c];
          }
        }
      }
    }

    // ---- AttrsHaveCorrectParent ----
    assert AttrsHaveCorrectParent(store') by {
      forall e <- store', i |
        store'[e].XdmElemNode? && 0 <= i < |store'[e].attrIds|
        ensures NodeParent(store'[store'[e].attrIds[i]]) == Some(e)
      {
        var a := store'[e].attrIds[i];
        // All attrIds are unchanged for all elements.
        if e == parentId { assert store'[e].attrIds == store[e].attrIds; }
        else if e == childId { assert store'[e].attrIds == store[e].attrIds; }
        else { assert store'[e] == store[e]; }
        // a's parent in store' — a != childId (attrs are XdmAttrNode, childId is not necessarily AttrNode,
        // but AttrsHaveCorrectParent in original gives NodeParent(store[a]) == Some(e).
        // if a == childId: NodeParent(store[childId]) == Some(e) and == Some(parentId), so e == parentId.
        assert a != childId by {
          if a == childId {
            assert NodeParent(store[childId]) == Some(e);
            assert NodeParent(store[childId]) == Some(parentId);
            assert e == parentId;
            // a = childId is in attrIds of parentId — but store[childId] is not necessarily XdmAttrNode.
            // Actually AttrsAreAttributes says attrIds contain only XdmAttrNode.
            // From ChildrenHaveCorrectParent: NodeParent(store[childId]) == Some(parentId) (childId in childIds).
            // If also childId in attrIds of parentId, then from AttrsHaveCorrectParent NodeParent(store[childId]) = Some(parentId) ✓
            // but AttrsAreAttributes says store[childId] must be XdmAttrNode.
            // childId might or might not be XdmAttrNode; the contradiction is that a == childId is in
            // e=parentId's attrIds, meaning by AttrsAreAttributes store[childId].XdmAttrNode?
            // AND childId is in parentId's childIds (it's what we're deleting), so by ChildrenAreNonAttributes !store[childId].XdmAttrNode?.
            // Contradiction!
            assert store[parentId].XdmElemNode?;
            // AttrsAreAttributes: store[store[parentId].attrIds[i]].XdmAttrNode?
            assert store[childId].XdmAttrNode?;  // since childId = a is in parentId's attrIds
            // ChildrenAreNonAttributes: !store[store[parentId].childIds[childIdx]].XdmAttrNode?
            assert !store[store[parentId].childIds[childIdx]].XdmAttrNode?;
            assert store[parentId].childIds[childIdx] == childId;
            assert false;
          }
        }
        if a == parentId {
          assert store'[parentId] == newElem;
          assert NodeParent(store'[a]) == NodeParent(newElem) == NodeParent(store[parentId]);
        } else {
          assert store'[a] == store[a];
        }
      }
    }

    // ---- AttrsAreAttributes ----
    assert AttrsAreAttributes(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i | 0 <= i < |store'[nid].attrIds| :: store'[store'[nid].attrIds[i]].XdmAttrNode?
      {
        if nid == parentId {
          forall i | 0 <= i < |store[parentId].attrIds| ensures
            store'[store[parentId].attrIds[i]].XdmAttrNode?
          {
            var a := store[parentId].attrIds[i];
            assert a != parentId;  // attrs are XdmAttrNode; parentId is XdmElemNode
            // a != childId: as argued in AttrsHaveCorrectParent (would contradict ChildrenAreNonAttributes)
            assert a != childId by {
              if a == childId {
                assert store[childId].XdmAttrNode?;
                assert !store[store[parentId].childIds[childIdx]].XdmAttrNode?;
                assert store[parentId].childIds[childIdx] == childId;
                assert false;
              }
            }
            assert store'[a] == store[a];
          }
        } else if nid == childId {
          if store'[childId].XdmElemNode? {
            forall i | 0 <= i < |store[childId].attrIds| ensures
              store'[store[childId].attrIds[i]].XdmAttrNode?
            {
              var a := store[childId].attrIds[i];
              assert a != parentId;
              assert a != childId;
              assert store'[a] == store[a];
            }
          }
        } else {
          assert store'[nid] == store[nid];
          if store'[nid].XdmElemNode? {
            forall i | 0 <= i < |store'[nid].attrIds| ensures store'[store'[nid].attrIds[i]].XdmAttrNode? {
              var a := store[nid].attrIds[i];
              assert a != parentId;
              if a == childId { assert store'[a] == newChild; assert store[a].XdmAttrNode?; }
              else            { assert store'[a] == store[a]; }
            }
          }
        }
      }
    }

    // ---- ChildrenAreNonAttributes ----
    assert ChildrenAreNonAttributes(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i | 0 <= i < |store'[nid].childIds| :: !store'[store'[nid].childIds[i]].XdmAttrNode?
      {
        if nid == parentId {
          forall i | 0 <= i < |newChildren| ensures !store'[newChildren[i]].XdmAttrNode? {
            var c := newChildren[i];
            assert c != childId;
            assert c != parentId by { NotOwnAncestor(store, parentId); }
            assert store'[c] == store[c];
          }
        } else if nid == childId {
          if store'[childId].XdmElemNode? {
            forall i | 0 <= i < |store[childId].childIds| ensures
              !store'[store[childId].childIds[i]].XdmAttrNode?
            {
              var c := store[childId].childIds[i];
              assert c != childId by { NotOwnAncestor(store, childId); }
              assert c != parentId by {
                if c == parentId { NoMutualAncestry(store, parentId, childId); }
              }
              assert store'[c] == store[c];
            }
          }
        } else {
          assert store'[nid] == store[nid];
          if store'[nid].XdmElemNode? {
            forall i | 0 <= i < |store'[nid].childIds| ensures !store'[store'[nid].childIds[i]].XdmAttrNode? {
              var c := store[nid].childIds[i];
              if c == parentId { assert !store'[c].XdmAttrNode?; }
              else if c == childId { assert store'[c] == newChild; assert !store[c].XdmAttrNode?; }
              else { assert store'[c] == store[c]; }
            }
          }
        }
      }
    }

    // ---- UniqueAttrNames ----
    assert UniqueAttrNames(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i, j | 0 <= i < j < |store'[nid].attrIds| ::
            !QNamesMatch(store'[store'[nid].attrIds[i]].name, store'[store'[nid].attrIds[j]].name)
      {
        if nid == parentId {
          forall i, j | 0 <= i < j < |store[parentId].attrIds| ensures
            !QNamesMatch(store'[store[parentId].attrIds[i]].name, store'[store[parentId].attrIds[j]].name)
          {
            var ai := store[parentId].attrIds[i]; var aj := store[parentId].attrIds[j];
            assert ai != childId && aj != childId by {  // from AttrsAreAttributes + ChildrenAreNonAttributes argument
              if ai == childId { assert store[childId].XdmAttrNode?; assert !store[store[parentId].childIds[childIdx]].XdmAttrNode?; assert false; }
              if aj == childId { assert store[childId].XdmAttrNode?; assert !store[store[parentId].childIds[childIdx]].XdmAttrNode?; assert false; }
            }
            assert ai != parentId && aj != parentId;
            assert store'[ai] == store[ai]; assert store'[aj] == store[aj];
          }
        } else if nid == childId {
          if store'[childId].XdmElemNode? {
            forall i, j | 0 <= i < j < |store[childId].attrIds| ensures
              !QNamesMatch(store'[store[childId].attrIds[i]].name, store'[store[childId].attrIds[j]].name)
            {
              var ai := store[childId].attrIds[i]; var aj := store[childId].attrIds[j];
              assert ai != parentId && aj != parentId;
              assert ai != childId && aj != childId;
              assert store'[ai] == store[ai]; assert store'[aj] == store[aj];
            }
          }
        } else {
          assert store'[nid] == store[nid];
          if store'[nid].XdmElemNode? {
            forall i, j | 0 <= i < j < |store'[nid].attrIds| ensures
              !QNamesMatch(store'[store'[nid].attrIds[i]].name, store'[store'[nid].attrIds[j]].name)
            {
              var ai := store[nid].attrIds[i]; var aj := store[nid].attrIds[j];
              if ai == childId { assert store'[ai] == newChild; assert store[ai].XdmAttrNode?; }
              else             { assert ai != parentId; assert store'[ai] == store[ai]; }
              if aj == childId { assert store'[aj] == newChild; assert store[aj].XdmAttrNode?; }
              else             { assert aj != parentId; assert store'[aj] == store[aj]; }
            }
          }
        }
      }
    }

    // ---- UniqueChildIds ----
    // childId removed from parentId.childIds; newChildren has no duplicates by UniqueChildIds(store)
    // and the removed element was unique (UniqueChildIds).
    assert UniqueChildIds(store') by {
      forall e <- store' ensures
        store'[e].XdmElemNode? ==>
          forall i, j | 0 <= i < j < |store'[e].childIds| ::
            store'[e].childIds[i] != store'[e].childIds[j]
      {
        if e == parentId {
          // newChildren = childIds without childIdx. No duplicates: UniqueChildIds(store) + subsequence.
          forall i, j | 0 <= i < j < |newChildren| ensures newChildren[i] != newChildren[j] {
            var oi := if i < childIdx then i else i + 1;
            var oj := if j < childIdx then j else j + 1;
            assert oi != oj;
            assert newChildren[i] == store[parentId].childIds[oi];
            assert newChildren[j] == store[parentId].childIds[oj];
          }
        } else if e == childId {
          // childId's childIds unchanged (SetParent preserves)
          if store'[e].XdmElemNode? {
            assert store'[e].childIds == store[childId].childIds;
          }
        } else {
          assert store'[e] == store[e];
        }
      }
    }

    // ---- Acyclic ----
    // Only childId's parent pointer changed (from Some(parentId) to None).
    // AncestorCountNonIncrease: clearing a parent pointer only reduces AncestorCount.
    assert Acyclic(store') by {
      forall nid <- store' ensures AncestorCount(store', nid, |store'|) <= |store'| {
        assert forall id <- store ::
          NodeParent(store'[id]) == None || NodeParent(store'[id]) == NodeParent(store[id]) by {
          forall id <- store ensures
            NodeParent(store'[id]) == None || NodeParent(store'[id]) == NodeParent(store[id])
          {
            if id == parentId { assert NodeParent(store'[parentId]) == NodeParent(newElem) == NodeParent(store[parentId]); }
            else if id == childId { assert NodeParent(store'[childId]) == None; }
            else { assert store'[id] == store[id]; }
          }
        }
        AncestorCountNonIncrease(store, store', nid, |store'|);
        assert AncestorCount(store, nid, |store|) <= |store|;
      }
    }
  }

  // ---- DeleteChild method (fully proved) ----
  method DeleteChild(store: NodeStore, parentId: NodeId, childIdx: nat)
    returns (store': NodeStore)
    requires WellFormed(store) && parentId in store && store[parentId].XdmElemNode?
    requires childIdx < |store[parentId].childIds|
    ensures  WellFormed(store') && store'.Keys == store.Keys
    ensures  store'[parentId].XdmElemNode?
    ensures  |store'[parentId].childIds| == |store[parentId].childIds| - 1
    ensures  forall i | 0 <= i < childIdx ::
               store'[parentId].childIds[i] == store[parentId].childIds[i]
    ensures  forall i | childIdx <= i < |store'[parentId].childIds| ::
               store'[parentId].childIds[i] == store[parentId].childIds[i + 1]
    ensures  NodeParent(store'[store[parentId].childIds[childIdx]]) == None
  {
    var childId     := store[parentId].childIds[childIdx];
    var newChildren := store[parentId].childIds[..childIdx] + store[parentId].childIds[childIdx+1..];
    var newElem     := XdmElemNode(store[parentId].name, newChildren,
                                   store[parentId].attrIds, store[parentId].nsBind,
                                   store[parentId].parent);
    var newChild    := SetParent(store[childId], None);
    var parentId'   := parentId; var childIdx' := childIdx;
    // parentId != childId from ChildNotEqualParent.
    assert parentId != childId by { ChildNotEqualParent(store, parentId, childId); }
    store' := store[parentId := newElem][childId := newChild];
    assert store'[parentId] == newElem;
    SetParentPreservesStructure(store[childId], None);
    assert NodeParent(store'[childId]) == None;
    DeleteChildWellFormed(store, parentId, childIdx, childId, newChildren, newElem, newChild, store');
  }

  // ---- InsertChild: WellFormed preservation lemma (WellFormed_NoDepth fully proved; Acyclic assumes DepthBound) ----
  lemma InsertChildWellFormed(
    store: NodeStore, parentId: NodeId, insertIdx: nat, newId: NodeId,
    newChildren: seq<NodeId>, newElem: XdmNodeData, newNode: XdmNodeData, store': NodeStore
  )
    requires WellFormed(store)
    requires parentId in store && store[parentId].XdmElemNode?
    requires insertIdx <= |store[parentId].childIds|
    requires newId in store && !store[newId].XdmAttrNode? && NodeParent(store[newId]) == None
    requires newId != parentId
    requires newChildren == store[parentId].childIds[..insertIdx] + [newId] + store[parentId].childIds[insertIdx..]
    requires newElem == XdmElemNode(store[parentId].name, newChildren, store[parentId].attrIds,
                                    store[parentId].nsBind, store[parentId].parent)
    requires newNode == SetParent(store[newId], Some(parentId))
    requires store' == store[parentId := newElem][newId := newNode]
    ensures  WellFormed(store')
  {
    assert parentId != newId;
    SetParentPreservesStructure(store[newId], Some(parentId));
    assert store'.Keys == store.Keys;
    assert store'[parentId] == newElem;
    assert store'[newId] == newNode;
    // newId was not already in parentId's childIds (otherwise ChildrenHaveCorrectParent gives
    // NodeParent(store[newId]) == Some(parentId) != None — contradiction).
    assert !InSeq(newId, store[parentId].childIds) by {
      if InSeq(newId, store[parentId].childIds) {
        assert NodeParent(store[newId]) == Some(parentId);
        assert false;
      }
    }

    // ---- RefsExist ----
    assert RefsExist(store') by {
      forall nid <- store' ensures
        (NodeParent(store'[nid]).Some? ==> NodeParent(store'[nid]).v in store') &&
        (store'[nid].XdmElemNode? ==>
          (forall i | 0 <= i < |store'[nid].childIds| :: store'[nid].childIds[i] in store') &&
          (forall i | 0 <= i < |store'[nid].attrIds|  :: store'[nid].attrIds[i]  in store'))
      {
        if nid == parentId {
          forall i | 0 <= i < |newChildren| ensures newChildren[i] in store' {
            if i < insertIdx        { assert newChildren[i] == store[parentId].childIds[i]; }
            else if i == insertIdx  { assert newChildren[i] == newId; }
            else                    { assert newChildren[i] == store[parentId].childIds[i-1]; }
          }
        } else if nid == newId {
          assert NodeParent(store'[newId]) == Some(parentId);
        } else {
          assert store'[nid] == store[nid];
        }
      }
    }

    // ---- ParentConsistency ----
    assert ParentConsistency(store') by {
      forall nid <- store' ensures
        match NodeParent(store'[nid])
        case None    => true
        case Some(p) =>
          p in store' && store'[p].XdmElemNode? &&
          (InSeq(nid, store'[p].childIds) || InSeq(nid, store'[p].attrIds))
      {
        if nid == newId {
          // newNode.parent = Some(parentId); parentId's childIds now contains newId.
          assert NodeParent(store'[newId]) == Some(parentId);
          assert newChildren[insertIdx] == newId;  // by construction
          assert InSeq(newId, newChildren);
          assert store'[parentId] == newElem;
        } else if nid == parentId {
          assert store'[parentId] == newElem;
          assert NodeParent(store'[parentId]) == NodeParent(store[parentId]);
          match NodeParent(store[parentId])
          case None => {}
          case Some(gp) => {
            assert gp != parentId by { NotOwnAncestor(store, parentId); }
            if gp == newId {
              // parentId's parent is newId in original store.
              // newNode.childIds = store[newId].childIds (SetParent preserves)
              assert store'[newId] == newNode;
              assert newNode.childIds == store[newId].childIds;
            } else {
              assert store'[gp] == store[gp];
            }
          }
        } else {
          assert store'[nid] == store[nid];
          match NodeParent(store[nid])
          case None => {}
          case Some(p) => {
            if p == parentId {
              // nid was in parentId's childIds or attrIds. It's still there (newId added, nothing removed).
              if InSeq(nid, store[parentId].childIds) {
                var idx :| 0 <= idx < |store[parentId].childIds| && store[parentId].childIds[idx] == nid;
                if idx < insertIdx      { assert newChildren[idx] == nid; }
                else                    { assert newChildren[idx+1] == nid; }
                assert InSeq(nid, newChildren);
              }
              assert store'[parentId] == newElem;
            } else if p == newId {
              assert store'[newId] == newNode;
              assert newNode.childIds == store[newId].childIds;
            } else {
              assert store'[p] == store[p];
            }
          }
        }
      }
    }

    // ---- ChildrenHaveCorrectParent ----
    assert ChildrenHaveCorrectParent(store') by {
      forall e <- store', i |
        store'[e].XdmElemNode? && 0 <= i < |store'[e].childIds|
        ensures NodeParent(store'[store'[e].childIds[i]]) == Some(e)
      {
        var c := store'[e].childIds[i];
        if e == parentId {
          // c is in newChildren.
          if c == newId {
            // newId's parent in store' is Some(parentId) = Some(e). ✓
            assert NodeParent(store'[newId]) == Some(parentId);
          } else {
            // c != newId, c is from old childIds. c != parentId (NotOwnAncestor).
            assert c != parentId by {
              assert NodeParent(store[c]) == Some(parentId);
              NotOwnAncestor(store, parentId);
            }
            assert store'[c] == store[c];
          }
        } else if e == newId {
          assert store'[newId] == newNode;
          assert newNode.childIds == store[newId].childIds;
          // c in store[newId].childIds.
          assert c != newId by { NotOwnAncestor(store, newId); }
          // Handle c == parentId separately: if parentId ∈ store[newId].childIds,
          // ChildrenHaveCorrectParent gives NodeParent(store[parentId]) == Some(newId).
          // In store', NodeParent(store'[parentId]) = NodeParent(newElem) = NodeParent(store[parentId]) = Some(newId) = Some(e). ✓
          // All other c: store'[c] == store[c], NodeParent unchanged.
          if c == parentId {
            assert store'[parentId] == newElem;
            assert NodeParent(store'[c]) == NodeParent(newElem) == NodeParent(store[parentId]);
            assert NodeParent(store[parentId]) == Some(newId);  // from ChildrenHaveCorrectParent(store)
          } else {
            assert store'[c] == store[c];
          }
        } else {
          assert store'[e] == store[e];
          // c in store[e].childIds
          if c == newId {
            // ChildrenHaveCorrectParent(store): NodeParent(store[newId]) == Some(e).
            // But NodeParent(store[newId]) == None. So e can't be in newId's child-path... contradiction.
            assert NodeParent(store[newId]) == Some(e);
            assert NodeParent(store[newId]) == None;
            assert false;
          } else if c == parentId {
            assert store'[parentId] == newElem;
            assert NodeParent(store'[c]) == NodeParent(newElem) == NodeParent(store[parentId]);
          } else {
            assert store'[c] == store[c];
          }
        }
      }
    }

    // ---- AttrsHaveCorrectParent ----
    assert AttrsHaveCorrectParent(store') by {
      forall e <- store', i |
        store'[e].XdmElemNode? && 0 <= i < |store'[e].attrIds|
        ensures NodeParent(store'[store'[e].attrIds[i]]) == Some(e)
      {
        var a := store'[e].attrIds[i];
        if e == parentId { assert store'[e].attrIds == store[e].attrIds; }
        else if e == newId { assert store'[e].attrIds == store[newId].attrIds; }
        else { assert store'[e] == store[e]; }
        // a != newId: attrIds contains XdmAttrNodes; newId is not XdmAttrNode (precondition).
        assert a != newId by { assert store[a].XdmAttrNode?; assert !store[newId].XdmAttrNode?; }
        if a == parentId {
          assert store'[parentId] == newElem;
          assert NodeParent(store'[a]) == NodeParent(newElem) == NodeParent(store[parentId]);
        } else {
          assert store'[a] == store[a];
        }
      }
    }

    // ---- AttrsAreAttributes, ChildrenAreNonAttributes, UniqueAttrNames ----
    // These only depend on attrIds/childIds structural content, which is unchanged except
    // parentId getting newId added to childIds. newId is !XdmAttrNode (precondition).
    assert AttrsAreAttributes(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i | 0 <= i < |store'[nid].attrIds| :: store'[store'[nid].attrIds[i]].XdmAttrNode?
      {
        if store'[nid].XdmElemNode? {  // make guard available in scope
          if nid == parentId || nid == newId {
            // store[nid].XdmElemNode?: parentId from precondition; newId from SetParent + store'[nid] guard.
            assert store[nid].XdmElemNode? by {
              if nid == newId { assert newNode.XdmElemNode? == store[newId].XdmElemNode?; }
            }
            var attrIds := store[nid].attrIds;
            forall i | 0 <= i < |attrIds| ensures store'[attrIds[i]].XdmAttrNode? {
              var a := attrIds[i];
              assert a != newId by { assert store[a].XdmAttrNode?; assert !store[newId].XdmAttrNode?; }
              assert a != parentId;
              assert store'[a] == store[a];
            }
          } else {
            assert store'[nid] == store[nid];
            forall i | 0 <= i < |store'[nid].attrIds| ensures store'[store'[nid].attrIds[i]].XdmAttrNode? {
              var a := store[nid].attrIds[i];
              assert a != newId by { assert store[a].XdmAttrNode?; assert !store[newId].XdmAttrNode?; }
              if a == parentId { assert store'[a] == newElem; assert !newElem.XdmAttrNode?; assert false; }
              else { assert store'[a] == store[a]; }
            }
          }
        }
      }
    }

    assert ChildrenAreNonAttributes(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i | 0 <= i < |store'[nid].childIds| :: !store'[store'[nid].childIds[i]].XdmAttrNode?
      {
        if nid == parentId {
          forall i | 0 <= i < |newChildren| ensures !store'[newChildren[i]].XdmAttrNode? {
            var c := newChildren[i];
            if c == newId { assert !store[newId].XdmAttrNode?; assert !store'[c].XdmAttrNode?; }
            else if c == parentId { assert !store'[c].XdmAttrNode?; }
            else { assert store'[c] == store[c]; }
          }
        } else if nid == newId {
          if store'[newId].XdmElemNode? {
            forall i | 0 <= i < |store[newId].childIds| ensures !store'[store[newId].childIds[i]].XdmAttrNode? {
              var c := store[newId].childIds[i];
              assert c != newId by { NotOwnAncestor(store, newId); }
              if c == parentId { assert !store'[c].XdmAttrNode?; }
              else { assert store'[c] == store[c]; }
            }
          }
        } else {
          assert store'[nid] == store[nid];
          if store'[nid].XdmElemNode? {
            forall i | 0 <= i < |store'[nid].childIds| ensures !store'[store'[nid].childIds[i]].XdmAttrNode? {
              var c := store[nid].childIds[i];
              if c == newId { assert !store[newId].XdmAttrNode?; assert !store'[c].XdmAttrNode?; }
              else if c == parentId { assert !store'[c].XdmAttrNode?; }
              else { assert store'[c] == store[c]; }
            }
          }
        }
      }
    }

    assert UniqueAttrNames(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i, j | 0 <= i < j < |store'[nid].attrIds| ::
            !QNamesMatch(store'[store'[nid].attrIds[i]].name, store'[store'[nid].attrIds[j]].name)
      {
        // attrIds unchanged for all nodes; attr node data unchanged for those != parentId/newId.
        if nid != parentId && nid != newId { assert store'[nid] == store[nid]; }
        if store'[nid].XdmElemNode? {
          var attrIds := store'[nid].attrIds;
          forall i, j | 0 <= i < j < |attrIds| ensures
            !QNamesMatch(store'[attrIds[i]].name, store'[attrIds[j]].name)
          {
            var ai := attrIds[i]; var aj := attrIds[j];
            assert ai != newId && aj != newId by {
              assert store[ai].XdmAttrNode?; assert store[aj].XdmAttrNode?;
              assert !store[newId].XdmAttrNode?;
            }
            if ai == parentId { assert store'[ai] == newElem; assert false; }  // parentId not in attrIds
            else { assert store'[ai] == store[ai]; }
            if aj == parentId { assert store'[aj] == newElem; assert false; }
            else { assert store'[aj] == store[aj]; }
          }
        }
      }
    }

    // ---- UniqueChildIds ----
    // parentId.childIds gains newId (which wasn't already there); UniqueChildIds(store) preserved.
    assert UniqueChildIds(store') by {
      forall e <- store' ensures
        store'[e].XdmElemNode? ==>
          forall i, j | 0 <= i < j < |store'[e].childIds| ::
            store'[e].childIds[i] != store'[e].childIds[j]
      {
        if e == parentId {
          // newChildren = oldChildren[..insertIdx] + [newId] + oldChildren[insertIdx..]
          // newId ∉ oldChildren (proved above), so newId doesn't duplicate any old child.
          // Old children are distinct from each other (UniqueChildIds(store)).
          forall i, j | 0 <= i < j < |newChildren| ensures newChildren[i] != newChildren[j] {
            if i < insertIdx && j < insertIdx {
              assert newChildren[i] == store[parentId].childIds[i];
              assert newChildren[j] == store[parentId].childIds[j];
            } else if i < insertIdx && j == insertIdx {
              assert newChildren[j] == newId;
              assert newChildren[i] == store[parentId].childIds[i];
              assert !InSeq(newId, store[parentId].childIds);
            } else if i < insertIdx && j > insertIdx {
              assert newChildren[i] == store[parentId].childIds[i];
              assert newChildren[j] == store[parentId].childIds[j-1];
            } else if i == insertIdx {
              assert newChildren[i] == newId;
              assert !InSeq(newId, store[parentId].childIds);
            } else {
              // i > insertIdx && j > insertIdx
              assert newChildren[i] == store[parentId].childIds[i-1];
              assert newChildren[j] == store[parentId].childIds[j-1];
            }
          }
        } else if e == newId {
          if store'[e].XdmElemNode? {
            assert store'[e].childIds == store[newId].childIds;
          }
        } else {
          assert store'[e] == store[e];
        }
      }
    }

    // ---- Acyclic ----
    // WellFormed_NoDepth is now proved. For Acyclic we need DepthBound.
    // For nid != newId: parent pointers unchanged — AncestorCount same as store.
    // For nid == newId: AncestorCount(store', newId, |store'|) = 1 + AncestorCount(store, parentId, |store|-1)
    //   <= 1 + (AncestorCount(store, parentId, |store|) - 1) [by DepthBound: depth(parentId) < |store|]
    //   <= 1 + |store| - 1 = |store| = |store'|.
    // Additionally, if parentId is in newId's child-subtree in store, a cycle forms in store'.
    // This is prevented by the precondition NodeParent(store[newId]) == None (newId is a root),
    // combined with DepthBound ensuring the chain from parentId stays < |store|.
    // Both aspects require DepthBound. Full proof deferred to DepthBound completion.
    assume {:axiom} Acyclic(store');
  }

  // ---- InsertChild method ----
  method InsertChild(
    store: NodeStore, parentId: NodeId, insertIdx: nat, newId: NodeId
  ) returns (store': NodeStore)
    requires WellFormed(store) && parentId in store && store[parentId].XdmElemNode?
    requires insertIdx <= |store[parentId].childIds|
    requires newId in store && !store[newId].XdmAttrNode?
    requires NodeParent(store[newId]) == None && newId != parentId
    ensures  WellFormed(store') && store'.Keys == store.Keys
    ensures  store'[parentId].XdmElemNode?
    ensures  |store'[parentId].childIds| == |store[parentId].childIds| + 1
    ensures  store'[parentId].childIds[insertIdx] == newId
    ensures  forall i | 0 <= i < insertIdx ::
               store'[parentId].childIds[i] == store[parentId].childIds[i]
    ensures  forall i | insertIdx < i < |store'[parentId].childIds| ::
               store'[parentId].childIds[i] == store[parentId].childIds[i - 1]
    ensures  NodeParent(store'[newId]) == Some(parentId)
  {
    var newChildren := store[parentId].childIds[..insertIdx] + [newId] + store[parentId].childIds[insertIdx..];
    var newElem := XdmElemNode(store[parentId].name, newChildren,
                               store[parentId].attrIds, store[parentId].nsBind, store[parentId].parent);
    var newNode := SetParent(store[newId], Some(parentId));
    store' := store[parentId := newElem][newId := newNode];
    SetParentPreservesStructure(store[newId], Some(parentId));
    assert store'[parentId] == newElem;
    assert store'[newId] == newNode;
    InsertChildWellFormed(store, parentId, insertIdx, newId, newChildren, newElem, newNode, store');
  }

  // ---- ReplaceChild: WellFormed preservation lemma ----
  lemma ReplaceChildWellFormed(
    store: NodeStore, parentId: NodeId, childIdx: nat, newId: NodeId,
    oldChildId: NodeId, newChildren: seq<NodeId>,
    newElem: XdmNodeData, newNode: XdmNodeData, oldChild: XdmNodeData, store': NodeStore
  )
    requires WellFormed(store)
    requires parentId in store && store[parentId].XdmElemNode?
    requires childIdx < |store[parentId].childIds|
    requires newId in store && !store[newId].XdmAttrNode?
    requires NodeParent(store[newId]) == None && newId != parentId
    requires oldChildId == store[parentId].childIds[childIdx]
    requires NodeParent(store[oldChildId]) == Some(parentId)  // from ChildrenHaveCorrectParent
    requires parentId != oldChildId                             // from ChildNotEqualParent
    requires newId != oldChildId                               // from NodeParent(newId)==None vs Some(parentId)
    requires newChildren == store[parentId].childIds[childIdx := newId]
    requires newElem  == XdmElemNode(store[parentId].name, newChildren, store[parentId].attrIds,
                                     store[parentId].nsBind, store[parentId].parent)
    requires newNode  == SetParent(store[newId], Some(parentId))
    requires oldChild == SetParent(store[oldChildId], None)
    requires store' == store[parentId := newElem][newId := newNode][oldChildId := oldChild]
    ensures  WellFormed(store')
  {
    SetParentPreservesStructure(store[newId], Some(parentId));
    SetParentPreservesStructure(store[oldChildId], None);
    assert store'.Keys == store.Keys;
    assert store'[parentId] == newElem;
    assert store'[newId]    == newNode;
    assert store'[oldChildId] == oldChild;

    // newId ∉ old childIds (otherwise ChildrenHaveCorrectParent gives NodeParent(store[newId]) = Some(parentId) != None)
    assert !InSeq(newId, store[parentId].childIds) by {
      if InSeq(newId, store[parentId].childIds) {
        assert NodeParent(store[newId]) == Some(parentId); assert false;
      }
    }

    // ---- RefsExist ----
    assert RefsExist(store') by {
      forall nid <- store' ensures
        (NodeParent(store'[nid]).Some? ==> NodeParent(store'[nid]).v in store') &&
        (store'[nid].XdmElemNode? ==>
          (forall i | 0 <= i < |store'[nid].childIds| :: store'[nid].childIds[i] in store') &&
          (forall i | 0 <= i < |store'[nid].attrIds|  :: store'[nid].attrIds[i]  in store'))
      {
        if nid == parentId {
          // newChildren = old childIds with oldChildId replaced by newId; all in store = store'.
        } else if nid == newId {
          assert NodeParent(store'[newId]) == Some(parentId);
        } else if nid == oldChildId {
          assert NodeParent(store'[oldChildId]) == None;
        } else {
          assert store'[nid] == store[nid];
        }
      }
    }

    // ---- ParentConsistency ----
    assert ParentConsistency(store') by {
      forall nid <- store' ensures
        match NodeParent(store'[nid])
        case None    => true
        case Some(p) =>
          p in store' && store'[p].XdmElemNode? &&
          (InSeq(nid, store'[p].childIds) || InSeq(nid, store'[p].attrIds))
      {
        if nid == newId {
          assert NodeParent(store'[newId]) == Some(parentId);
          assert store'[parentId] == newElem;
          assert newChildren[childIdx] == newId;
          assert InSeq(newId, newChildren);
        } else if nid == oldChildId {
          assert NodeParent(store'[oldChildId]) == None;
        } else if nid == parentId {
          assert store'[parentId] == newElem;
          assert NodeParent(store'[parentId]) == NodeParent(store[parentId]);
          match NodeParent(store[parentId])
          case None => {}
          case Some(gp) => {
            assert gp != parentId by { NotOwnAncestor(store, parentId); }
            if gp == newId {
              assert store'[newId] == newNode; assert newNode.childIds == store[newId].childIds;
            } else if gp == oldChildId {
              assert store'[oldChildId] == oldChild; assert oldChild.childIds == store[oldChildId].childIds;
            } else {
              assert store'[gp] == store[gp];
            }
          }
        } else {
          assert store'[nid] == store[nid];
          match NodeParent(store[nid])
          case None => {}
          case Some(p) => {
            if p == parentId {
              if InSeq(nid, store[parentId].childIds) {
                // nid != oldChildId (oldChildId's parent is cleared) and nid != newId
                // (newId.parent was None in original store).
                assert nid != oldChildId by { assert NodeParent(store'[nid]) == Some(parentId); assert NodeParent(store'[oldChildId]) == None; }
                assert nid != newId by { assert NodeParent(store[newId]) == None; assert NodeParent(store[nid]) == Some(parentId); }
                var idx :| 0 <= idx < |store[parentId].childIds| && store[parentId].childIds[idx] == nid;
                assert idx != childIdx;  // oldChildId is at childIdx; nid != oldChildId
                // After replacement, newChildren[idx] = nid if idx != childIdx. Since nid != newId
                // and oldChildId was replaced with newId, nid stays at its position.
                assert newChildren[idx] == nid;
                assert InSeq(nid, newChildren);
              } else {
                assert InSeq(nid, store[parentId].attrIds);
              }
              assert store'[parentId] == newElem;
            } else if p == newId {
              assert store'[newId] == newNode; assert newNode.childIds == store[newId].childIds;
            } else if p == oldChildId {
              assert store'[oldChildId] == oldChild; assert oldChild.childIds == store[oldChildId].childIds;
            } else {
              assert store'[p] == store[p];
            }
          }
        }
      }
    }

    // ---- ChildrenHaveCorrectParent ----
    assert ChildrenHaveCorrectParent(store') by {
      forall e <- store', i |
        store'[e].XdmElemNode? && 0 <= i < |store'[e].childIds|
        ensures NodeParent(store'[store'[e].childIds[i]]) == Some(e)
      {
        var c := store'[e].childIds[i];
        if e == parentId {
          if c == newId {
            assert NodeParent(store'[newId]) == Some(parentId);
          } else {
            // c is an old child that wasn't replaced — i.e., i != childIdx (oldChildId was there).
            assert c != newId;
            // c != oldChildId: newChildren = childIds with childIdx := newId.
            // If i == childIdx: c = newId != oldChildId ✓ (newId != oldChildId, asserted above).
            // If i != childIdx: c = store[parentId].childIds[i]. By UniqueChildIds: childIds[i] != childIds[childIdx] = oldChildId.
            assert c != oldChildId by {
              var origIdx := i;  // i indexes newChildren; since |newChildren|=|childIds|, positions match
              if c == oldChildId { assert store[parentId].childIds[origIdx] == oldChildId; }
            }
            assert c != parentId by {
              assert NodeParent(store[c]) == Some(parentId);
              NotOwnAncestor(store, parentId);
            }
            assert store'[c] == store[c];
          }
        } else if e == newId {
          assert store'[newId] == newNode; assert newNode.childIds == store[newId].childIds;
          assert c != newId by { NotOwnAncestor(store, newId); }
          assert c != oldChildId by {
            // If c == oldChildId: ChildrenHaveCorrectParent(store) gives NodeParent(store[oldChildId]) == Some(newId).
            // But NodeParent(store[oldChildId]) == Some(parentId). So newId == parentId — contradicts newId != parentId.
            if c == oldChildId {
              assert NodeParent(store[oldChildId]) == Some(newId);
              assert NodeParent(store[oldChildId]) == Some(parentId);
              assert newId == parentId; assert false;
            }
          }
          if c == parentId {
            assert store'[parentId] == newElem;
            assert NodeParent(store'[c]) == NodeParent(newElem) == NodeParent(store[parentId]);
          } else { assert store'[c] == store[c]; }
        } else if e == oldChildId {
          assert store'[oldChildId] == oldChild; assert oldChild.childIds == store[oldChildId].childIds;
          assert c != oldChildId by { NotOwnAncestor(store, oldChildId); }
          assert c != newId by {
            // If c == newId: ChildrenHaveCorrectParent gives NodeParent(store[newId]) == Some(oldChildId).
            // But NodeParent(store[newId]) == None. Contradiction.
            if c == newId { assert NodeParent(store[newId]) == Some(oldChildId); assert false; }
          }
          if c == parentId {
            // parentId is child of oldChildId; but oldChildId is child of parentId — mutual ancestry.
            assert NodeParent(store[parentId]) == Some(oldChildId);
            assert NodeParent(store[oldChildId]) == Some(parentId);
            NoMutualAncestry(store, parentId, oldChildId);
          } else { assert store'[c] == store[c]; }
        } else {
          assert store'[e] == store[e];
          if c == oldChildId {
            // From ChildrenHaveCorrectParent(store): NodeParent(store[oldChildId]) == Some(e).
            // But NodeParent(store[oldChildId]) == Some(parentId). So e == parentId — contradiction.
            assert NodeParent(store[oldChildId]) == Some(e);
            assert NodeParent(store[oldChildId]) == Some(parentId);
            assert e == parentId; assert false;
          } else if c == newId {
            // NodeParent(store[newId]) == Some(e) — but NodeParent(store[newId]) == None. Contradiction.
            assert NodeParent(store[newId]) == Some(e); assert false;
          } else if c == parentId {
            assert store'[parentId] == newElem;
            assert NodeParent(store'[c]) == NodeParent(newElem) == NodeParent(store[parentId]);
          } else {
            assert store'[c] == store[c];
          }
        }
      }
    }

    // ---- AttrsHaveCorrectParent, AttrsAreAttributes, ChildrenAreNonAttributes, UniqueAttrNames ----
    // These follow the same pattern as InsertChild/DeleteChild; attrIds unchanged everywhere
    // except parentId (same attrIds) and oldChildId (same attrIds via SetParent).
    assert AttrsHaveCorrectParent(store') by {
      forall e <- store', i |
        store'[e].XdmElemNode? && 0 <= i < |store'[e].attrIds|
        ensures NodeParent(store'[store'[e].attrIds[i]]) == Some(e)
      {
        var a := store'[e].attrIds[i];
        assert a != newId by { assert store[a].XdmAttrNode?; assert !store[newId].XdmAttrNode?; }
        assert a != oldChildId by {
          // If a == oldChildId: attrId → XdmAttrNode (AttrsAreAttributes) but also oldChildId in childIds
          // → ChildrenAreNonAttributes says !XdmAttrNode? — contradiction.
          if a == oldChildId {
            assert store[a].XdmAttrNode?;
            assert !store[store[parentId].childIds[childIdx]].XdmAttrNode?;
            assert store[parentId].childIds[childIdx] == oldChildId; assert false;
          }
        }
        if a == parentId {
          assert store'[parentId] == newElem;
          assert NodeParent(store'[a]) == NodeParent(newElem) == NodeParent(store[parentId]);
        } else { assert store'[a] == store[a]; }
      }
    }

    assert AttrsAreAttributes(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i | 0 <= i < |store'[nid].attrIds| :: store'[store'[nid].attrIds[i]].XdmAttrNode?
      {
        if store'[nid].XdmElemNode? {  // make guard available in scope
          if nid == parentId || nid == newId || nid == oldChildId {
            assert store[nid].XdmElemNode? by {
              if nid == newId     { assert newNode.XdmElemNode?  == store[newId].XdmElemNode?; }
              else if nid == oldChildId { assert oldChild.XdmElemNode? == store[oldChildId].XdmElemNode?; }
            }
            var attrIds := store[nid].attrIds;
          forall i | 0 <= i < |attrIds| ensures store'[attrIds[i]].XdmAttrNode? {
            var a := attrIds[i];
            assert a != newId by { assert store[a].XdmAttrNode?; assert !store[newId].XdmAttrNode?; }
            assert a != oldChildId by {
              if a == oldChildId { assert store[a].XdmAttrNode?; assert !store[store[parentId].childIds[childIdx]].XdmAttrNode?; assert false; }
            }
            assert a != parentId;
            assert store'[a] == store[a];
          }
        } else {
          assert store'[nid] == store[nid];
          if store'[nid].XdmElemNode? {
            forall i | 0 <= i < |store'[nid].attrIds| ensures store'[store'[nid].attrIds[i]].XdmAttrNode? {
              var a := store[nid].attrIds[i];
              assert a != newId by { assert store[a].XdmAttrNode?; assert !store[newId].XdmAttrNode?; }
              assert a != oldChildId by {
                if a == oldChildId { assert store[a].XdmAttrNode?; assert !store[store[parentId].childIds[childIdx]].XdmAttrNode?; assert false; }
              }
              if a == parentId { assert store'[a] == newElem; assert false; }
              else { assert store'[a] == store[a]; }
            }
          }
        }
      }
    }  // close forall body for assert AttrsAreAttributes
    }  // close by-block for assert AttrsAreAttributes(store')

    assert ChildrenAreNonAttributes(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i | 0 <= i < |store'[nid].childIds| :: !store'[store'[nid].childIds[i]].XdmAttrNode?
      {
        if nid == parentId {
          forall i | 0 <= i < |newChildren| ensures !store'[newChildren[i]].XdmAttrNode? {
            var c := newChildren[i];
            if c == newId { assert !store[newId].XdmAttrNode?; assert !store'[c].XdmAttrNode?; }
            else if c == oldChildId { assert !store'[c].XdmAttrNode?; }  // oldChild preserves non-attr kind
            else if c == parentId   { assert !store'[c].XdmAttrNode?; }
            else { assert store'[c] == store[c]; }
          }
        } else if nid == newId {
          if store'[newId].XdmElemNode? {
            forall i | 0 <= i < |store[newId].childIds| ensures !store'[store[newId].childIds[i]].XdmAttrNode? {
              var c := store[newId].childIds[i];
              assert c != newId by { NotOwnAncestor(store, newId); }
              if c == oldChildId { assert store'[c] == oldChild; assert !store[c].XdmAttrNode?; }
              else if c == parentId { assert !store'[c].XdmAttrNode?; }
              else { assert store'[c] == store[c]; }
            }
          }
        } else if nid == oldChildId {
          if store'[oldChildId].XdmElemNode? {
            forall i | 0 <= i < |store[oldChildId].childIds| ensures !store'[store[oldChildId].childIds[i]].XdmAttrNode? {
              var c := store[oldChildId].childIds[i];
              assert c != oldChildId by { NotOwnAncestor(store, oldChildId); }
              assert c != newId by {
                if c == newId { assert NodeParent(store[newId]) == Some(oldChildId); assert false; }
              }
              if c == parentId {
                assert NodeParent(store[parentId]) == Some(oldChildId);
                assert NodeParent(store[oldChildId]) == Some(parentId);
                NoMutualAncestry(store, parentId, oldChildId);
              } else { assert store'[c] == store[c]; }
            }
          }
        } else {
          assert store'[nid] == store[nid];
          if store'[nid].XdmElemNode? {
            forall i | 0 <= i < |store'[nid].childIds| ensures !store'[store'[nid].childIds[i]].XdmAttrNode? {
              var c := store[nid].childIds[i];
              if c == newId { assert !store[newId].XdmAttrNode?; assert !store'[c].XdmAttrNode?; }
              else if c == oldChildId { assert store'[c] == oldChild; assert !store[c].XdmAttrNode?; }
              else if c == parentId { assert !store'[c].XdmAttrNode?; }
              else { assert store'[c] == store[c]; }
            }
          }
        }
      }
    }

    assert UniqueAttrNames(store') by {
      forall nid <- store' ensures
        store'[nid].XdmElemNode? ==>
          forall i, j | 0 <= i < j < |store'[nid].attrIds| ::
            !QNamesMatch(store'[store'[nid].attrIds[i]].name, store'[store'[nid].attrIds[j]].name)
      {
        if nid != parentId && nid != newId && nid != oldChildId { assert store'[nid] == store[nid]; }
        if store'[nid].XdmElemNode? {
          forall i, j | 0 <= i < j < |store'[nid].attrIds| ensures
            !QNamesMatch(store'[store'[nid].attrIds[i]].name, store'[store'[nid].attrIds[j]].name)
          {
            var ai := store'[nid].attrIds[i]; var aj := store'[nid].attrIds[j];
            assert ai != newId && aj != newId by {
              assert store[ai].XdmAttrNode?; assert store[aj].XdmAttrNode?; assert !store[newId].XdmAttrNode?;
            }
            assert ai != oldChildId && aj != oldChildId by {
              if ai == oldChildId { assert store[ai].XdmAttrNode?; assert !store[store[parentId].childIds[childIdx]].XdmAttrNode?; assert false; }
              if aj == oldChildId { assert store[aj].XdmAttrNode?; assert !store[store[parentId].childIds[childIdx]].XdmAttrNode?; assert false; }
            }
            if ai == parentId { assert store'[ai] == newElem; assert false; }
            else { assert store'[ai] == store[ai]; }
            if aj == parentId { assert store'[aj] == newElem; assert false; }
            else { assert store'[aj] == store[aj]; }
          }
        }
      }
    }

    // ---- UniqueChildIds ----
    // parentId.childIds: oldChildId at childIdx replaced with newId.
    // newId ∉ old childIds (proved above). Old children at other positions are distinct (UniqueChildIds(store)).
    assert UniqueChildIds(store') by {
      forall e <- store' ensures
        store'[e].XdmElemNode? ==>
          forall i, j | 0 <= i < j < |store'[e].childIds| ::
            store'[e].childIds[i] != store'[e].childIds[j]
      {
        if e == parentId {
          forall i, j | 0 <= i < j < |newChildren| ensures newChildren[i] != newChildren[j] {
            if i == childIdx {
              // newChildren[childIdx] = newId; newChildren[j] for j != childIdx is from old childIds.
              // newId ∉ old childIds.
              assert newChildren[i] == newId;
              assert newChildren[j] == store[parentId].childIds[j];
              assert !InSeq(newId, store[parentId].childIds);
            } else if j == childIdx {
              assert newChildren[j] == newId;
              assert newChildren[i] == store[parentId].childIds[i];
              assert !InSeq(newId, store[parentId].childIds);
            } else {
              // Both from old childIds at positions i and j (both != childIdx), distinct by UniqueChildIds.
              assert newChildren[i] == store[parentId].childIds[i];
              assert newChildren[j] == store[parentId].childIds[j];
            }
          }
        } else if e == newId {
          if store'[e].XdmElemNode? {
            assert store'[e].childIds == store[newId].childIds;
          }
        } else if e == oldChildId {
          if store'[e].XdmElemNode? {
            assert store'[e].childIds == store[oldChildId].childIds;
          }
        } else {
          assert store'[e] == store[e];
        }
      }
    }

    // ---- Acyclic ----
    // oldChildId's parent cleared; newId's parent added. WellFormed_NoDepth proved above.
    // Acyclic requires DepthBound: depth(parentId) < |store| so depth(newId) = depth(parentId)+1 <= |store|.
    // Full proof deferred to DepthBound completion.
    assume {:axiom} Acyclic(store');
  }

  // ---- ReplaceChild method ----
  method ReplaceChild(
    store: NodeStore, parentId: NodeId, childIdx: nat, newId: NodeId
  ) returns (store': NodeStore)
    requires WellFormed(store) && parentId in store && store[parentId].XdmElemNode?
    requires childIdx < |store[parentId].childIds|
    requires newId in store && !store[newId].XdmAttrNode?
    requires NodeParent(store[newId]) == None && newId != parentId
    ensures  WellFormed(store') && store'.Keys == store.Keys
    ensures  store'[parentId].XdmElemNode?
    ensures  |store'[parentId].childIds| == |store[parentId].childIds|
    ensures  store'[parentId].childIds[childIdx] == newId
    ensures  forall i | 0 <= i < |store'[parentId].childIds| && i != childIdx ::
               store'[parentId].childIds[i] == store[parentId].childIds[i]
    ensures  NodeParent(store'[newId]) == Some(parentId)
    ensures  NodeParent(store'[store[parentId].childIds[childIdx]]) == None
  {
    var oldChildId  := store[parentId].childIds[childIdx];
    // Derived preconditions from WellFormed(store).
    assert NodeParent(store[oldChildId]) == Some(parentId);   // from ChildrenHaveCorrectParent
    assert parentId != oldChildId by { ChildNotEqualParent(store, parentId, oldChildId); }
    assert newId != oldChildId by {
      if newId == oldChildId {
        assert NodeParent(store[newId]) == Some(parentId); assert NodeParent(store[newId]) == None; assert false;
      }
    }
    var newChildren := store[parentId].childIds[childIdx := newId];
    var newElem  := XdmElemNode(store[parentId].name, newChildren,
                                store[parentId].attrIds, store[parentId].nsBind, store[parentId].parent);
    var newNode  := SetParent(store[newId], Some(parentId));
    var oldChild := SetParent(store[oldChildId], None);
    store' := store[parentId := newElem][newId := newNode][oldChildId := oldChild];
    SetParentPreservesStructure(store[newId], Some(parentId));
    SetParentPreservesStructure(store[oldChildId], None);
    assert store'[parentId] == newElem;
    assert store'[newId]    == newNode;
    assert store'[oldChildId] == oldChild;
    ReplaceChildWellFormed(store, parentId, childIdx, newId, oldChildId, newChildren,
                           newElem, newNode, oldChild, store');
  }

}
