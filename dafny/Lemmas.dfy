// Lemmas.dfy — Key verification lemmas for the E4X prototype
//
// This module contains the machine-checked proofs of the most important
// properties of the E4X implementation.  The proofs are stated as Dafny
// lemmas that Dafny's SMT-based verifier checks automatically at compile time.
//
// Property catalogue (each is a formal theorem about the implementation):
//
//   L1  LengthAlwaysOne               length() == 1 for any node
//   L2  NodeKindStringInRange         nodeKind() ∈ valid-strings
//   L3  NumericZeroReturnsSelf        Get(x,"0") == [x]
//   L4  NumericNonZeroReturnsEmpty    Get(x,i) == [] when i > 0
//   L5  HasPropertyIffGetNonEmpty     HasProperty(x,k) ⟺ |Get(x,k)| > 0
//   L6  GetAttrQueryReturnsAttrs      every node in Get(x,@q) is Attribute
//   L7  GetNamedQueryReturnsElements  every node in Get(x,"foo") is Element
//   L8  TextSubsetOfChildren          |text(x)| ≤ |x.children|
//   L9  CommentsSubsetOfChildren      |comments(x)| ≤ |x.children|
//   L10 ElementsSubsetOfChildren      |elements(x,n)| ≤ |x.children|
//   L11 ChildrenAreNotAttributes      no node in children(x) is Attribute
//   L12 AttributesAreAllAttributes    every node in attributes(x) is Attribute
//   L13 SimpleComplexComplement       for element x: hasSimpleContent ⟺ !hasComplexContent
//   L14 ChildrenPartition             |elements|+|text|+|comments|+|PIs| == |children|
//   L15 GetWildcardNoneIsChildren     Get(x, ChildQuery("*",None)) == x.children
//
// Dafny target: --target js  (lemmas are erased in the compiled output)

module E4XLemmas {

  import opened E4XTypes
  import opened E4XCore
  import opened E4XPrototype

  // =========================================================================
  // L1 — length() always returns 1  (§13.4.4.20)
  // =========================================================================
  lemma LengthAlwaysOne(x: XMLNode)
    ensures length(x) == 1
  {
    // Direct from the function body.
  }

  // =========================================================================
  // L2 — nodeKind() always returns a valid class string  (§13.4.4.25)
  // =========================================================================
  lemma NodeKindStringInRange(x: XMLNode)
    ensures nodeKind(x) in
      {"element","attribute","text","comment","processing-instruction"}
  {
    // Direct from NodeKindString's ensures clause.
  }

  // =========================================================================
  // L3 — Get(x, NumericKey(0)) == [x]  (§9.1.1.1 step 1)
  //
  // Justification: the spec converts x to a length-1 XMLList, then
  // calls [[Get]] on that list with index 0, which returns x[0] == x.
  // =========================================================================
  lemma NumericZeroReturnsSelf(x: XMLNode)
    requires WellFormed(x)
    ensures Get(x, NumericKey(0)) == [x]
  {
    // Direct from the Get match arm: NumericKey(0) → [x].
  }

  // =========================================================================
  // L4 — Get(x, NumericKey(i)) == [] when i ≠ 0  (§9.1.1.1 step 1)
  // =========================================================================
  lemma NumericNonZeroReturnsEmpty(x: XMLNode, i: nat)
    requires WellFormed(x) && i != 0
    ensures Get(x, NumericKey(i)) == []
  {
    // Direct from the Get match arm: NumericKey(i) where i != 0 → [].
  }

  // =========================================================================
  // L5 — HasProperty(x, k) ⟺ |Get(x, k)| > 0  (§9.1.1.1 / §9.1.1.6)
  //
  // This is the fundamental correspondence between the two operations.
  // =========================================================================
  lemma HasPropertyIffGetNonEmpty(x: XMLNode, key: XMLPropertyKey)
    requires WellFormed(x)
    ensures HasProperty(x, key) <==> |Get(x, key)| > 0
  {
    match key {
      // -----------------------------------------------------------------------
      // Numeric: HasProperty = (i==0); Get = [x] if i==0, [] otherwise.
      // -----------------------------------------------------------------------
      case NumericKey(i) => {
        // Both sides reduce to (i == 0).
      }
      // -----------------------------------------------------------------------
      // Attribute query: HasProperty = AttrExists(...); Get = FilterAttrs(...).
      // AttrExists is true iff FilterAttrs is non-empty.
      // -----------------------------------------------------------------------
      case AttrQuery(localName, uri) => {
        AttrExistsIffFilterNonEmpty(x.attributes, localName, uri);
      }
      // -----------------------------------------------------------------------
      // Child query: wildcard vs named handled by nested if
      // (Dafny 4 does not support 'case P if G =>' guards in match statements).
      // -----------------------------------------------------------------------
      case ChildQuery(localName, uri) => {
        if localName == "*" {
          if uri.None? {
            // ChildExistsWildcard(_, None) = |children| > 0
            // FilterChildrenWildcard(_, None) = children  (postcondition)
            // So both sides reduce to |x.children| > 0.
            assert ChildExistsWildcard(x.children, None) <==> |x.children| > 0;
            assert FilterChildrenWildcard(x.children, None) == x.children;
          } else {
            // URI-restricted wildcard: both sides check for an element in namespace.
            ChildExistsWildcardSomeIffFilterNonEmpty(x.children, uri.value);
          }
        } else {
          // Named child query.
          ChildExistsNamedIffFilterNonEmpty(x.children, localName, uri);
        }
      }
    }
  }

  // =========================================================================
  // L6 — Every node returned by an AttrQuery is an Attribute node
  // (directly follows from Get's ensures, stated here for documentation)
  // =========================================================================
  lemma GetAttrQueryReturnsAttrs(x: XMLNode, localName: string, uri: Option<string>)
    requires WellFormed(x)
    ensures forall i | 0 <= i < |Get(x, AttrQuery(localName, uri))|
              :: Get(x, AttrQuery(localName, uri))[i].kind == Attribute
  {
    // Direct from Get's ensures clause.
  }

  // =========================================================================
  // L7 — Every node returned by a named ChildQuery is an Element node
  // =========================================================================
  lemma GetNamedQueryReturnsElements(
    x: XMLNode, localName: string, uri: Option<string>
  )
    requires WellFormed(x) && localName != "*"
    ensures forall i | 0 <= i < |Get(x, ChildQuery(localName, uri))|
              :: Get(x, ChildQuery(localName, uri))[i].kind == Element
  {
    // Direct from Get's ensures clause.
  }

  // =========================================================================
  // L8 — |text(x)| ≤ |x.children|
  // =========================================================================
  lemma TextSubsetOfChildren(x: XMLNode)
    requires WellFormed(x)
    ensures |text(x)| <= |x.children|
  {
    // Direct from Prototype.text's ensures clause (inherited from FilterByKind).
  }

  // =========================================================================
  // L9 — |comments(x)| ≤ |x.children|
  // =========================================================================
  lemma CommentsSubsetOfChildren(x: XMLNode)
    requires WellFormed(x)
    ensures |comments(x)| <= |x.children|
  {
    // Direct from Prototype.comments ensures.
  }

  // =========================================================================
  // L10 — |elements(x,n)| ≤ |x.children|
  // =========================================================================
  lemma ElementsSubsetOfChildren(x: XMLNode, localName: string)
    requires WellFormed(x)
    ensures |elements(x, localName)| <= |x.children|
  {
    // Direct from Prototype.elements ensures.
  }

  // =========================================================================
  // L11 — No node in children(x) is an Attribute node
  // =========================================================================
  lemma ChildrenAreNotAttributes(x: XMLNode)
    requires WellFormed(x)
    ensures forall i | 0 <= i < |children(x)| :: children(x)[i].kind != Attribute
  {
    // children(x) == x.children (Prototype.children ensures).
    // WellFormed(x) for Element: x.children[i].kind != Attribute for all i.
    // For non-element x: x.children == [] so vacuously true.
  }

  // =========================================================================
  // L12 — Every node in attributes(x) is an Attribute node
  // =========================================================================
  lemma AttributesAreAllAttributes(x: XMLNode)
    requires WellFormed(x)
    ensures forall i | 0 <= i < |attributes(x)| :: attributes(x)[i].kind == Attribute
  {
    // attributes(x) == x.attributes (Prototype.attributes ensures).
    // WellFormed(x) for Element: x.attributes[i].kind == Attribute for all i.
  }

  // =========================================================================
  // L13 — For an element node: hasSimpleContent ⟺ !hasComplexContent  (§13.4.4.15/16)
  //
  // Comment and PI nodes return false for both, so the complement only holds
  // for element nodes.
  // =========================================================================
  lemma SimpleComplexComplement(x: XMLNode)
    requires WellFormed(x) && x.kind == Element
    ensures hasSimpleContent(x) <==> !hasComplexContent(x)
  {
    // hasComplexContent(x) = exists i :: x.children[i].kind == Element
    // hasSimpleContent(x)  = !(exists i :: x.children[i].kind == Element)
    // These are logical negations of each other.
  }

  // =========================================================================
  // L14 — Partition of children: the four node-kind groups are exhaustive
  //       and disjoint, so their total size equals |children|.
  //
  // |elements("*")| + |text()| + |comments()| + |processingInstructions("*")|
  //   == |children()|
  //
  // This is a key structural invariant: every child node is exactly one
  // of (Element, Text, Comment, ProcessingInstruction).
  // =========================================================================
  lemma ChildrenPartition(x: XMLNode)
    requires WellFormed(x) && x.kind == Element
    ensures
      |elements(x, "*")| + |text(x)| + |comments(x)| +
      |processingInstructions(x, "*")| == |x.children|
  {
    ChildrenPartitionSeq(x.children);
  }

  // =========================================================================
  // L15 — Get(x, ChildQuery("*", None)) == x.children
  // =========================================================================
  lemma GetWildcardNoneIsChildren(x: XMLNode)
    requires WellFormed(x)
    ensures Get(x, ChildQuery("*", None)) == x.children
  {
    // Get match arm: ChildQuery("*", None) → FilterChildrenWildcard(children, None)
    // FilterChildrenWildcard postcondition: uri.None? ==> result == children.
  }

  // =========================================================================
  // Auxiliary sub-lemmas
  // =========================================================================

  // AttrExists ↔ FilterAttrs non-empty.
  // Precondition: kind == Attribute && WellFormed (name.Some? is checked inside AttrNameMatches).
  lemma AttrExistsIffFilterNonEmpty(
    attrs: seq<XMLNode>, localName: string, uri: Option<string>
  )
    requires forall i | 0 <= i < |attrs|
               :: attrs[i].kind == Attribute && WellFormed(attrs[i])
    ensures AttrExists(attrs, localName, uri) <==>
            |FilterAttrs(attrs, localName, uri)| > 0
    decreases |attrs|
  {
    if attrs == [] {
      // Both false.
    } else if AttrNameMatches(attrs[0], localName, uri) {
      // attrs[0] matches: AttrExists is witnessed by index 0;
      // FilterAttrs prepends attrs[0] so the result is non-empty.
    } else {
      // Inductive step on the tail.
      AttrExistsIffFilterNonEmpty(attrs[1..], localName, uri);
    }
  }

  // ChildExistsNamed ↔ FilterChildrenNamed non-empty.
  lemma ChildExistsNamedIffFilterNonEmpty(
    children: seq<XMLNode>, localName: string, uri: Option<string>
  )
    requires localName != "*"
    requires forall i | 0 <= i < |children|
               :: children[i].kind != Attribute && WellFormed(children[i])
    ensures ChildExistsNamed(children, localName, uri) <==>
            |FilterChildrenNamed(children, localName, uri)| > 0
    decreases |children|
  {
    if children == [] {
      // Both false.
    } else if children[0].kind == Element
           && children[0].name.Some?
           && ElemNameMatches(children[0], localName, uri) {
      // children[0] matches.
    } else {
      // Inductive step.
      ChildExistsNamedIffFilterNonEmpty(children[1..], localName, uri);
    }
  }

  // ChildExistsWildcard(_, Some(u)) ↔ FilterChildrenByUri non-empty.
  lemma ChildExistsWildcardSomeIffFilterNonEmpty(
    children: seq<XMLNode>, uri: string
  )
    requires forall i | 0 <= i < |children|
               :: children[i].kind != Attribute && WellFormed(children[i])
    ensures (exists i | 0 <= i < |children|
               :: (children[i].kind == Element
                  && children[i].name.Some?
                  && children[i].name.value.uri == Some(uri)))
            <==> |FilterChildrenByUri(children, uri)| > 0
    decreases |children|
  {
    if children == [] {
      // Both false.
    } else if children[0].kind == Element
           && children[0].name.Some?
           && children[0].name.value.uri == Some(uri) {
      // children[0] matches.
    } else {
      // Inductive step.
      ChildExistsWildcardSomeIffFilterNonEmpty(children[1..], uri);
    }
  }

  // Partition sub-lemma: operates on a seq, proves the count identity.
  // Every child has exactly one of the four non-Attribute kinds.
  lemma ChildrenPartitionSeq(cs: seq<XMLNode>)
    requires forall i | 0 <= i < |cs|
               :: cs[i].kind != Attribute && WellFormed(cs[i])
    ensures
      |ElementsAll(cs)| + |FilterByKind(cs, Text)| +
      |FilterByKind(cs, Comment)| + |FilterByKind(cs, ProcessingInstruction)| == |cs|
    decreases |cs|
  {
    if cs == [] {
      // Base: 0 + 0 + 0 + 0 == 0.
    } else {
      // Inductive step: peel off head.
      ChildrenPartitionSeq(cs[1..]);
      // cs[0].kind is one of {Element, Text, Comment, ProcessingInstruction}
      // (not Attribute, by precondition).
      // Each filter function adds exactly 1 to exactly one group.
    }
  }

}
