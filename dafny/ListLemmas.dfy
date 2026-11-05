// ListLemmas.dfy — Key verification lemmas for the XMLList prototype
//
// Extends the XML-node lemma catalogue (Lemmas.dfy L1–L15) with
// corresponding properties for XMLList.
//
// Lemma catalogue:
//
//   L_XL1  ListLengthIsSize           length(list) == |list|
//   L_XL2  ListChildrenNoAttributes   no Attribute in children(list)
//   L_XL3  ListAttributesAllAttrs     all Attribute in attributes(list)
//   L_XL4  ListElementsAllElements    all Element in elements(list, name)
//   L_XL5  ListTextAllText            all Text in text(list)
//   L_XL6  ListCommentsAllComments    all Comment in comments(list)
//   L_XL7  ListPIsAllPIs              all PI in processingInstructions(list, name)
//   L_XL8  ListSimpleComplexComplement
//               hasSimpleContent(list) ⟺ !hasComplexContent(list)
//               for all non-empty lists where every item is an Element node
//   L_XL9  ListHasPropertyIffGetNonEmpty
//               HasProperty(list, key) ⟺ |Get(list, key)| > 0
//   L_XL10 ListChildrenPartition
//               |elements("*")| + |text| + |comments| + |PIs("*")|
//               == |children(list)|
//
// Dafny target: --target js  (lemmas erased in compiled output)

module E4XListLemmas {

  import opened E4XTypes
  import opened E4XListPrototype  // list functions: length, children, attributes, etc.
  import opened E4XLemmas         // XML node lemmas: SimpleComplexComplement, ChildrenPartition, etc.
  // E4XPrototype and E4XCore are NOT opened to avoid name clashes with E4XListPrototype;
  // they are accessed via qualified names where needed.
  import E4XPrototype
  import E4XCore

  // =========================================================================
  // L_XL1 — length(list) == |list|
  // (Directly from the function body; stated for documentation.)
  // =========================================================================
  lemma ListLengthIsSize(list: XMLList)
    ensures length(list) == |list|
  {
    // Direct from the function definition.
  }

  // =========================================================================
  // L_XL2 — no Attribute node in children(list)
  // =========================================================================
  lemma ListChildrenNoAttributes(list: XMLList)
    requires WellFormedList(list)
    ensures forall i | 0 <= i < |children(list)| :: children(list)[i].kind != Attribute
  {
    // Directly from children's ensures clause.
  }

  // =========================================================================
  // L_XL3 — every node in attributes(list) is an Attribute
  // =========================================================================
  lemma ListAttributesAllAttrs(list: XMLList)
    requires WellFormedList(list)
    ensures forall i | 0 <= i < |attributes(list)| :: attributes(list)[i].kind == Attribute
  {
    // Directly from attributes' ensures clause.
  }

  // =========================================================================
  // L_XL4 — every node in elements(list, name) is an Element
  // =========================================================================
  lemma ListElementsAllElements(list: XMLList, localName: string)
    requires WellFormedList(list)
    ensures forall i | 0 <= i < |elements(list, localName)| ::
              elements(list, localName)[i].kind == Element
  {
    // Directly from elements' ensures clause.
  }

  // =========================================================================
  // L_XL5 — every node in text(list) is a Text node
  // =========================================================================
  lemma ListTextAllText(list: XMLList)
    requires WellFormedList(list)
    ensures forall i | 0 <= i < |text(list)| :: text(list)[i].kind == Text
  {
    // Directly from text's ensures clause.
  }

  // =========================================================================
  // L_XL6 — every node in comments(list) is a Comment
  // =========================================================================
  lemma ListCommentsAllComments(list: XMLList)
    requires WellFormedList(list)
    ensures forall i | 0 <= i < |comments(list)| :: comments(list)[i].kind == Comment
  {
    // Directly from comments' ensures clause.
  }

  // =========================================================================
  // L_XL7 — every node in processingInstructions(list, name) is a PI
  // =========================================================================
  lemma ListPIsAllPIs(list: XMLList, targetName: string)
    requires WellFormedList(list)
    ensures forall i | 0 <= i < |processingInstructions(list, targetName)| ::
              processingInstructions(list, targetName)[i].kind == ProcessingInstruction
  {
    // Directly from processingInstructions' ensures clause.
  }

  // =========================================================================
  // L_XL8 — hasSimpleContent(list) ⟺ !hasComplexContent(list)
  //
  // Analysis of when the complement holds:
  //   |list|==0:              simple=true,  complex=false → ✓
  //   |list|==1, Element:     L13 gives complement         → ✓
  //   |list|==1, Text/Attr:   simple=true,  complex=false  → ✓
  //   |list|==1, Comment/PI:  simple=false, complex=false  → FALSE (both false!)
  //   |list|>1:               simple=false, complex=true   → ✓
  //
  // Comment and PI nodes are exceptions: neither simple nor complex.
  // The complement therefore holds for all lists EXCEPT single-item Comment/PI lists.
  //
  // Precondition: either the list is not a singleton, or the single item is
  // not a Comment or ProcessingInstruction.
  // =========================================================================
  lemma ListSimpleComplexComplement(list: XMLList)
    requires WellFormedList(list)
    requires |list| != 1 ||
             (list[0].kind != Comment && list[0].kind != ProcessingInstruction)
    ensures hasSimpleContent(list) <==> !hasComplexContent(list)
  {
    if |list| == 0 {
      // simple=true, complex=false. ✓
    } else if |list| == 1 {
      var x := list[0];
      // x is not Comment or ProcessingInstruction (from precondition).
      if x.kind == Element {
        // Apply L13 (SimpleComplexComplement for XML nodes).
        SimpleComplexComplement(x);
      }
      // Text and Attribute: simple=true, complex=false. Complement holds trivially.
    } else {
      // |list| > 1: simple=false, complex=true. ✓
    }
  }

  // =========================================================================
  // L_XL9 — HasProperty(list, key) ⟺ |Get(list, key)| > 0
  // (Directly from the definition of HasProperty.)
  // =========================================================================
  lemma ListHasPropertyIffGetNonEmpty(list: XMLList, key: XMLPropertyKey)
    requires WellFormedList(list)
    ensures HasProperty(list, key) <==> |Get(list, key)| > 0
  {
    // Direct from HasProperty's definition.
  }

  // =========================================================================
  // L_XL10 — Children partition for XMLList
  //
  // |elements("*")| + |text| + |comments| + |PIs("*")| == |children(list)|
  //
  // Proof: by induction on list.  For each item x:
  //   If x is Element:  by L14 (ChildrenPartition), the four groups partition
  //                     x's children.
  //   Otherwise:        x's children = [] and all four groups return [], so
  //                     0 + 0 + 0 + 0 == 0. ✓
  // =========================================================================
  lemma ListChildrenPartition(list: XMLList)
    requires WellFormedList(list)
    ensures |elements(list, "*")| + |text(list)| + |comments(list)| +
            |processingInstructions(list, "*")| == |children(list)|
    decreases |list|
  {
    if list == [] {
      // All sums are 0. ✓
    } else {
      var x := list[0];
      var rest := list[1..];
      // IH:
      ListChildrenPartition(rest);
      // Per-item contribution:
      if x.kind == Element {
        // L14: partition holds for x's children.
        ChildrenPartition(x);
        // |elements(x,"*")| + |text(x)| + |comments(x)| + |PIs(x,"*")| == |children(x)|
      } else {
        // Non-element: all four groups return [] for x.
        // E4XPrototype.children(x) == x.children == [] (from WellFormed for non-elements)
        // All filter functions on [] return [].
      }
      // The flatMap sums decompose as:
      // |elements(list,"*")| = |elements(x,"*")| + |elements(rest,"*")|
      // etc. (from the flatMap definitions)
      // And |children(list)| = |children(x)| + |children(rest)|.
      // So the partition equation follows from the per-item and IH equations.
      // Dafny verifies this by unfolding the recursive definitions.
    }
  }

  // =========================================================================
  // Auxiliary: for non-element nodes, children() returns [].
  // This supports the base case of ListChildrenPartition above.
  // =========================================================================
  lemma NonElementChildrenEmpty(x: XMLNode)
    requires WellFormed(x)
    requires x.kind != Element
    ensures E4XPrototype.children(x) == []
    ensures E4XPrototype.text(x) == []
    ensures E4XPrototype.comments(x) == []
    ensures E4XPrototype.processingInstructions(x, "*") == []
    ensures E4XPrototype.elements(x, "*") == []
  {
    // For non-element WellFormed nodes, x.children == [] (from WellFormed definition).
    // E4XPrototype.children(x) = x.children = [].
    // All filter functions on [] return [].
  }

}
