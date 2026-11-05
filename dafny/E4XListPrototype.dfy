// E4XListPrototype.dfy — XMLList.prototype built-in methods  (ECMA-357 §13.5.4)
//
// XMLList (type XMLList = seq<XMLNode>) methods differ from XML.prototype
// in one key way: list methods AGGREGATE across all items via flatMap.
//
// Methods covered:
//   §13.5.4.14  length()                       → |list|
//   §13.5.4.4   children()                     → flatMap children
//   §13.5.4.1   attributes()                   → flatMap attributes
//   §13.5.4.6   elements([name])               → flatMap elements
//   §13.5.4.19  text()                         → flatMap text
//   §13.5.4.5   comments()                     → flatMap comments
//   §13.5.4.17  processingInstructions([name]) → flatMap processingInstructions
//   §13.5.4.9   hasComplexContent()            → bool
//   §13.5.4.10  hasSimpleContent()             → bool
//   §9.2.1.1    [[Get]](P)                     → aggregate XMLList
//   §9.2.1.6    [[HasProperty]](P)             → bool
//
// Dafny target: --target js

module E4XListPrototype {

  import opened E4XTypes
  import opened E4XCore
  import opened E4XPrototype

  // =========================================================================
  // Helpers for concatenated WellFormedList postconditions
  // =========================================================================

  // WellFormedList is preserved under sequence concatenation.
  // This is not automatic from the predicate definition, so we state it once.
  lemma WellFormedListConcat(a: XMLList, b: XMLList)
    requires WellFormedList(a) && WellFormedList(b)
    ensures  WellFormedList(a + b)
  {
    forall i | 0 <= i < |a + b| ensures WellFormed((a + b)[i]) {
      if i < |a| { assert (a + b)[i] == a[i]; }
      else        { assert (a + b)[i] == b[i - |a|]; }
    }
  }

  // If every element in a satisfies P(·.kind) and every element in b satisfies
  // P(·.kind), then every element in a + b satisfies P(·.kind).
  lemma KindConcatPreserved(a: XMLList, b: XMLList, k: NodeKind)
    requires forall i | 0 <= i < |a| :: a[i].kind == k
    requires forall i | 0 <= i < |b| :: b[i].kind == k
    ensures  forall i | 0 <= i < |a + b| :: (a + b)[i].kind == k
  {
    forall i | 0 <= i < |a + b| ensures (a + b)[i].kind == k {
      if i < |a| { assert (a + b)[i] == a[i]; }
      else        { assert (a + b)[i] == b[i - |a|]; }
    }
  }

  lemma KindConcatNotPreserved(a: XMLList, b: XMLList, k: NodeKind)
    requires forall i | 0 <= i < |a| :: a[i].kind != k
    requires forall i | 0 <= i < |b| :: b[i].kind != k
    ensures  forall i | 0 <= i < |a + b| :: (a + b)[i].kind != k
  {
    forall i | 0 <= i < |a + b| ensures (a + b)[i].kind != k {
      if i < |a| { assert (a + b)[i] == a[i]; }
      else        { assert (a + b)[i] == b[i - |a|]; }
    }
  }

  // =========================================================================
  // §13.5.4.14 — XMLList.prototype.length()
  //
  // "Return the value of the [[Length]] property of the XMLList."
  // The [[Length]] property is exactly the number of items in the list.
  // =========================================================================
  function length(list: XMLList): nat
    ensures length(list) == |list|
  {
    |list|
  }

  // =========================================================================
  // §13.5.4.4 — XMLList.prototype.children()
  //
  // "Return the result of calling the [[Get]] method of list with argument '*'."
  // Equivalent to flatMap children() across all items.
  // =========================================================================
  function children(list: XMLList): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(children(list))
    ensures forall i | 0 <= i < |children(list)| :: children(list)[i].kind != Attribute
    decreases |list|
  {
    if list == [] then []
    else
      var hd := E4XPrototype.children(list[0]);
      var tl := children(list[1..]);
      WellFormedListConcat(hd, tl);
      KindConcatNotPreserved(hd, tl, Attribute);
      hd + tl
  }

  // =========================================================================
  // §13.5.4.1 — XMLList.prototype.attributes()
  //
  // "Return the result of calling the [[Get]] method of list with argument
  //  ToAttributeName('*')."
  // Equivalent to flatMap attributes() across all items.
  // =========================================================================
  function attributes(list: XMLList): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(attributes(list))
    ensures forall i | 0 <= i < |attributes(list)| :: attributes(list)[i].kind == Attribute
    decreases |list|
  {
    if list == [] then []
    else
      var hd := E4XPrototype.attributes(list[0]);
      var tl := attributes(list[1..]);
      WellFormedListConcat(hd, tl);
      KindConcatPreserved(hd, tl, Attribute);
      hd + tl
  }

  // =========================================================================
  // §13.5.4.6 — XMLList.prototype.elements([name])
  //
  // "Returns an XMLList containing all the children of the XML objects in this
  //  XMLList that are XML elements with the given name."
  // =========================================================================
  function elements(list: XMLList, localName: string): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(elements(list, localName))
    ensures forall i | 0 <= i < |elements(list, localName)| ::
              elements(list, localName)[i].kind == Element
    ensures |elements(list, localName)| <= |children(list)|
    decreases |list|
  {
    if list == [] then []
    else
      var hd := E4XPrototype.elements(list[0], localName);
      var tl := elements(list[1..], localName);
      WellFormedListConcat(hd, tl);
      KindConcatPreserved(hd, tl, Element);
      hd + tl
  }

  // =========================================================================
  // §13.5.4.19 — XMLList.prototype.text()
  // =========================================================================
  function text(list: XMLList): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(text(list))
    ensures forall i | 0 <= i < |text(list)| :: text(list)[i].kind == Text
    ensures |text(list)| <= |children(list)|
    decreases |list|
  {
    if list == [] then []
    else
      var hd := E4XPrototype.text(list[0]);
      var tl := text(list[1..]);
      WellFormedListConcat(hd, tl);
      KindConcatPreserved(hd, tl, Text);
      hd + tl
  }

  // =========================================================================
  // §13.5.4.5 — XMLList.prototype.comments()
  // =========================================================================
  function comments(list: XMLList): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(comments(list))
    ensures forall i | 0 <= i < |comments(list)| :: comments(list)[i].kind == Comment
    ensures |comments(list)| <= |children(list)|
    decreases |list|
  {
    if list == [] then []
    else
      var hd := E4XPrototype.comments(list[0]);
      var tl := comments(list[1..]);
      WellFormedListConcat(hd, tl);
      KindConcatPreserved(hd, tl, Comment);
      hd + tl
  }

  // =========================================================================
  // §13.5.4.17 — XMLList.prototype.processingInstructions([name])
  // =========================================================================
  function processingInstructions(list: XMLList, targetName: string): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(processingInstructions(list, targetName))
    ensures forall i | 0 <= i < |processingInstructions(list, targetName)| ::
              processingInstructions(list, targetName)[i].kind == ProcessingInstruction
    ensures |processingInstructions(list, targetName)| <= |children(list)|
    decreases |list|
  {
    if list == [] then []
    else
      var hd := E4XPrototype.processingInstructions(list[0], targetName);
      var tl := processingInstructions(list[1..], targetName);
      WellFormedListConcat(hd, tl);
      KindConcatPreserved(hd, tl, ProcessingInstruction);
      hd + tl
  }

  // =========================================================================
  // §13.5.4.9 — XMLList.prototype.hasComplexContent()
  //
  // Spec algorithm (§13.5.4.9):
  //   1. If x.[[Length]] == 0, return false.
  //   2. If x.[[Length]] == 1, return x[0].hasComplexContent().
  //   3. Else (multiple items) return true.
  //
  // Note: a list of multiple XML objects is considered complex content.
  // =========================================================================
  function hasComplexContent(list: XMLList): bool
    requires WellFormedList(list)
  {
    if |list| == 0 then false
    else if |list| == 1 then E4XPrototype.hasComplexContent(list[0])
    else true  // |list| > 1 → complex
  }

  // =========================================================================
  // §13.5.4.10 — XMLList.prototype.hasSimpleContent()
  //
  // Spec algorithm (§13.5.4.10):
  //   1. If x.[[Length]] == 0, return true.
  //   2. If x.[[Length]] == 1, return x[0].hasSimpleContent().
  //   3. Else return false.
  // =========================================================================
  function hasSimpleContent(list: XMLList): bool
    requires WellFormedList(list)
  {
    if |list| == 0 then true  // empty → vacuously simple
    else if |list| == 1 then E4XPrototype.hasSimpleContent(list[0])
    else false  // |list| > 1 → not simple
  }

  // =========================================================================
  // §9.2.1.1 — XMLList.[[Get]](P)
  //
  // Key distinction from XML.[[Get]]:
  //   NumericKey(i)       → return item i (or [] if out of bounds)
  //   AttrQuery / ChildQuery → aggregate Get across all items
  //
  // This is what makes `xmlList.foo` return the concatenation of all `item.foo`
  // results, while `xmlList[0]` returns just the first item.
  // =========================================================================
  function Get(list: XMLList, key: XMLPropertyKey): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(Get(list, key))
    ensures key.AttrQuery? ==>
              forall i | 0 <= i < |Get(list, key)| :: Get(list, key)[i].kind == Attribute
    ensures (key.ChildQuery? && key.localName != "*") ==>
              forall i | 0 <= i < |Get(list, key)| :: Get(list, key)[i].kind == Element
    ensures key.NumericKey? ==> |Get(list, key)| <= 1
  {
    match key
    // -----------------------------------------------------------------------
    // Numeric key: return the item at that index (§9.2.1.1 step 1)
    // -----------------------------------------------------------------------
    case NumericKey(i) =>
      if i < |list| then [list[i]] else []

    // -----------------------------------------------------------------------
    // Attribute query: aggregate across all items (§9.2.1.1 step 3)
    // -----------------------------------------------------------------------
    case AttrQuery(localName, uri) =>
      GetAttrAgg(list, localName, uri)

    // -----------------------------------------------------------------------
    // Child query: aggregate across all items (§9.2.1.1 step 4)
    // -----------------------------------------------------------------------
    case ChildQuery(localName, uri) =>
      GetChildAgg(list, localName, uri)
  }

  // =========================================================================
  // §9.2.1.6 — XMLList.[[HasProperty]](P)
  //
  // Returns true iff [[Get]](P) is non-empty.
  // This is the XMLList analogue of Lemma L5 (HasPropertyIffGetNonEmpty).
  // =========================================================================
  function HasProperty(list: XMLList, key: XMLPropertyKey): bool
    requires WellFormedList(list)
  {
    // By definition: HasProperty iff at least one item in the aggregated result.
    |Get(list, key)| > 0
  }

  // =========================================================================
  // Internal aggregation helpers
  // =========================================================================

  // Aggregate attribute queries across all list items.
  function GetAttrAgg(list: XMLList, localName: string, uri: Option<string>): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(GetAttrAgg(list, localName, uri))
    ensures forall i | 0 <= i < |GetAttrAgg(list, localName, uri)| ::
              GetAttrAgg(list, localName, uri)[i].kind == Attribute
    decreases |list|
  {
    if list == [] then []
    else
      var hd := E4XCore.Get(list[0], AttrQuery(localName, uri));
      var tl := GetAttrAgg(list[1..], localName, uri);
      WellFormedListConcat(hd, tl);
      KindConcatPreserved(hd, tl, Attribute);
      hd + tl
  }

  // Aggregate child queries across all list items.
  function GetChildAgg(list: XMLList, localName: string, uri: Option<string>): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(GetChildAgg(list, localName, uri))
    ensures (localName != "*") ==>
              forall i | 0 <= i < |GetChildAgg(list, localName, uri)| ::
                GetChildAgg(list, localName, uri)[i].kind == Element
    decreases |list|
  {
    if list == [] then []
    else if localName == "*" then
      // Wildcard: all child kinds are permitted; just concatenate results.
      var hd := E4XCore.Get(list[0], ChildQuery(localName, uri));
      var tl := GetChildAgg(list[1..], localName, uri);
      WellFormedListConcat(hd, tl);
      hd + tl
    else
      // Named query: all results are Element nodes (from E4XCore.Get ensures).
      var hd := E4XCore.Get(list[0], ChildQuery(localName, uri));
      var tl := GetChildAgg(list[1..], localName, uri);
      WellFormedListConcat(hd, tl);
      KindConcatPreserved(hd, tl, Element);
      hd + tl
  }

}
