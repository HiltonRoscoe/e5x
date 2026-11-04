// Core.dfy — Internal XML operations  (ECMA-357 §9.1.1)
//
// Implements:
//   §9.1.1.1  [[Get]](P)         — read a property of an XML node
//   §9.1.1.6  [[HasProperty]](P) — test whether a property exists
//
// Key design decision on [[Get]] wildcard behaviour (§9.1.1.1 step 5):
//
//   The spec says, for a child node x[k]:
//     include iff
//       (n.localName == "*" OR (x[k].class=="element" AND x[k].name.localName==n.localName))
//       AND
//       (n.uri == null  OR (x[k].class=="element" AND n.uri == x[k].name.uri))
//
//   Consequence:
//     ChildQuery("*", None)  → ALL children (any kind: element, text, comment, PI)
//     ChildQuery("*", uri)   → only ELEMENT children in namespace `uri`
//     ChildQuery("foo", _)   → only ELEMENT children with localName "foo"
//
//   This is why `children()` (= Get("*")) ≠ `elements("*")` in general.
//
// Dafny target: --target js

module E4XCore {

  import opened E4XTypes

  // =========================================================================
  // Matching helpers
  // =========================================================================

  // Does element child c match the given (localName, uri) element query?
  //   localName == "*" → match any localName
  //   uri == None      → match any namespace (spec: uri == null)
  predicate ElemNameMatches(c: XMLNode, localName: string, uri: Option<string>)
    requires c.kind == Element && c.name.Some?
  {
    (localName == "*" || localName == c.name.value.localName)
    && (uri.None? || uri == c.name.value.uri)
  }

  // Does attribute node a match the given (localName, uri) attribute query?
  // Note: name.Some? is checked inside the predicate (WellFormed Attribute nodes
  // always have a name, but we avoid the precondition here so that callers
  // don't need to establish it separately).
  predicate AttrNameMatches(a: XMLNode, localName: string, uri: Option<string>)
    requires a.kind == Attribute
  {
    a.name.Some?
    && (localName == "*" || localName == a.name.value.localName)
    && (uri.None? || uri == a.name.value.uri)
  }

  // =========================================================================
  // §9.1.1.1 — [[Get]](P)  (read-only path; [[Put]] / [[Delete]] out of scope)
  //
  // We accept a pre-parsed XMLPropertyKey rather than a raw string, so Dafny
  // can reason about the structure of the query without string parsing.
  //
  // Postconditions:
  //   • Result is always a well-formed XMLList.
  //   • Numeric key ≠ 0 always returns [].
  //   • Numeric key 0 returns [x] (the XML object treated as a length-1 list).
  //   • AttrQuery always returns a list of Attribute nodes.
  //   • ChildQuery("foo",_) always returns a list of Element nodes.
  //   • ChildQuery("*", None) returns all children (any kind).
  // =========================================================================
  function Get(x: XMLNode, key: XMLPropertyKey): XMLList
    requires WellFormed(x)
    ensures WellFormedList(Get(x, key))
    // Attribute queries return only attribute nodes:
    ensures key.AttrQuery? ==>
              forall i | 0 <= i < |Get(x, key)| :: Get(x, key)[i].kind == Attribute
    // Named child queries return only element nodes:
    ensures (key.ChildQuery? && key.localName != "*") ==>
              forall i | 0 <= i < |Get(x, key)| :: Get(x, key)[i].kind == Element
    // Numeric key ≠ 0 gives empty list (single-XML blur, §9.1.1.1 step 1):
    ensures (key.NumericKey? && key.index != 0) ==> Get(x, key) == []
    // Numeric key 0 gives singleton [x]:
    ensures (key.NumericKey? && key.index == 0) ==> Get(x, key) == [x]
  {
    match key

    // -----------------------------------------------------------------------
    // Step 1  (§9.1.1.1):  numeric property → treat x as a length-1 XMLList
    // -----------------------------------------------------------------------
    case NumericKey(i) =>
      // ToXMLList(x) has length 1; [[Get]] of a length-1 list at index 0 is x.
      if i == 0 then [x] else []

    // -----------------------------------------------------------------------
    // Step 4  (§9.1.1.1):  attribute query  ("@foo", "@*")
    // Filter x.[[Attributes]] by name match.
    // -----------------------------------------------------------------------
    case AttrQuery(localName, uri) =>
      FilterAttrs(x.attributes, localName, uri)

    // -----------------------------------------------------------------------
    // Step 5  (§9.1.1.1):  child query  ("foo", "*")
    // Wildcard ("*") traverses ALL children of any kind;
    // named query ("foo") accepts only element children with that name.
    // -----------------------------------------------------------------------
    case ChildQuery(localName, uri) =>
      if localName == "*" then
        FilterChildrenWildcard(x.children, uri)
      else
        FilterChildrenNamed(x.children, localName, uri)
  }

  // =========================================================================
  // §9.1.1.6 — [[HasProperty]](P)
  //
  // Returns true iff the XML object has at least one property matching key.
  //
  // Postcondition (proved in Lemmas.dfy):
  //   HasProperty(x, key) <==> |Get(x, key)| > 0
  // =========================================================================
  function HasProperty(x: XMLNode, key: XMLPropertyKey): bool
    requires WellFormed(x)
  {
    match key
    // Step 1: numeric — "0" always exists, other indices don't (length-1 blur).
    case NumericKey(i) => i == 0
    // Step 3: attribute query — true iff at least one attribute matches.
    case AttrQuery(localName, uri) =>
      AttrExists(x.attributes, localName, uri)
    // Step 4: child query — true iff at least one child matches.
    case ChildQuery(localName, uri) =>
      if localName == "*" then
        // Wildcard: x has at least one child of any kind (when uri is None)
        // or at least one element child matching uri.
        ChildExistsWildcard(x.children, uri)
      else
        ChildExistsNamed(x.children, localName, uri)
  }

  // =========================================================================
  // Internal filter helpers
  // =========================================================================

  // Filter attributes by (localName, uri).
  // Requires: every element of attrs is a well-formed Attribute node.
  // (name.Some? is checked inside AttrNameMatches, so no extra precondition needed.)
  function FilterAttrs(
    attrs: seq<XMLNode>, localName: string, uri: Option<string>
  ): XMLList
    requires forall i | 0 <= i < |attrs|
               :: attrs[i].kind == Attribute && WellFormed(attrs[i])
    ensures forall i | 0 <= i < |FilterAttrs(attrs, localName, uri)|
              :: FilterAttrs(attrs, localName, uri)[i].kind == Attribute
    ensures WellFormedList(FilterAttrs(attrs, localName, uri))
    ensures |FilterAttrs(attrs, localName, uri)| <= |attrs|
    decreases |attrs|
  {
    if attrs == [] then
      []
    else if AttrNameMatches(attrs[0], localName, uri) then
      [attrs[0]] + FilterAttrs(attrs[1..], localName, uri)
    else
      FilterAttrs(attrs[1..], localName, uri)
  }

  // Filter children for the wildcard ("*") query.
  //   uri == None  → return ALL children (any kind)
  //   uri == Some  → return only ELEMENT children matching that URI
  // Requires: no child is an Attribute node (enforced by WellFormed on parent).
  function FilterChildrenWildcard(
    children: seq<XMLNode>, uri: Option<string>
  ): XMLList
    requires forall i | 0 <= i < |children|
               :: children[i].kind != Attribute && WellFormed(children[i])
    ensures WellFormedList(FilterChildrenWildcard(children, uri))
    ensures |FilterChildrenWildcard(children, uri)| <= |children|
    // When uri is None, the result is exactly the children sequence (§9.1.1.1 step 5).
    ensures uri.None? ==> FilterChildrenWildcard(children, uri) == children
    // When uri is specified, only element nodes appear in the result.
    ensures uri.Some? ==>
              forall i | 0 <= i < |FilterChildrenWildcard(children, uri)|
                :: FilterChildrenWildcard(children, uri)[i].kind == Element
    decreases |children|
  {
    if uri.None? then
      // §9.1.1.1 step 5: (n.localName == "*") AND (n.uri == null) → include all children.
      children
    else
      // uri is specified: only element children in that namespace match.
      FilterChildrenByUri(children, uri.value)
  }

  // Filter children for a named ("foo") element query.
  // Only Element children whose name matches (localName, uri) are included.
  function FilterChildrenNamed(
    children: seq<XMLNode>, localName: string, uri: Option<string>
  ): XMLList
    requires localName != "*"
    requires forall i | 0 <= i < |children|
               :: children[i].kind != Attribute && WellFormed(children[i])
    ensures forall i | 0 <= i < |FilterChildrenNamed(children, localName, uri)|
              :: FilterChildrenNamed(children, localName, uri)[i].kind == Element
    ensures WellFormedList(FilterChildrenNamed(children, localName, uri))
    ensures |FilterChildrenNamed(children, localName, uri)| <= |children|
    decreases |children|
  {
    if children == [] then
      []
    else if children[0].kind == Element
         && children[0].name.Some?
         && ElemNameMatches(children[0], localName, uri) then
      [children[0]] + FilterChildrenNamed(children[1..], localName, uri)
    else
      FilterChildrenNamed(children[1..], localName, uri)
  }

  // Filter element children by URI alone (for ChildQuery("*", Some(u))).
  function FilterChildrenByUri(
    children: seq<XMLNode>, uri: string
  ): XMLList
    requires forall i | 0 <= i < |children|
               :: children[i].kind != Attribute && WellFormed(children[i])
    ensures forall i | 0 <= i < |FilterChildrenByUri(children, uri)|
              :: FilterChildrenByUri(children, uri)[i].kind == Element
    ensures WellFormedList(FilterChildrenByUri(children, uri))
    ensures |FilterChildrenByUri(children, uri)| <= |children|
    decreases |children|
  {
    if children == [] then
      []
    else if children[0].kind == Element
         && children[0].name.Some?
         && children[0].name.value.uri == Some(uri) then
      [children[0]] + FilterChildrenByUri(children[1..], uri)
    else
      FilterChildrenByUri(children[1..], uri)
  }

  // =========================================================================
  // Existence helpers (used by HasProperty)
  // =========================================================================

  // Does any attribute in attrs match (localName, uri)?
  // AttrNameMatches now includes the name.Some? check internally.
  predicate AttrExists(
    attrs: seq<XMLNode>, localName: string, uri: Option<string>
  )
  {
    exists i | 0 <= i < |attrs|
      :: (attrs[i].kind == Attribute
         && AttrNameMatches(attrs[i], localName, uri))
  }

  // Does any child in children satisfy the wildcard child query with the given uri?
  predicate ChildExistsWildcard(children: seq<XMLNode>, uri: Option<string>) {
    if uri.None? then
      // Any child counts.
      |children| > 0
    else
      // Only element children in the given namespace count.
      exists i | 0 <= i < |children|
        :: (children[i].kind == Element
           && children[i].name.Some?
           && children[i].name.value.uri == uri)
  }

  // Does any child in children satisfy the named element query?
  predicate ChildExistsNamed(
    children: seq<XMLNode>, localName: string, uri: Option<string>
  )
    requires localName != "*"
  {
    exists i | 0 <= i < |children|
      :: (children[i].kind == Element
         && children[i].name.Some?
         && ElemNameMatches(children[i], localName, uri))
  }

  // =========================================================================
  // Auxiliary filter by NodeKind (shared with Prototype.dfy)
  // =========================================================================

  // Return the subsequence of nodes with the given kind.
  // Used by text(), comments(), processingInstructions().
  function FilterByKind(nodes: seq<XMLNode>, kind: NodeKind): XMLList
    requires forall i | 0 <= i < |nodes| :: WellFormed(nodes[i])
    ensures forall i | 0 <= i < |FilterByKind(nodes, kind)|
              :: FilterByKind(nodes, kind)[i].kind == kind
    ensures WellFormedList(FilterByKind(nodes, kind))
    ensures |FilterByKind(nodes, kind)| <= |nodes|
    decreases |nodes|
  {
    if nodes == [] then
      []
    else if nodes[0].kind == kind then
      [nodes[0]] + FilterByKind(nodes[1..], kind)
    else
      FilterByKind(nodes[1..], kind)
  }

}
