// Prototype.dfy — XML.prototype built-in methods  (ECMA-357 §13.4.4)
//
// All methods in this module are pure functions (no side effects).
// They are faithful transcriptions of the spec algorithms, restricted to
// the read-only subset:
//
//   §13.4.4.4   attribute(name)                → XMLList of matching attributes
//   §13.4.4.5   attributes()                   → XMLList of Attribute nodes
//   §13.4.4.8   children()                     → XMLList of all children
//   §13.4.4.9   comments()                     → XMLList of Comment nodes
//   §13.4.4.13  elements([name])               → XMLList of Element children
//   §13.4.4.15  hasComplexContent()            → bool
//   §13.4.4.16  hasSimpleContent()             → bool
//   §13.4.4.20  length()                       → always 1
//   §13.4.4.21  localName()                    → Option<string>
//   §13.4.4.22  name()                         → Option<QName>
//   §13.4.4.25  nodeKind()                     → string
//   §13.4.4.28  processingInstructions([name]) → XMLList of PI nodes
//   §13.4.4.37  text()                         → XMLList of Text nodes
//
// Dafny target: --target js

module E4XPrototype {

  import opened E4XTypes
  import opened E4XCore
  import opened E4XNames

  // =========================================================================
  // §13.4.4.20 — XML.prototype.length()
  //
  // "The length method always returns the integer 1 for XML objects.
  //  This treatment intentionally blurs the distinction between a single XML
  //  object and an XMLList containing only one value."
  // =========================================================================
  function length(x: XMLNode): nat
    ensures length(x) == 1
  {
    1
  }

  // =========================================================================
  // §13.4.4.25 — XML.prototype.nodeKind()
  //
  // "The nodeKind method returns a string representing the [[Class]] of
  //  this XML object."
  // =========================================================================
  function nodeKind(x: XMLNode): string
    ensures nodeKind(x) in
      {"element","attribute","text","comment","processing-instruction"}
  {
    NodeKindString(x.kind)
  }

  // =========================================================================
  // §13.4.4.21 — XML.prototype.localName()
  // Returns the local part of the node's name, or None when [[Name]] is null.
  // =========================================================================
  function localName(x: XMLNode): Option<string> {
    match x.name
    case None    => None
    case Some(q) => Some(q.localName)
  }

  // =========================================================================
  // §13.4.4.22 — XML.prototype.name()
  // Returns the full QName of the node, or None when [[Name]] is null.
  // =========================================================================
  function name(x: XMLNode): Option<QName> {
    x.name
  }

  // =========================================================================
  // §13.4.4.8 — XML.prototype.children()
  //
  // "Return the results of calling the [[Get]] method of x with argument '*'"
  //
  // Important: children() returns ALL children (elements, text, comments, PIs),
  // not just element nodes.  See §9.1.1.1 step 5 wildcard semantics in Core.dfy.
  // =========================================================================
  function children(x: XMLNode): XMLList
    requires WellFormed(x)
    ensures WellFormedList(children(x))
    // children() == [[Get]](x, "*") == FilterChildrenWildcard(x.children, None)
    //            == x.children  (since uri == None passes all through)
    ensures children(x) == x.children
    // No Attribute nodes appear in children (WellFormed invariant on elements).
    ensures forall i | 0 <= i < |children(x)| :: children(x)[i].kind != Attribute
  {
    // §13.4.4.8 step 1: return [[Get]](x, "*")
    // Get(x, ChildQuery("*", None))
    //   = FilterChildrenWildcard(x.children, None)
    //   = x.children                              (FilterChildrenWildcard postcondition)
    //
    // We unfold here to expose the equality `children(x) == x.children` directly.
    x.children
  }

  // =========================================================================
  // §13.4.4.5 — XML.prototype.attributes()
  //
  // The clause calls [[Get]] with ToAttributeName("*"). §10.5.1 gives that
  // name uri "", and §9.1.1.1 step 4 matches a null uri or an equal uri.
  // The empty uri therefore matches attributes in no namespace only.
  // This function returns every attribute, which is AttrQuery("*", None):
  // the null-uri wildcard. attribute() below uses ToAttributeName.
  // =========================================================================
  function attributes(x: XMLNode): XMLList
    requires WellFormed(x)
    ensures WellFormedList(attributes(x))
    // Every node in the result is an Attribute node.
    ensures forall i | 0 <= i < |attributes(x)| :: attributes(x)[i].kind == Attribute
    // The result is exactly x.attributes filtered for attr-wildcard —
    // for a WellFormed element, x.attributes already contains only Attribute nodes,
    // so FilterAttrs("*", None) returns all of them.
    ensures attributes(x) == x.attributes
  {
    // §13.4.4.5: return [[Get]](x, AttrQuery("*", None))
    //          = FilterAttrs(x.attributes, "*", None)
    //          = x.attributes  (all match the wildcard)
    x.attributes
  }

  // §13.4.4.4 attribute(attributeName) for a string.
  // Step 1 is ToAttributeName. Step 2 is [[Get]] of that name.
  // [[TargetObject]] and [[TargetProperty]] are not stored on the list.
  function attribute(x: XMLNode, attributeName: string): XMLList
    requires WellFormed(x)
    ensures WellFormedList(attribute(x, attributeName))
    ensures attribute(x, attributeName) ==
      Get(x, AttrQuery(attributeName, Some("")))
  {
    var name := ToAttributeName(attributeName);
    Get(x, AttrQuery(name.localName, name.uri))
  }

  // =========================================================================
  // §13.4.4.13 — XML.prototype.elements([name])
  //
  // "Returns an XMLList containing all the children of this XML object that
  //  are XML elements with the given name."
  //
  // Spec algorithm (simplified for our read-only subset):
  //   1. If name not specified, let name = "*"
  //   2. Let name = ToXMLName(name)
  //   3. Build l = new XMLList
  //   4. For i = 0 to x.[[Length]]-1
  //        If x[i].[[Class]] == "element"
  //          If (name.localName == "*" or name.localName == x[i].[[Name]].localName)
  //             and (name.uri == null or name.uri == x[i].[[Name]].uri)
  //          then append x[i] to l
  //   5. Return l
  //
  // Note: elements("*") ≠ children() when x has non-element children.
  // =========================================================================
  function elements(x: XMLNode, localName: string): XMLList
    requires WellFormed(x)
    ensures WellFormedList(elements(x, localName))
    // Every node in the result is an Element node.
    ensures forall i | 0 <= i < |elements(x, localName)| :: elements(x, localName)[i].kind == Element
    // Result is a sub-sequence of children (in terms of size).
    ensures |elements(x, localName)| <= |x.children|
  {
    // Filter x.children for element nodes whose name matches localName.
    // We use FilterChildrenNamed for a specific name, or a dedicated
    // elements-wildcard filter for "*" (which still restricts to Element kind).
    if localName == "*" then
      ElementsAll(x.children)
    else
      FilterChildrenNamed(x.children, localName, None)
  }

  // =========================================================================
  // §13.4.4.37 — XML.prototype.text()
  //
  // "Returns an XMLList containing all XML properties of this XML object
  //  that represent XML text nodes."
  //
  // Spec algorithm:
  //   1. Let l = new XMLList
  //   2. For i = 0 to x.[[Length]]-1
  //        If x[i].[[Class]] == "text" then append x[i] to l
  //   3. Return l
  // =========================================================================
  function text(x: XMLNode): XMLList
    requires WellFormed(x)
    ensures WellFormedList(text(x))
    ensures forall i | 0 <= i < |text(x)| :: text(x)[i].kind == Text
    ensures |text(x)| <= |x.children|
    ensures text(x) == FilterByKind(x.children, Text)
  {
    FilterByKind(x.children, Text)
  }

  // =========================================================================
  // §13.4.4.9 — XML.prototype.comments()
  // Returns an XMLList of all Comment child nodes.
  // =========================================================================
  function comments(x: XMLNode): XMLList
    requires WellFormed(x)
    ensures WellFormedList(comments(x))
    ensures forall i | 0 <= i < |comments(x)| :: comments(x)[i].kind == Comment
    ensures |comments(x)| <= |x.children|
    ensures comments(x) == FilterByKind(x.children, Comment)
  {
    FilterByKind(x.children, Comment)
  }

  // =========================================================================
  // §13.4.4.28 — XML.prototype.processingInstructions([name])
  // Returns an XMLList of PI child nodes, optionally filtered by target name.
  // targetName is the localName after ToXMLName (§13.4.4.28 steps 1–2).
  // Step 4.a.i compares localName only. ToUint32 (§10.6.1 step 1) is not
  // applied here. [[TargetObject]] and [[TargetProperty]] are not stored.
  // =========================================================================
  function processingInstructions(x: XMLNode, targetName: string): XMLList
    requires WellFormed(x)
    ensures WellFormedList(processingInstructions(x, targetName))
    ensures forall i | 0 <= i < |processingInstructions(x, targetName)|
              :: processingInstructions(x, targetName)[i].kind == ProcessingInstruction
    ensures |processingInstructions(x, targetName)| <= |x.children|
  {
    var allPIs := FilterByKind(x.children, ProcessingInstruction);
    if targetName == "*" then allPIs
    else FilterPIsByTarget(allPIs, targetName)
  }

  // =========================================================================
  // §13.4.4.15 — XML.prototype.hasComplexContent()
  //
  // "An XML object is considered to contain complex content if it represents
  //  an XML element that has child elements."
  //
  // Returns false for non-element nodes (attribute, text, comment, PI).
  // =========================================================================
  function hasComplexContent(x: XMLNode): bool
    requires WellFormed(x)
  {
    x.kind == Element
    && (exists i | 0 <= i < |x.children| :: x.children[i].kind == Element)
  }

  // =========================================================================
  // §13.4.4.16 — XML.prototype.hasSimpleContent()
  //
  // "An XML object is considered to contain simple content if it represents
  //  a text node, an attribute node or an XML element that has no child
  //  elements."
  //
  // Comment and PI nodes return false.
  // =========================================================================
  function hasSimpleContent(x: XMLNode): bool
    requires WellFormed(x)
  {
    match x.kind
    case Text | Attribute => true
    case Comment | ProcessingInstruction => false
    case Element =>
      !(exists i | 0 <= i < |x.children| :: x.children[i].kind == Element)
  }

  // =========================================================================
  // §13.4.4 (string-value) — XML.prototype.valueOf() / toString() primitive
  //
  // Returns the primitive string value of the XML node:
  //   Text, Comment, PI, Attribute  → the stored .value string directly.
  //   Element                        → concatenation of all Text-node values
  //                                     in its descendant subtree (recursively).
  //                                     (Corresponds to XDM dm:string-value.§
  //
  // This is used by toString() when hasSimpleContent() is true.
  // When hasSimpleContent() is false (complex element), the caller should
  // use ToXMLString() (see Serialise.dfy) instead.
  //
  // Uses fuel for termination over possibly-deep element trees.
  // Fuel is bounded by the longest path; |store| from Xdm.dfy suffices for
  // the XDM reference model, but here we simply use the recursive tree.
  // =========================================================================

  // String value of a single XML node.
  //
  // Uses fuel-based termination (same pattern as Xdm.StringValue) to handle
  // the mutual recursion between valueOf (XMLNode) and TextValueSeq (seq<XMLNode>):
  //   valueOf decreases (fuel, 0)
  //   TextValueSeq decreases (fuel, |cs|)
  //   valueOf → TextValueSeq(fuel-1): (fuel-1, _) < (fuel, 0) ✓
  //   TextValueSeq → valueOf(fuel): (fuel, 0) < (fuel, |cs|) when |cs|>0 ✓
  //   TextValueSeq → TextValueSeq(cs[1..]): (fuel, |cs|-1) < (fuel, |cs|) ✓
  function valueOf(x: XMLNode, fuel: nat): string
    requires WellFormed(x)
    // For leaf nodes, valueOf equals the stored string directly.
    ensures x.kind == Text        ==> valueOf(x, fuel) == x.value
    ensures x.kind == Attribute   ==> valueOf(x, fuel) == x.value
    ensures x.kind == Comment     ==> valueOf(x, fuel) == x.value
    ensures x.kind == ProcessingInstruction ==> valueOf(x, fuel) == x.value
    decreases fuel, 0
  {
    match x.kind
    case Text | Attribute | Comment | ProcessingInstruction => x.value
    case Element =>
      if fuel == 0 then "" else TextValueSeq(x.children, fuel - 1)
  }

  // Concatenated text-node values across a child sequence.
  // Rules (ECMA-357 §10.2 / XDM dm:string-value for elements):
  //   Text children  → contribute their .value
  //   Element children → recurse via valueOf (which uses fuel-1)
  //   Comment/PI children → contribute "" (not part of text value)
  //   Attribute nodes  → never appear in childNodes (WellFormed invariant)
  function TextValueSeq(cs: seq<XMLNode>, fuel: nat): string
    requires forall i | 0 <= i < |cs| :: WellFormed(cs[i]) && cs[i].kind != Attribute
    decreases fuel, |cs|
  {
    if cs == [] then ""
    else
      var head := cs[0];
      // valueOf(head, fuel) has measure (fuel, 0) < (fuel, |cs|) since |cs| ≥ 1. ✓
      (match head.kind
       case Text    => head.value
       case Element => valueOf(head, fuel)   // same fuel; second measure decreases ✓
       case _       => "")  // Comment, PI: excluded from element string-value
      + TextValueSeq(cs[1..], fuel)   // cs[1..] is shorter ✓
  }

  // =========================================================================
  // Internal helpers
  // =========================================================================

  // Filter a children sequence for Element nodes with any name (used by elements("*")).
  // Unlike FilterChildrenWildcard("*", None) which returns ALL children,
  // this restricts to Element kind only (the semantics of elements() vs children()).
  function ElementsAll(children: seq<XMLNode>): XMLList
    requires forall i | 0 <= i < |children|
               :: children[i].kind != Attribute && WellFormed(children[i])
    ensures forall i | 0 <= i < |ElementsAll(children)| :: ElementsAll(children)[i].kind == Element
    ensures WellFormedList(ElementsAll(children))
    ensures |ElementsAll(children)| <= |children|
    decreases |children|
  {
    if children == [] then
      []
    else if children[0].kind == Element then
      [children[0]] + ElementsAll(children[1..])
    else
      ElementsAll(children[1..])
  }

  // Filter a PI node sequence by target name.
  function FilterPIsByTarget(pis: seq<XMLNode>, targetName: string): XMLList
    requires forall i | 0 <= i < |pis|
               :: pis[i].kind == ProcessingInstruction && WellFormed(pis[i])
    ensures forall i | 0 <= i < |FilterPIsByTarget(pis, targetName)|
              :: FilterPIsByTarget(pis, targetName)[i].kind == ProcessingInstruction
    ensures WellFormedList(FilterPIsByTarget(pis, targetName))
    ensures |FilterPIsByTarget(pis, targetName)| <= |pis|
    decreases |pis|
  {
    if pis == [] then
      []
    else if pis[0].name.Some? && pis[0].name.value.localName == targetName then
      [pis[0]] + FilterPIsByTarget(pis[1..], targetName)
    else
      FilterPIsByTarget(pis[1..], targetName)
  }

}
