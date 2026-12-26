// Types.dfy — Core E4X type definitions (ECMA-357, 1st Ed. June 2004)
//
// Spec sections implemented:
//   §9.1  The XML Type
//   §9.2  The XMLList Type
//   §13.2 Namespace Objects
//   §13.3 QName Objects
//
// Design note: XMLNode is an immutable, functional (value-type) tree.
// [[Parent]] is omitted — it is only needed for [[Put]] and serialisation,
// which are outside the read-only prototype subset.
//
// Dafny target: --target js  (compile to JavaScript / Node.js)

module E4XTypes {

  // -------------------------------------------------------------------------
  // Option<T> — used for nullable fields
  // -------------------------------------------------------------------------
  datatype Option<T> = None | Some(value: T)

  // -------------------------------------------------------------------------
  // §13.2 — Namespace
  // prefix None is the undefined prefix (§13.2.5.1).
  // prefix Some("") is a default namespace.
  // §13.2 says ToXMLString generates a prefix when the stored prefix is
  // undefined. Serialise.dfy does not generate prefixes.
  // -------------------------------------------------------------------------
  datatype Namespace = Namespace(uri: string, prefix: Option<string>)

  // The no-namespace namespace (empty URI, empty prefix).
  const NoNamespace: Namespace := Namespace("", Some(""))

  // -------------------------------------------------------------------------
  // §13.3 — QName
  // A qualified XML name: (namespaceURI?, localName).
  //   uri = None   → matches any namespace  ("null" in spec §13.3)
  //   uri = Some u → must match namespace URI u
  // -------------------------------------------------------------------------
  datatype QName = QName(uri: Option<string>, localName: string)

  // Brace encoding used by the runtime QName.toString.
  // This is not §13.3.4.2. QNamePrototypeToString is that clause.
  // None omits the braces. Some(u) always includes them, even when u is empty.
  // Empty string stays Some(""), so it is not collapsed into the null-URI case.
  function QNameToString(q: QName): string
    ensures q.uri.None? ==> QNameToString(q) == q.localName
    ensures q.uri.Some? ==> QNameToString(q) == "{" + q.uri.value + "}" + q.localName
  {
    match q.uri
    case None => q.localName
    case Some(u) => "{" + u + "}" + q.localName
  }

  // §13.3.4.2 QName.prototype.toString (ECMA-357 2nd Ed., December 2005).
  // Step 1 rejects a this value whose [[Class]] is not "QName". Every value
  // here is a QName, so that guard is outside the function.
  // null uri (None) yields "*::" + localName.
  // The empty uri yields localName. Any other uri yields uri + "::" + localName.
  function QNamePrototypeToString(q: QName): string
    ensures q.uri.None? ==> QNamePrototypeToString(q) == "*::" + q.localName
    ensures q.uri == Some("") ==> QNamePrototypeToString(q) == q.localName
    ensures q.uri.Some? && q.uri.value != "" ==>
      QNamePrototypeToString(q) == q.uri.value + "::" + q.localName
  {
    match q.uri
    case None => "*::" + q.localName
    case Some(u) => if u == "" then q.localName else u + "::" + q.localName
  }

  // -------------------------------------------------------------------------
  // §9.1 — [[Class]] enumeration
  // The five node kinds used by XMLNode.[[Class]].
  // -------------------------------------------------------------------------
  datatype NodeKind =
    | Element
    | Attribute
    | Text
    | Comment
    | ProcessingInstruction

  // String spelling of each NodeKind (§13.4.4.25 nodeKind()).
  function NodeKindString(k: NodeKind): string
    ensures NodeKindString(k) in
      {"element","attribute","text","comment","processing-instruction"}
  {
    match k
    case Element              => "element"
    case Attribute            => "attribute"
    case Text                 => "text"
    case Comment              => "comment"
    case ProcessingInstruction => "processing-instruction"
  }

  // -------------------------------------------------------------------------
  // §9.1 — XMLNode  (recursive, immutable tree)
  //
  // Internal properties mapped to Dafny fields:
  //   [[Class]]              → kind
  //   [[Name]]               → name   (Some for element/attribute/PI; None for text/comment)
  //   [[Value]]              → value  (text/comment/PI data or attribute value; "" for elements)
  //   0 .. [[Length]]-1      → children  (the "numeric properties" of an element node)
  //   [[Attributes]]         → attributes  (attribute nodes; non-empty only on elements)
  //   [[InScopeNamespaces]]  → inScopeNamespaces
  //   [[Parent]]             → omitted (not needed for the read-only prototype)
  // -------------------------------------------------------------------------
  datatype XMLNode = XMLNode(
    kind:               NodeKind,
    name:               Option<QName>,
    value:              string,
    children:           seq<XMLNode>,
    attributes:         seq<XMLNode>,
    inScopeNamespaces:  seq<Namespace>
  )

  // §9.2 — XMLList: an ordered sequence of XML nodes.
  type XMLList = seq<XMLNode>

  // -------------------------------------------------------------------------
  // §9.1.1 — Property-key type  (result of ToXMLName, §10.6)
  //
  // We distinguish three shapes after parsing a raw string P:
  //   NumericKey(i)           — P was a decimal non-negative integer
  //   ChildQuery(ln, uri)     — element / child-wildcard query ("foo", "*")
  //   AttrQuery(ln, uri)      — attribute query ("@foo", "@*")
  //
  // The localName field holds "*" to denote the wildcard.
  // The uri field is None when the spec's namespace URI is null.
  //
  // Important distinction (spec §9.1.1.1, step 5):
  //   ChildQuery("*", None) → ALL children (element + text + comment + PI)
  //   ChildQuery("foo", _)  → only ELEMENT children matching name "foo"
  // -------------------------------------------------------------------------
  datatype XMLPropertyKey =
    | NumericKey(index: nat)
    | ChildQuery(localName: string, uri: Option<string>)
    | AttrQuery(localName: string, uri: Option<string>)

  // Parse a raw string property name into an XMLPropertyKey.
  // Captures the semantics of §10.6 ToXMLName for the prototype subset.
  // (Namespace-prefix resolution is simplified: no prefix lookup is performed.)
  function ParsePropertyKey(p: string): XMLPropertyKey
    requires p != ""
  {
    if IsNonNegativeIntString(p) then
      NumericKey(ParseNat(p))
    else if p == "@*" then
      AttrQuery("*", None)
    else if p[0] == '@' then
      AttrQuery(p[1..], None)
    else if p == "*" then
      ChildQuery("*", None)
    else
      ChildQuery(p, None)
  }

  // -------------------------------------------------------------------------
  // Well-formedness invariants for XMLNode  (§9.1)
  //
  // These encode the structural constraints that every valid E4X node must
  // satisfy and that our operations rely on.
  // -------------------------------------------------------------------------

  // Primary well-formedness predicate (structurally recursive).
  predicate WellFormed(n: XMLNode)
    decreases n
  {
    match n.kind
    case Element =>
      // Elements have a name, no value string, and structurally valid children/attrs.
      && n.name.Some?
      && n.value == ""
      // Children may be any kind except Attribute (§9.1: attributes are separate).
      && (forall i | 0 <= i < |n.children|
            :: n.children[i].kind != Attribute && WellFormed(n.children[i]))
      // Attribute list contains only Attribute nodes.
      && (forall i | 0 <= i < |n.attributes|
            :: n.attributes[i].kind == Attribute && WellFormed(n.attributes[i]))
    case Attribute =>
      // Attributes have a name, a string value, and no children or sub-attributes.
      && n.name.Some?
      && n.children == []
      && n.attributes == []
      && n.inScopeNamespaces == []
    case Text =>
      // Text nodes have no name, no children, no attributes.
      && n.name.None?
      && n.children == []
      && n.attributes == []
      && n.inScopeNamespaces == []
    case Comment =>
      // Comment nodes like text but with [[Class]] = "comment".
      && n.name.None?
      && n.children == []
      && n.attributes == []
      && n.inScopeNamespaces == []
    case ProcessingInstruction =>
      // PI nodes may have a name (the target), but no children or attributes.
      && n.children == []
      && n.attributes == []
  }

  // Well-formedness of an XMLList: every element of the sequence is well-formed.
  predicate WellFormedList(l: XMLList) {
    forall i | 0 <= i < |l| :: WellFormed(l[i])
  }

  // -------------------------------------------------------------------------
  // Helpers: numeric string parsing (used by ParsePropertyKey)
  // -------------------------------------------------------------------------

  // Canonical ECMAScript uint32 upper bound (2^32, exclusive).
  // ECMA-357 2nd Ed. §9.1.1.1 step 1, §9.2.1.1 step 1, §10.6.1 step 1, and
  // §13.4.4.6 step 1 test `ToString(ToUint32(P)) == ToString(P)`, where
  // ECMA-262 §7.1.7 ToUint32 yields an integer in [0, 2^32 - 1].
  const Uint32Limit: nat := 4294967296

  // Is s a valid canonical ECMAScript uint32 string (all ASCII digits, no
  // leading zeros except "0", and numeric value < 2^32)?
  //
  // Spec: ECMA-357 2nd Ed. §9.1.1.1 step 1, §10.6.1 step 1; ECMA-262 §7.1.7.
  // Rationale: Bounding ParseNat(s) < 2^32 aligns canonical digit-string
  // classification with ToString(ToUint32(s)) == s so strings >= 2^32 (such as
  // "4294967296") are not misclassified as numeric indices.
  // Deviation: Non-canonical numeric spellings (e.g. "1.0", "0x10", "1e2")
  // remain outside this predicate and are handled as residue in Convert.dfy.
  predicate IsNonNegativeIntString(s: string) {
    |s| > 0
    && (forall i | 0 <= i < |s| :: '0' <= s[i] <= '9')
    && (|s| == 1 || s[0] != '0')
    && ParseNat(s) < Uint32Limit
  }

  // Parse any string of characters as a nat (non-digit characters contribute 0).
  // No precondition: works for any string, terminates by |s|.
  function ParseNat(s: string): nat
    decreases |s|
  {
    if |s| == 0 then 0
    else
      var last := s[|s|-1];
      var d: nat :=
        if '0' <= last <= '9' then (last as int - '0' as int) as nat else 0;
      ParseNat(s[..|s|-1]) * 10 + d
  }

  // ECMA-262 §7.1.7 / ECMA-357 §10.6.1 step 1 boundary proof:
  // 0 and 2^32 - 1 are canonical uint32 strings; 2^32 and "00" are not.
  lemma Uint32Bounds()
    ensures IsNonNegativeIntString("0")
    ensures IsNonNegativeIntString("4294967295")
    ensures !IsNonNegativeIntString("4294967296")
    ensures !IsNonNegativeIntString("00")
  {
    assert ParseNat("0") == 0;
    assert ParseNat("4") == 4;
    assert "42"[..1] == "4" && ParseNat("42") == 42;
    assert "429"[..2] == "42" && ParseNat("429") == 429;
    assert "4294"[..3] == "429" && ParseNat("4294") == 4294;
    assert "42949"[..4] == "4294" && ParseNat("42949") == 42949;
    assert "429496"[..5] == "42949" && ParseNat("429496") == 429496;
    assert "4294967"[..6] == "429496" && ParseNat("4294967") == 4294967;
    assert "42949672"[..7] == "4294967" && ParseNat("42949672") == 42949672;
    assert "429496729"[..8] == "42949672" && ParseNat("429496729") == 429496729;
    assert "4294967295"[..9] == "429496729" && ParseNat("4294967295") == 4294967295;
    assert "4294967296"[..9] == "429496729" && ParseNat("4294967296") == 4294967296;
  }

  // -------------------------------------------------------------------------
  // Constructor helpers — convenience functions for building test nodes
  // -------------------------------------------------------------------------

  // Build a well-formed element node.
  function MakeElement(
    localName: string,
    children: seq<XMLNode>,
    attributes: seq<XMLNode>
  ): XMLNode
    requires forall i | 0 <= i < |children|
               :: children[i].kind != Attribute && WellFormed(children[i])
    requires forall i | 0 <= i < |attributes|
               :: attributes[i].kind == Attribute && WellFormed(attributes[i])
    ensures WellFormed(MakeElement(localName, children, attributes))
  {
    XMLNode(Element, Some(QName(None, localName)), "", children, attributes, [])
  }

  // Build a well-formed text node.
  function MakeText(content: string): XMLNode
    ensures WellFormed(MakeText(content))
  {
    XMLNode(Text, None, content, [], [], [])
  }

  // Build a well-formed attribute node.
  function MakeAttribute(localName: string, val: string): XMLNode
    ensures WellFormed(MakeAttribute(localName, val))
    ensures MakeAttribute(localName, val).kind == Attribute
  {
    XMLNode(Attribute, Some(QName(None, localName)), val, [], [], [])
  }

  // Build a well-formed comment node.
  function MakeComment(content: string): XMLNode
    ensures WellFormed(MakeComment(content))
  {
    XMLNode(Comment, None, content, [], [], [])
  }

  // Build a well-formed processing-instruction node.
  function MakePI(target: string, data: string): XMLNode
    ensures WellFormed(MakePI(target, data))
  {
    XMLNode(ProcessingInstruction, Some(QName(None, target)), data, [], [], [])
  }

}
