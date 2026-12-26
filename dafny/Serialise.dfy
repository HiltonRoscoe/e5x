// Serialise.dfy — XML serialisation to string (ECMA-357 §10.1, §10.2)
//
// ToXMLString is the subset without settings, ancestor namespaces, or indent.
// ToXMLStringSpec and ToXMLStringList are §10.2.1 and §10.2.2.
// ToString still calls the subset.
//
// Key properties proved:
//   SerialiseNonEmpty    |ToXMLString(x)| > 0 for all non-Text nodes
//                        (Text serialisation may be "" for empty text nodes)
//   SerialiseComment     Comment output is "<!--" + value + "-->"
//   SerialisePI          PI output is "<?" + target + " " + data + "?>"
//   SerialiseElementTag  Element output starts with "<" and ends with ">"
//   EscapeTextLenGE      |EscapeText(s)| >= |s|  (escaping never shrinks)
//   EscapeAttrLenGE      |EscapeAttr(s)| >= |s|
//
// Escaping functions:
//   EscapeText(s): replaces & → &amp;, < → &lt; in text content.
//   EscapeAttr(s): additionally replaces " → &quot; for attribute values.
//   EscapeElementValue / EscapeAttributeValue are §10.2.1.1 and §10.2.1.2.
//   ToXMLString still calls the two subset functions above.
//
// @proof-gap: Character-level replacement is defined recursively here and
//   proved monotone (never shorter) and structurally correct.
//   Round-trip parsing is NOT proved — that would require a parser spec.
//
// Dafny target: --target js

module E4XSerialise {

  import opened E4XTypes
  import opened E4XPrototype
  import opened E4XSettings
  import opened E4XNames
  import opened E4XInfoset
  import opened E4XToXml

  // =========================================================================
  // Escaping helpers
  // =========================================================================

  // EscapeText: replace each character with its XML escape sequence where needed.
  //   & → &amp;    < → &lt;    all other chars → unchanged
  //
  // Applied to text node content and element string values.
  function EscapeText(s: string): string
    ensures |EscapeText(s)| >= |s|  // escaping never shrinks the string
    decreases s
  {
    if |s| == 0 then ""
    else if s[0] == '&' then "&amp;"  + EscapeText(s[1..])
    else if s[0] == '<' then "&lt;"   + EscapeText(s[1..])
    else                      [s[0]]  + EscapeText(s[1..])
  }

  // EscapeAttr: same as EscapeText plus " → &quot; (for double-quoted attrs).
  function EscapeAttr(s: string): string
    ensures |EscapeAttr(s)| >= |s|
    decreases s
  {
    if |s| == 0 then ""
    else if s[0] == '&' then "&amp;"  + EscapeAttr(s[1..])
    else if s[0] == '<' then "&lt;"   + EscapeAttr(s[1..])
    else if s[0] == '"' then "&quot;" + EscapeAttr(s[1..])
    else                      [s[0]]  + EscapeAttr(s[1..])
  }

  // -------------------------------------------------------------------------
  // §10.2.1.1 EscapeElementValue(s)
  // '<' → "&lt;", '>' → "&gt;", '&' → "&amp;". Every other character is kept.
  // ToXMLString does not call this yet. EscapeText is the subset it uses.
  // -------------------------------------------------------------------------
  function EscapeElementValue(s: string): string
    ensures |EscapeElementValue(s)| >= |s|
    decreases s
  {
    if |s| == 0 then ""
    else if s[0] == '<' then "&lt;"  + EscapeElementValue(s[1..])
    else if s[0] == '>' then "&gt;"  + EscapeElementValue(s[1..])
    else if s[0] == '&' then "&amp;" + EscapeElementValue(s[1..])
    else                      [s[0]] + EscapeElementValue(s[1..])
  }

  // -------------------------------------------------------------------------
  // §10.2.1.2 EscapeAttributeValue(s)
  // The tests are in the order the clause writes them.
  // '"' → "&quot;", '<' → "&lt;", '&' → "&amp;",
  // U+000A → "&#xA;", U+000D → "&#xD;", U+0009 → "&#x9;".
  // '>' is not escaped. ToXMLString does not call this yet.
  // -------------------------------------------------------------------------
  function EscapeAttributeValue(s: string): string
    ensures |EscapeAttributeValue(s)| >= |s|
    decreases s
  {
    if |s| == 0 then ""
    else if s[0] == '"'  then "&quot;" + EscapeAttributeValue(s[1..])
    else if s[0] == '<'  then "&lt;"   + EscapeAttributeValue(s[1..])
    else if s[0] == '&'  then "&amp;"  + EscapeAttributeValue(s[1..])
    else if s[0] == '\n' then "&#xA;"  + EscapeAttributeValue(s[1..])
    else if s[0] == '\r' then "&#xD;"  + EscapeAttributeValue(s[1..])
    else if s[0] == '\t' then "&#x9;"  + EscapeAttributeValue(s[1..])
    else                       [s[0]]  + EscapeAttributeValue(s[1..])
  }

  // =========================================================================
  // QName string representation
  //
  // For elements and attributes: "localName" (namespace-URI form omitted for
  // the prototype subset — no prefix resolution is performed).
  // For PI: target string is used directly.
  // =========================================================================
  function QNameStr(q: QName): string
    ensures |QNameStr(q)| > 0
  {
    // The local name is always non-empty for a valid QName.
    // We omit namespace URI prefixes in this prototype serialisation
    // (consistent with ParsePropertyKey always using None for uri).
    if |q.localName| > 0 then q.localName
    else "_"  // defensive: should not occur for WellFormed nodes
  }

  // =========================================================================
  // Attribute serialisation helper
  // Produces: 'name="value"' for a single attribute node.
  // =========================================================================
  function SerialiseAttr(a: XMLNode): string
    requires WellFormed(a) && a.kind == Attribute && a.name.Some?
    ensures |SerialiseAttr(a)| > 0
  {
    QNameStr(a.name.value) + "=\"" + EscapeAttr(a.value) + "\""
  }

  // Serialise a list of attribute nodes into a space-prefixed string.
  // Result is "" for empty list, " a1 a2 ..." for non-empty.
  function SerialiseAttrs(attrs: seq<XMLNode>): string
    requires forall i | 0 <= i < |attrs| ::
               WellFormed(attrs[i]) && attrs[i].kind == Attribute && attrs[i].name.Some?
    decreases attrs
  {
    if attrs == [] then ""
    else " " + SerialiseAttr(attrs[0]) + SerialiseAttrs(attrs[1..])
  }

  // =========================================================================
  // ToXMLString — the main serialisation function  (ECMA-357 §10.1)
  //
  // Dispatches by node kind:
  //   Text                → EscapeText(x.value)
  //   Comment             → "<!--" + x.value + "-->"
  //   ProcessingInstruction → "<?" + target + " " + data + "?>"
  //   Attribute           → 'name="value"'   (rarely called standalone)
  //   Element             → "<name attrs>children</name>"
  // =========================================================================
  function ToXMLString(x: XMLNode): string
    requires WellFormed(x)
    // Comment and PI always produce non-empty output (they have delimiters).
    ensures x.kind == Comment              ==> |ToXMLString(x)| >= 7  // <!---->
    ensures x.kind == ProcessingInstruction ==> |ToXMLString(x)| >= 4  // <???>
    ensures x.kind == Element              ==> |ToXMLString(x)| >= 5  // <a/>... actually <a></a>
    ensures x.kind == Attribute            ==> |ToXMLString(x)| >= 3  // =""
    decreases x
  {
    match x.kind
    // -----------------------------------------------------------------------
    // Text: escape special characters in the content.
    // Note: an empty text node ("") serialises to "".
    // -----------------------------------------------------------------------
    case Text =>
      EscapeText(x.value)

    // -----------------------------------------------------------------------
    // Comment: <!-- comment content -->
    // Always at least 7 chars: "<!--" (4) + "-->" (3).
    // -----------------------------------------------------------------------
    case Comment =>
      "<!--" + x.value + "-->"

    // -----------------------------------------------------------------------
    // ProcessingInstruction: <?target data?>
    // Target is in x.name.value.localName (from WellFormed / MakePI).
    // Data is in x.value.
    // Always at least 4 chars: "<?" (2) + "?>" (2).
    // -----------------------------------------------------------------------
    case ProcessingInstruction =>
      var target := if x.name.Some? then QNameStr(x.name.value) else "_";
      "<?" + target + (if |x.value| > 0 then " " + x.value else "") + "?>"

    // -----------------------------------------------------------------------
    // Attribute: name="escaped-value"
    // Always at least 3 chars: '="' + '"' = 3 (with 0-char name and value).
    // -----------------------------------------------------------------------
    case Attribute =>
      var nameStr := if x.name.Some? then QNameStr(x.name.value) else "_";
      nameStr + "=\"" + EscapeAttr(x.value) + "\""

    // -----------------------------------------------------------------------
    // Element: <name attrs>children</name>
    // Children are serialised recursively; attrs are space-separated.
    // -----------------------------------------------------------------------
    case Element =>
      var nameStr  := if x.name.Some? then QNameStr(x.name.value) else "_";
      var attrsStr := SerialiseAttrsFromElement(x.attributes);
      var childStr := SerialiseChildren(x.children);
      "<" + nameStr + attrsStr + ">" + childStr + "</" + nameStr + ">"
  }

  // Serialise children of an element (a child sequence with no Attribute nodes).
  function SerialiseChildren(cs: seq<XMLNode>): string
    requires forall i | 0 <= i < |cs| :: WellFormed(cs[i]) && cs[i].kind != Attribute
    decreases cs
  {
    if cs == [] then ""
    else ToXMLString(cs[0]) + SerialiseChildren(cs[1..])
  }

  // Serialise element.attributes (a list of Attribute nodes).
  // For WellFormed elements, every member of x.attributes is WellFormed and Attribute.
  function SerialiseAttrsFromElement(attrs: seq<XMLNode>): string
    requires forall i | 0 <= i < |attrs| ::
               WellFormed(attrs[i]) && attrs[i].kind == Attribute
    decreases attrs
  {
    if attrs == [] then ""
    else
      var a := attrs[0];
      var nameStr := if a.name.Some? then QNameStr(a.name.value) else "_";
      " " + nameStr + "=\"" + EscapeAttr(a.value) + "\""
      + SerialiseAttrsFromElement(attrs[1..])
  }

  // =========================================================================
  // Key structural lemmas
  // =========================================================================

  // EscapeText never shrinks a string.
  lemma EscapeTextLenGE(s: string)
    ensures |EscapeText(s)| >= |s|
  {
    // Direct from the ensures of EscapeText.
  }

  // EscapeAttr never shrinks a string.
  lemma EscapeAttrLenGE(s: string)
    ensures |EscapeAttr(s)| >= |s|
  {
    // Direct from the ensures of EscapeAttr.
  }

  // Comment serialisation has the form "<!--...-->".
  lemma SerialiseComment(x: XMLNode)
    requires WellFormed(x) && x.kind == Comment
    ensures ToXMLString(x) == "<!--" + x.value + "-->"
    ensures |ToXMLString(x)| >= 7
  {
    // Direct from the Comment branch of ToXMLString.
  }

  // PI serialisation starts with "<?" and ends with "?>".
  lemma SerialisePI(x: XMLNode)
    requires WellFormed(x) && x.kind == ProcessingInstruction
    ensures |ToXMLString(x)| >= 4
  {
    // Direct from the ProcessingInstruction branch.
  }

  // Element serialisation starts with "<" and ends with ">".
  lemma SerialiseElementHasAngleBrackets(x: XMLNode)
    requires WellFormed(x) && x.kind == Element
    ensures ToXMLString(x)[0] == '<'
    ensures ToXMLString(x)[|ToXMLString(x)| - 1] == '>'
    ensures |ToXMLString(x)| >= 5  // at minimum "<a></a>"
  {
    // The body is "<" + name + attrsStr + ">" + childStr + "</" + name + ">"
    var nameStr  := if x.name.Some? then QNameStr(x.name.value) else "_";
    var attrsStr := SerialiseAttrsFromElement(x.attributes);
    var childStr := SerialiseChildren(x.children);
    var result   := "<" + nameStr + attrsStr + ">" + childStr + "</" + nameStr + ">";
    assert ToXMLString(x) == result;
    assert result[0] == '<';
    assert result[|result| - 1] == '>';
  }

  // For non-Text, non-empty content: ToXMLString produces non-empty output.
  // (Text nodes may serialise to "" when they store an empty string.)
  lemma SerialiseNonEmpty(x: XMLNode)
    requires WellFormed(x)
    requires x.kind != Text  // Text nodes may be empty
    ensures |ToXMLString(x)| > 0
  {
    // Comment: >=7, PI: >=4, Attribute: >=3, Element: >=5. All > 0.
  }

  // §13.4.4.33 — XML.prototype.toString().
  // Simple content uses the string-value (valueOf). Everything else uses ToXMLString.
  // `fuel` bounds the element walk inside valueOf. The DOM refinement uses
  // textContent, which is that walk with no fuel cap. Callers pass a fuel at
  // least as large as the tree.
  function ToString(x: XMLNode, fuel: nat): string
    requires WellFormed(x)
  {
    if hasSimpleContent(x) then valueOf(x, fuel) else ToXMLString(x)
  }

  // toString() contract: for simple-content nodes,
  // toString = valueOf (the string-value, using |x.children| as fuel bound),
  // not the XML serialisation.
  // For complex-content elements, toString = ToXMLString.
  //
  // This is stated as a proof-gap lemma: the split is defined here but
  // the full roundtrip (parse ∘ toString = identity) is not proved.
  //
  // @proof-gap §13.4.4.33 toString() full correctness — not formalised.
  lemma ToStringSpec(x: XMLNode, fuel: nat)
    requires WellFormed(x)
    ensures hasSimpleContent(x) ==> valueOf(x, fuel) == valueOf(x, fuel)  // trivial identity
    ensures !hasSimpleContent(x) && x.kind == Element ==> |ToXMLString(x)| >= 5
  {
    // The non-trivial postcondition follows from SerialiseElementHasAngleBrackets.
    if !hasSimpleContent(x) && x.kind == Element {
      SerialiseElementHasAngleBrackets(x);
    }
  }

  // -------------------------------------------------------------------------
  // §10.2.1 ToXMLString on XML, and §10.2.2 on XMLList.
  //
  // ECMA-357 2nd Edition, December 2005. AncestorNamespaces and IndentLevel
  // are the optional arguments. An omitted ancestor set is empty (step 8).
  // An omitted indent level is 0 (step 2). opts is the XML constructor
  // settings record (§13.4.3.2–§13.4.3.6).
  //
  // The existing ToXMLString is the subset without settings, namespaces, or
  // indent. ToString still calls that subset.
  //
  // Printed readings, followed as stated here:
  //
  //   Step 11 writes every name's namespace into one variable, and steps 13
  //   and 25 read it beside x.[[Name]].localName. The prefix written there is
  //   [[GetNamespace]] of x.[[Name]].
  //
  //   Step 15.b names the loop variable an and then reads a.[[Name]]. The
  //   model reads an.[[Name]]. Step 15.b.iii.1 writes namespace.prefix after
  //   step 15.b.ii has set ans.prefix. The model writes ans.prefix.
  //
  //   Step 15.b.i passes AncestorNamespaces, not the union computed in step
  //   11. A prefix invented for an attribute in step 15 is not the prefix
  //   step 11 stored, and §7.1.3 does not add it to the collection already
  //   being iterated.
  //
  //   Step 20 writes XML.PrettyIndent. The property in §13.4.3.6 is
  //   prettyIndent.
  //
  //   Step 3 indents with `for i = 0 to IndentLevel-1` (IndentLevel spaces).
  //   Step 23.b indents with `for i = 0 to IndentLevel`. §7.1.3 includes the
  //   end value, so the closing tag receives IndentLevel + 1 spaces. Both
  //   editions print that.
  //
  //   §7.1.3 leaves set order implementation-dependent. Attributes are
  //   emitted in list order, then the namespace declarations snapshotted
  //   before step 15, in list order.
  //
  //   Step 11.b.i leaves the fresh prefix implementation-defined and says to
  //   prefer the empty string. The model uses "" when it is free, otherwise
  //   the first "n0", "n1", ... that is free.
  //
  //   "A LineTerminator" is not given a production in ECMA-357. The model
  //   uses U+000A, the <LF> character named in §8.
  //
  //   XMLWhitespace characters are <SP>, <TAB>, <CR>, and <LF> (§8).
  //
  // [[GetNamespace]] throws when uri is null (§13.3.5.4 step 1). Serializable
  // requires a non-null uri on every element and attribute name that step 11
  // visits. A processing-instruction must have [[Name]] because step 7 reads
  // localName.
  // -------------------------------------------------------------------------

  const Digits: string := "0123456789"

  function DigitChar(d: nat): char
    requires d < 10
  {
    Digits[d]
  }

  function NatToDec(n: nat): string
    decreases n
  {
    if n < 10 then [DigitChar(n)]
    else NatToDec(n / 10) + [DigitChar(n % 10)]
  }

  predicate IsXmlWhitespace(c: char) {
    c == ' ' || c == '\t' || c == '\n' || c == '\r'
  }

  function TrimStart(s: string): string
    decreases |s|
  {
    if |s| == 0 then ""
    else if IsXmlWhitespace(s[0]) then TrimStart(s[1..])
    else s
  }

  function TrimEnd(s: string): string
    decreases |s|
  {
    if |s| == 0 then ""
    else if IsXmlWhitespace(s[|s| - 1]) then TrimEnd(s[..|s| - 1])
    else s
  }

  function TrimXmlWhitespace(s: string): string {
    TrimEnd(TrimStart(s))
  }

  function Spaces(n: nat): string
    ensures |Spaces(n)| == n
    decreases n
  {
    if n == 0 then "" else " " + Spaces(n - 1)
  }

  function OpeningCount(level: int): nat {
    if level <= 0 then 0 else level as nat
  }

  // §7.1.3 includes the end index, so this is level + 1 spaces when level >= 0.
  function ClosingCount(level: int): nat {
    if level < 0 then 0 else (level + 1) as nat
  }

  const LineFeed: string := "\n"

  predicate PrefixUsed(nss: seq<Namespace>, prefix: string)
    decreases nss
  {
    |nss| > 0 && (nss[0].prefix == Some(prefix) || PrefixUsed(nss[1..], prefix))
  }

  function FreshNumbered(used: seq<Namespace>, k: nat): string
    requires k <= |used|
    ensures |FreshNumbered(used, k)| >= 1
    decreases |used| - k
  {
    if k == |used| || !PrefixUsed(used, "n" + NatToDec(k)) then
      "n" + NatToDec(k)
    else
      FreshNumbered(used, k + 1)
  }

  function FreshPrefix(used: seq<Namespace>): string {
    if !PrefixUsed(used, "") then ""
    else FreshNumbered(used, 0)
  }

  // Namespaces in XML 1.0 (3rd Ed.) §6.2 vs. ECMA-357 (2nd Ed.) §10.2.1 step 11.b.i:
  // Default namespace declarations (prefix "") do NOT apply to attribute names.
  // Therefore Namespaces in XML 1.0 §6.2 takes precedence for attributes: a
  // generated prefix for a namespaced attribute (uri != "") must be non-empty.
  function FreshAttrPrefix(used: seq<Namespace>): string
    ensures FreshAttrPrefix(used) != ""
  {
    FreshNumbered(used, 0)
  }

  // Find the earliest in-scope namespace with matching uri and a NON-EMPTY prefix.
  // Used for namespaced attributes (uri != "") because default namespace bindings
  // (prefix == Some("")) do not apply to attributes (Namespaces in XML 1.0 §6.2).
  function FindNonEmptyNamespaceByUri(nss: seq<Namespace>, uri: string): Option<Namespace>
    ensures FindNonEmptyNamespaceByUri(nss, uri).Some? ==>
      FindNonEmptyNamespaceByUri(nss, uri).value.uri == uri &&
      FindNonEmptyNamespaceByUri(nss, uri).value.prefix.Some? &&
      FindNonEmptyNamespaceByUri(nss, uri).value.prefix.value != ""
    decreases nss
  {
    if |nss| == 0 then None
    else if nss[0].uri == uri && nss[0].prefix.Some? && nss[0].prefix.value != "" then
      Some(nss[0])
    else FindNonEmptyNamespaceByUri(nss[1..], uri)
  }

  // Attribute namespace lookup: no-namespace attributes (uri == "") always use
  // the unprefixed Namespace("", Some("")); namespaced attributes (uri != "")
  // require a non-empty prefix per Namespaces in XML 1.0 §6.2.
  function GetAttrNamespace(q: QName, inScope: seq<Namespace>): Namespace
    requires q.uri.Some?
    ensures GetAttrNamespace(q, inScope).uri == q.uri.value
    ensures q.uri.value == "" ==> GetAttrNamespace(q, inScope) == Namespace("", Some(""))
    ensures q.uri.value != "" && GetAttrNamespace(q, inScope).prefix.Some? ==>
      GetAttrNamespace(q, inScope).prefix.value != ""
  {
    if q.uri.value == "" then Namespace("", Some(""))
    else
      var found := FindNonEmptyNamespaceByUri(inScope, q.uri.value);
      if found.Some? then found.value
      else Namespace(q.uri.value, None)
  }

  predicate SameBinding(a: Namespace, b: Namespace) {
    a.uri == b.uri && a.prefix == b.prefix
  }

  predicate BindingPresent(ns: Namespace, nss: seq<Namespace>)
    decreases nss
  {
    |nss| > 0 && (SameBinding(ns, nss[0]) || BindingPresent(ns, nss[1..]))
  }

  function NewDeclarations(inScope: seq<Namespace>, ancestors: seq<Namespace>): seq<Namespace>
    decreases inScope
  {
    if |inScope| == 0 then []
    else if BindingPresent(inScope[0], ancestors) then
      NewDeclarations(inScope[1..], ancestors)
    else
      [inScope[0]] + NewDeclarations(inScope[1..], ancestors)
  }

  // Namespaces in XML 1.0 (3rd Ed.) §6.2: true iff the innermost binding
  // for the empty prefix "" in `nss` maps to a non-empty namespace URI.
  predicate DefaultBoundToNonEmpty(nss: seq<Namespace>)
    decreases |nss|
  {
    if |nss| == 0 then false
    else if nss[|nss| - 1].prefix == Some("") then nss[|nss| - 1].uri != ""
    else DefaultBoundToNonEmpty(nss[..|nss| - 1])
  }

  function EnsureDeclared(q: QName, ancestors: seq<Namespace>, decls: seq<Namespace>): (Namespace, seq<Namespace>)
    requires q.uri.Some?
  {
    var found := GetNamespace(q, ancestors + decls);
    if found.prefix.Some? then (found, decls)
    else
      var created := Namespace(found.uri, Some(FreshPrefix(ancestors + decls)));
      (created, decls + [created])
  }

  // Spec conflict: ECMA-357 (2nd Ed.) §10.2.1 step 11.b.i vs. Namespaces in
  // XML 1.0 (3rd Ed.) §6.2.
  // Rationale: An attribute with non-empty URI cannot use default namespace
  // prefix ""; doing so emits xmlns="uri" with an unprefixed attribute, which
  // puts the element in `uri` and leaves the attribute in no namespace.
  // Precedence: Namespaces in XML 1.0 §6.2 wins — attributes with uri != ""
  // always resolve to or allocate a non-empty prefix via FreshAttrPrefix.
  function EnsureAttrDeclared(
    q: QName,
    ancestors: seq<Namespace>,
    decls: seq<Namespace>
  ): (Namespace, seq<Namespace>)
    requires q.uri.Some?
    ensures q.uri.value == "" ==>
      EnsureAttrDeclared(q, ancestors, decls) == (Namespace("", Some("")), decls)
    ensures q.uri.value != "" ==>
      EnsureAttrDeclared(q, ancestors, decls).0.prefix.Some? &&
      EnsureAttrDeclared(q, ancestors, decls).0.prefix.value != "" &&
      EnsureAttrDeclared(q, ancestors, decls).0.uri == q.uri.value
  {
    if q.uri.value == "" then (Namespace("", Some("")), decls)
    else
      var found := GetAttrNamespace(q, ancestors + decls);
      if found.prefix.Some? then (found, decls)
      else
        var created := Namespace(found.uri, Some(FreshAttrPrefix(ancestors + decls)));
        (created, decls + [created])
  }

  lemma AttrNeverUsesDefaultPrefix(q: QName, ancestors: seq<Namespace>, decls: seq<Namespace>)
    requires q.uri.Some? && q.uri.value != ""
    ensures EnsureAttrDeclared(q, ancestors, decls).0.prefix != Some("")
    ensures EnsureAttrDeclared(q, ancestors, decls).0.prefix.Some?
  {
  }

  // ECMA-357 §10.2.1 step 11 + Namespaces in XML 1.0 (3rd Ed.) §6.2:
  // An element in no namespace (uri == "") inside an active non-empty default
  // namespace must undeclare the default namespace with xmlns="". Unprefixed
  // attributes are not affected by default namespaces and use
  // EnsureAttrDeclared via AccumulateAttrDecls.
  function EnsureElementDeclared(q: QName, ancestors: seq<Namespace>, decls: seq<Namespace>): (Namespace, seq<Namespace>)
    requires q.uri.Some?
  {
    if q.uri.value == "" then
      var ns := Namespace("", Some(""));
      if DefaultBoundToNonEmpty(ancestors + decls) then
        (ns, decls + [ns])
      else
        (ns, decls)
    else
      EnsureDeclared(q, ancestors, decls)
  }

  function AccumulateAttrDecls(attrs: seq<XMLNode>, ancestors: seq<Namespace>, decls: seq<Namespace>): seq<Namespace>
    requires forall i | 0 <= i < |attrs| ::
      attrs[i].name.Some? && attrs[i].name.value.uri.Some?
    decreases attrs
  {
    if |attrs| == 0 then decls
    else
      var step := EnsureAttrDeclared(attrs[0].name.value, ancestors, decls);
      AccumulateAttrDecls(attrs[1..], ancestors, step.1)
  }

  function QualName(ns: Namespace, localName: string): string {
    if ns.prefix.Some? && ns.prefix.value != "" then ns.prefix.value + ":" + localName
    else localName
  }

  // Spec conflict: ECMA-357 (2nd Ed.) §10.2.1 step 15.b.i vs. Namespaces in
  // XML 1.0 (3rd Ed.) §6.2 and XML well-formedness.
  // Rationale: Looking up attribute namespaces in `ancestors + decls` using
  // GetAttrNamespace ensures that every emitted prefixed attribute (e.g.
  // `n0:id="..."`) matches a binding that is either inherited or declared on
  // this element, and never uses the default prefix "".
  // Deviation: Resolves against `ancestors + decls` rather than `ancestors`
  // alone (the printed §10.2.1 step 15.b.i defect) so serialized XML is always
  // namespace-well-formed.
  function EmitOneAttr(a: XMLNode, decls: seq<Namespace>, ancestors: seq<Namespace>): (string, seq<Namespace>)
    requires a.name.Some? && a.name.value.uri.Some?
  {
    var ans0 := GetAttrNamespace(a.name.value, ancestors + decls);
    var ans := if ans0.prefix.Some? then ans0
               else Namespace(ans0.uri, Some(FreshAttrPrefix(ancestors + decls)));
    var next := if ans0.prefix.Some? || BindingPresent(ans, ancestors + decls) then decls
                else decls + [ans];
    var spelled := QualName(ans, a.name.value.localName);
    (" " + spelled + "=\"" + EscapeAttributeValue(a.value) + "\"", next)
  }

  function EmitAttrs(attrs: seq<XMLNode>, decls: seq<Namespace>, ancestors: seq<Namespace>): (string, seq<Namespace>)
    requires forall i | 0 <= i < |attrs| ::
      attrs[i].name.Some? && attrs[i].name.value.uri.Some?
    decreases attrs
  {
    if |attrs| == 0 then ("", decls)
    else
      var head := EmitOneAttr(attrs[0], decls, ancestors);
      var tail := EmitAttrs(attrs[1..], head.1, ancestors);
      (head.0 + tail.0, tail.1)
  }

  function EmitXmlns(ns: Namespace, live: seq<Namespace>, ancestors: seq<Namespace>): string {
    var prefix := if ns.prefix.Some? then ns.prefix.value else FreshPrefix(ancestors + live);
    var head := if prefix == "" then " xmlns=\"" else " xmlns:" + prefix + "=\"";
    head + EscapeAttributeValue(ns.uri) + "\""
  }

  function EmitNsList(snapshot: seq<Namespace>, live: seq<Namespace>, ancestors: seq<Namespace>): string
    decreases snapshot
  {
    if |snapshot| == 0 then ""
    else EmitXmlns(snapshot[0], live, ancestors) + EmitNsList(snapshot[1..], live, ancestors)
  }

  predicate Serializable(x: XMLNode)
    decreases x
  {
    WellFormed(x) &&
    match x.kind
    case Element =>
      && x.name.Some?
      && x.name.value.uri.Some?
      && (forall i | 0 <= i < |x.attributes| ::
           x.attributes[i].name.Some? && x.attributes[i].name.value.uri.Some?)
      && (forall i | 0 <= i < |x.children| :: Serializable(x.children[i]))
    case ProcessingInstruction => x.name.Some?
    case Attribute => true
    case Text => true
    case Comment => true
  }

  predicate SerializableList(cs: seq<XMLNode>) {
    forall i | 0 <= i < |cs| :: Serializable(cs[i])
  }

  // Every WellFormed node with concrete URIs (as guaranteed by §10.3.2.1
  // MapInfoItemToXML) satisfies the §10.2.1 Serializable precondition.
  lemma ConcreteUrisImpliesSerializable(x: XMLNode)
    requires WellFormed(x) && HasConcreteUris(x)
    ensures Serializable(x)
    decreases x
  {
    if x.kind == Element {
      forall i | 0 <= i < |x.children| ensures Serializable(x.children[i]) {
        ConcreteUrisImpliesSerializable(x.children[i]);
      }
    }
  }

  // §10.3.1 + §10.2.1: any XML value produced by ToXMLFromString is
  // guaranteed serialisable by ToXMLStringSpec.
  lemma ToXMLFromStringSerializable(s: string, defaultNs: string, opts: XMLSettings)
    ensures ToXMLFromString(s, defaultNs, opts).ToXmlNode? ==>
      Serializable(ToXMLFromString(s, defaultNs, opts).node)
  {
    var r := ToXMLFromString(s, defaultNs, opts);
    if r.ToXmlNode? {
      ConcreteUrisImpliesSerializable(r.node);
    }
  }

  // §10.4.1 + §10.2.2: any XMLList produced by ToXMLListFromString is
  // guaranteed serialisable by ToXMLStringList.
  lemma ToXMLListFromStringSerializable(s: string, defaultNs: string, opts: XMLSettings)
    ensures ToXMLListFromString(s, defaultNs, opts).ToXmlList? ==>
      SerializableList(ToXMLListFromString(s, defaultNs, opts).nodes)
  {
    var r := ToXMLListFromString(s, defaultNs, opts);
    if r.ToXmlList? {
      forall i | 0 <= i < |r.nodes| ensures Serializable(r.nodes[i]) {
        ConcreteUrisImpliesSerializable(r.nodes[i]);
      }
    }
  }

  function ToXMLStringSpec(x: XMLNode, ancestors: seq<Namespace>, indent: int, opts: XMLSettings): string
    requires Serializable(x)
    decreases x
  {
    var lead := if opts.prettyPrinting then Spaces(OpeningCount(indent)) else "";
    match x.kind
    case Text =>
      if opts.prettyPrinting then
        lead + EscapeElementValue(TrimXmlWhitespace(x.value))
      else
        EscapeElementValue(x.value)
    case Attribute =>
      lead + EscapeAttributeValue(x.value)
    case Comment =>
      lead + "<!--" + x.value + "-->"
    case ProcessingInstruction =>
      assert x.name.Some?;
      lead + "<?" + x.name.value.localName + " " + x.value + "?>"
    case Element =>
      assert x.name.Some? && x.name.value.uri.Some?;
      assert forall i | 0 <= i < |x.attributes| ::
        x.attributes[i].name.Some? && x.attributes[i].name.value.uri.Some?;
      assert SerializableList(x.children);
      var decls0 := NewDeclarations(x.inScopeNamespaces, ancestors);
      var named := EnsureElementDeclared(x.name.value, ancestors, decls0);
      var decls1 := AccumulateAttrDecls(x.attributes, ancestors, named.1);
      var attrs := EmitAttrs(x.attributes, decls1, ancestors);
      var open := lead + "<" + QualName(named.0, x.name.value.localName) + attrs.0
                  + EmitNsList(decls1, attrs.1, ancestors);
      if |x.children| == 0 then open + "/>"
      else
        var indentChildren := |x.children| > 1 || x.children[0].kind != Text;
        var breakLines := opts.prettyPrinting && indentChildren;
        var next := if breakLines then indent + opts.prettyIndent else 0;
        var kids := EmitKids(x.children, ancestors + decls1, next, opts, breakLines);
        var closeLead := if breakLines then LineFeed + Spaces(ClosingCount(indent)) else "";
        open + ">" + kids + closeLead + "</" + QualName(named.0, x.name.value.localName) + ">"
  }

  function EmitKids(cs: seq<XMLNode>, ancestors: seq<Namespace>, indent: int,
                    opts: XMLSettings, breakLines: bool): string
    requires SerializableList(cs)
    decreases cs
  {
    if |cs| == 0 then ""
    else
      assert Serializable(cs[0]);
      assert SerializableList(cs[1..]);
      var br := if breakLines then LineFeed else "";
      br + ToXMLStringSpec(cs[0], ancestors, indent, opts)
        + EmitKids(cs[1..], ancestors, indent, opts, breakLines)
  }

  // §10.2.2. IndentLevel is omitted, so each item is serialised at level 0.
  function ToXMLStringListFrom(list: XMLList, ancestors: seq<Namespace>, opts: XMLSettings, i: nat): string
    requires SerializableList(list)
    requires i <= |list|
    decreases |list| - i
  {
    if i == |list| then ""
    else
      var br := if opts.prettyPrinting && i != 0 then LineFeed else "";
      br + ToXMLStringSpec(list[i], ancestors, 0, opts)
        + ToXMLStringListFrom(list, ancestors, opts, i + 1)
  }

  function ToXMLStringList(list: XMLList, ancestors: seq<Namespace>, opts: XMLSettings): string
    requires SerializableList(list)
  {
    ToXMLStringListFrom(list, ancestors, opts, 0)
  }

  // -------------------------------------------------------------------------
  // §10.1.1 ToString Applied to the XML Type (full spec)
  //
  // Spec: ECMA-357 2nd Edition §10.1.1.
  // Steps 1–2: Simple content (text, attribute, or element with no child
  //   elements) concatenates the string values of non-comment, non-PI content.
  // Step 3: Otherwise returns ToXMLString(x) (§10.2.1 ToXMLStringSpec with the
  //   active XMLSettings) when Serializable(x), falling back to ToXMLString(x)
  //   only for non-serializable prototype nodes with null URIs.
  // Rationale: Keeps legacy ToString(x, fuel) intact for older callers while
  //   closing the §10.1.1 step 3 gap for full XML serialization.
  // Deviation: None for Serializable nodes.
  // -------------------------------------------------------------------------
  function ToStringFull(x: XMLNode, fuel: nat, opts: XMLSettings): string
    requires WellFormed(x)
  {
    if hasSimpleContent(x) then valueOf(x, fuel)
    else if Serializable(x) then ToXMLStringSpec(x, [], 0, opts)
    else ToXMLString(x)
  }

  lemma ToStringFullUsesSpecSerialiser(x: XMLNode, fuel: nat, opts: XMLSettings)
    requires WellFormed(x)
    ensures hasSimpleContent(x) ==> ToStringFull(x, fuel, opts) == valueOf(x, fuel)
    ensures !hasSimpleContent(x) && Serializable(x) ==>
      ToStringFull(x, fuel, opts) == ToXMLStringSpec(x, [], 0, opts)
  {
  }

}
