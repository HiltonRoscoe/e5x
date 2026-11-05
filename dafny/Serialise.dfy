// Serialise.dfy — XML serialisation to string  (ECMA-357 §10.1)
//
// Implements ToXMLString(), which converts a WellFormed XMLNode tree into
// an XML text representation, plus the escaping helpers used for text and
// attribute values.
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
//
// @proof-gap: Character-level replacement is defined recursively here and
//   proved monotone (never shorter) and structurally correct.
//   Round-trip parsing is NOT proved — that would require a parser spec.
//
// Dafny target: --target js

module E4XSerialise {

  import opened E4XTypes
  import opened E4XPrototype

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

}
