// Initialiser.dfy — ECMA-357 2nd Edition (December 2005) §11.1.4 and §11.1.5.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// The scanners are E4XLexical. A hole is already a string, an XML value,
// or an XMLList. Boolean, Number, and ordinary Object need ToString and
// stay out of HoleValue. Content holes use the subset ToXMLString.
// The default namespace is the caller's Namespace. GetDefaultNamespace
// is not called.

module E4XInitialiser {

  import opened E4XTypes
  import opened E4XSettings
  import opened E4XXmlNames
  import opened E4XXmlParse
  import opened E4XLexical
  import E4XToXml
  import opened E4XSerialise
  import opened E4XInternal

  // -------------------------------------------------------------------------
  // Holes. The expression is already evaluated. A string, an XML value, or
  // an XMLList are the in-scope values. Boolean, Number, and ordinary
  // Object need ToString and stay out of this datatype.
  //
  // Tag-name holes, spread holes, and attribute-value holes use ToString.
  // XML uses ToString(node, ElemDepth). XMLList uses ToStringList.
  // Element-content holes use ToXMLString for XML and a concatenation of
  // ToXMLString for XMLList. That is the subset serialiser. ToXMLStringSpec
  // requires Serializable, and Serializable requires every element uri to
  // be Some. MakeElement stores QName(None, localName), so those nodes are
  // not Serializable. Ancestors are empty because XMLNode has no parent.
  // A string in element content uses EscapeElementValue.
  //
  // §11.1.4's attribute-value steps concatenate space, name, "=", and
  // EscapeAttributeValue(ToString(expression)). They do not write quotes.
  // The same clause's overview assigns id="5". EscapeAttributeValue exists
  // to escape a quote, and an unquoted value is not the XML that example
  // assigns. This model writes one pair of double quotes around the escaped
  // value. A literal XMLAttributeValue already includes its source quotes,
  // so a second pair is not added.
  //
  // Attribute names in the grammar are XMLName. The overview
  // {attributename}={attributevalue} is not a production. A spread hole is
  // XMLWhitespace { Expression }, and it contributes one space plus ToString.
  // -------------------------------------------------------------------------
  datatype HoleValue =
    | HoleString(s: string)
    | HoleXml(node: XMLNode)
    | HoleList(items: XMLList)

  predicate HoleWellFormed(hole: HoleValue) {
    match hole
    case HoleString(_) => true
    case HoleXml(node) => WellFormed(node)
    case HoleList(items) => WellFormedList(items)
  }

  predicate HolesWellFormed(holes: seq<HoleValue>) {
    forall k | 0 <= k < |holes| :: HoleWellFormed(holes[k])
  }

  function HoleToString(hole: HoleValue): string
    requires HoleWellFormed(hole)
  {
    match hole
    case HoleString(s) => s
    case HoleXml(node) => ToString(node, ElemDepth(node))
    case HoleList(items) => ToStringList(items)
  }

  // Compact settings for serializing XML/XMLList content holes in §11.1.4.
  // Spec: ECMA-357 2nd Edition §11.1.4 (XML Initialiser content holes).
  // Rationale: Matches packages/runtime/src/assemble.js#serialiseHoleNode so
  // Serializable nodes preserve namespaces, self-closing tags, and spec
  // escapes, while falling back to ToXMLString for prototype nodes with null URIs.
  // Deviation: Uses compact (non-pretty) settings inside literal assembly.
  const CompactHoleSettings: XMLSettings := XMLSettings(true, true, true, false, 0)

  function SerialiseHoleNode(node: XMLNode): string
    requires WellFormed(node)
  {
    if Serializable(node) then ToXMLStringSpec(node, [], 0, CompactHoleSettings)
    else ToXMLString(node)
  }

  function ToXMLStringItems(items: XMLList): string
    requires WellFormedList(items)
    decreases |items|
  {
    if |items| == 0 then ""
    else
      WellFormedListDrop(items);
      assert WellFormed(items[0]);
      SerialiseHoleNode(items[0]) + ToXMLStringItems(items[1..])
  }

  function HoleToXMLString(hole: HoleValue): string
    requires HoleWellFormed(hole)
  {
    match hole
    case HoleString(s) => EscapeElementValue(s)
    case HoleXml(node) => SerialiseHoleNode(node)
    case HoleList(items) => ToXMLStringItems(items)
  }

  datatype HoleMode = HoleTag | HoleSpread | HoleAttr | HoleContent

  function HolePiece(hole: HoleValue, mode: HoleMode): string
    requires HoleWellFormed(hole)
  {
    match mode
    case HoleTag => HoleToString(hole)
    case HoleSpread => " " + HoleToString(hole)
    case HoleAttr => "\"" + EscapeAttributeValue(HoleToString(hole)) + "\""
    case HoleContent => HoleToXMLString(hole)
  }

  datatype Asm = AsmOk(text: string, next: nat, used: nat) | AsmFail

  function UseHole(s: string, i: nat, holes: seq<HoleValue>, h: nat, mode: HoleMode): Asm
    requires i <= |s|
    requires h <= |holes|
    requires HolesWellFormed(holes)
    requires (i < |s|) && (s[i] == '{')
    ensures var a := UseHole(s, i, holes, h, mode);
      a.AsmFail? || ((i < a.next <= |s|) && (h < a.used <= |holes|) && (a.used == h + 1))
  {
    if h == |holes| then AsmFail
    else
      match ScanBalanced(s, i + 1, 1)
      case None => AsmFail
      case Some(next) =>
        assert 0 <= h < |holes|;
        assert HoleWellFormed(holes[h]);
        AsmOk(HolePiece(holes[h], mode), next, h + 1)
  }

  function ConcatAsm(prefix: string, rest: Asm): Asm {
    if rest.AsmFail? then AsmFail
    else AsmOk(prefix + rest.text, rest.next, rest.used)
  }

  // The printed production XMLAttributes : XMLAttributeopt XMLAttributes
  // calls itself again when the attribute is absent, so it does not
  // terminate. This reads a sequence of XMLAttribute, and the spread
  // production XMLWhitespace { Expression } as an alternative that does
  // not continue. Whitespace that is not followed by a name or "{" is the
  // element's XMLWhitespaceopt and is left for the caller. The semantics
  // emit one space, the name, "=", and the value. Source whitespace around
  // "=" is not copied. The end tag is XMLTagName from the syntax. One
  // semantics paragraph names the second part XMLTagContent. The end tag
  // is a name or a hole, and it has no attributes.
  function AssembleAttributes(s: string, i: nat, holes: seq<HoleValue>, h: nat): Asm
    requires i <= |s|
    requires h <= |holes|
    requires HolesWellFormed(holes)
    ensures var a := AssembleAttributes(s, i, holes, h);
      a.AsmFail? || ((i <= a.next <= |s|) && (h <= a.used <= |holes|))
    decreases |s| - i
  {
    var j := ScanWsEnd(s, i);
    if j == i then AsmOk("", i, h)
    else if j == |s| then AsmOk("", i, h)
    else if s[j] == '{' then UseHole(s, j, holes, h, HoleSpread)
    else if NameStartChar(s[j]) then
      match ParseXmlName(s, j)
      case Fail => AsmFail
      case Ok(name, nameEnd) =>
        var eqAt := SkipS(s, nameEnd);
        if (eqAt == |s|) || (s[eqAt] != '=') then AsmFail
        else
          var valAt := SkipS(s, eqAt + 1);
          if valAt == |s| then AsmFail
          else if s[valAt] == '{' then
            var hole := UseHole(s, valAt, holes, h, HoleAttr);
            if hole.AsmFail? then AsmFail
            else
              assert hole.next > i;
              var rest := AssembleAttributes(s, hole.next, holes, hole.used);
              ConcatAsm(" " + name + "=", ConcatAsm(hole.text, rest))
          else if (s[valAt] == '"') || (s[valAt] == '\'') then
            match ScanQuoted(s, valAt + 1, s[valAt])
            case None => AsmFail
            case Some(next) =>
              assert next > i;
              var rest := AssembleAttributes(s, next, holes, h);
              ConcatAsm(" " + name + "=", ConcatAsm(s[valAt..next], rest))
          else AsmFail
    else AsmOk("", i, h)
  }

  function AssembleTagName(s: string, i: nat, holes: seq<HoleValue>, h: nat): Asm
    requires i <= |s|
    requires h <= |holes|
    requires HolesWellFormed(holes)
    ensures var a := AssembleTagName(s, i, holes, h);
      a.AsmFail? || ((i < a.next <= |s|) && (h <= a.used <= |holes|))
  {
    if (i < |s|) && (s[i] == '{') then UseHole(s, i, holes, h, HoleTag)
    else
      match ParseXmlName(s, i)
      case Fail => AsmFail
      case Ok(name, next) => AsmOk(name, next, h)
  }

  function AssembleTagContent(s: string, i: nat, holes: seq<HoleValue>, h: nat): Asm
    requires i <= |s|
    requires h <= |holes|
    requires HolesWellFormed(holes)
    ensures var a := AssembleTagContent(s, i, holes, h);
      a.AsmFail? || ((i < a.next <= |s|) && (h <= a.used <= |holes|))
  {
    var name := AssembleTagName(s, i, holes, h);
    if name.AsmFail? then AsmFail
    else
      var attrs := AssembleAttributes(s, name.next, holes, name.used);
      ConcatAsm(name.text, attrs)
  }

  function AssembleContent(s: string, i: nat, holes: seq<HoleValue>, h: nat): Asm
    requires i <= |s|
    requires h <= |holes|
    requires HolesWellFormed(holes)
    ensures var a := AssembleContent(s, i, holes, h);
      a.AsmFail? || ((i <= a.next <= |s|) && (h <= a.used <= |holes|))
    decreases |s| - i, 1
  {
    if i == |s| then AsmOk("", i, h)
    else if s[i] == '{' then
      var hole := UseHole(s, i, holes, h, HoleContent);
      if hole.AsmFail? then AsmFail
      else
        assert hole.next > i;
        ConcatAsm(hole.text, AssembleContent(s, hole.next, holes, hole.used))
    else if s[i] != '<' then
      if !TextChar(s[i]) then AsmFail
      else
        var j := ScanTextEnd(s, i);
        assert j > i;
        ConcatAsm(s[i..j], AssembleContent(s, j, holes, h))
    else if StartsWith(s, i, "</") then AsmOk("", i, h)
    else if MarkupPrefix(s, i) then
      match MarkupRaw(s, i)
      case Fail => AsmFail
      case Ok(raw, next) =>
        assert next > i;
        ConcatAsm(raw, AssembleContent(s, next, holes, h))
    else if (i + 1 < |s|) && ((s[i + 1] == '?') || (s[i + 1] == '!')) then AsmFail
    else
      var elem := AssembleElementAt(s, i, holes, h);
      if elem.AsmFail? then AsmFail
      else
        assert elem.next > i;
        ConcatAsm(elem.text, AssembleContent(s, elem.next, holes, elem.used))
  }

  function AssembleElementAt(s: string, i: nat, holes: seq<HoleValue>, h: nat): Asm
    requires i <= |s|
    requires h <= |holes|
    requires HolesWellFormed(holes)
    ensures var a := AssembleElementAt(s, i, holes, h);
      a.AsmFail? || ((i < a.next <= |s|) && (h <= a.used <= |holes|))
    decreases |s| - i, 0
  {
    if (i == |s|) || (s[i] != '<') then AsmFail
    else if StartsWith(s, i, "</") then AsmFail
    else if (i + 1 < |s|) && ((s[i + 1] == '?') || (s[i + 1] == '!')) then AsmFail
    else
      var tag := AssembleTagContent(s, i + 1, holes, h);
      if tag.AsmFail? then AsmFail
      else
        assert tag.next > i + 1;
        var k := ScanWsEnd(s, tag.next);
        if StartsWith(s, k, "/>") then
          AsmOk("<" + tag.text + "/>", k + 2, tag.used)
        else if (k < |s|) && (s[k] == '>') then
          assert k + 1 > i;
          var content := AssembleContent(s, k + 1, holes, tag.used);
          if content.AsmFail? then AsmFail
          else if !StartsWith(s, content.next, "</") then AsmFail
          else
            var endName := AssembleTagName(s, content.next + 2, holes, content.used);
            if endName.AsmFail? then AsmFail
            else
              var f := ScanWsEnd(s, endName.next);
              if (f < |s|) && (s[f] == '>') then
                AsmOk(
                  "<" + tag.text + ">" + content.text + "</" + endName.text + ">",
                  f + 1,
                  endName.used)
              else AsmFail
        else AsmFail
  }

  function FinishAsm(s: string, holes: seq<HoleValue>, a: Asm): Asm
    requires a.AsmOk? ==> a.used <= |holes|
  {
    if a.AsmFail? then AsmFail
    else if (a.next != |s|) || (a.used != |holes|) then AsmFail
    else a
  }

  function AssembleXml(s: string, holes: seq<HoleValue>): Asm
    requires HolesWellFormed(holes)
  {
    if |s| == 0 then AsmFail
    else if MarkupPrefix(s, 0) then
      match MarkupRaw(s, 0)
      case Fail => AsmFail
      case Ok(raw, next) =>
        if (next == |s|) && (|holes| == 0) then AsmOk(raw, next, 0)
        else AsmFail
    else FinishAsm(s, holes, AssembleElementAt(s, 0, holes, 0))
  }

  function AssembleXmlList(s: string, holes: seq<HoleValue>): Asm
    requires HolesWellFormed(holes)
  {
    if !StartsWith(s, 0, "<>") then AsmFail
    else
      var content := AssembleContent(s, 2, holes, 0);
      if content.AsmFail? then AsmFail
      else if !StartsWith(s, content.next, "</>") then AsmFail
      else if (content.next + 3 == |s|) && (content.used == |holes|) then
        AsmOk(content.text, |s|, content.used)
      else AsmFail
  }

  datatype InitialiserOutcome =
    | InitNode(node: XMLNode)
    | InitList(nodes: XMLList)
    | InitSyntaxError
    | InitTypeError
    | InitLexicalError

  // -------------------------------------------------------------------------
  // §11.1.4 XML initialiser and §11.1.5 XMLList initialiser
  //
  // The productions concatenate strings. The result is passed to the XML
  // or XMLList constructor with the context default-namespace string and
  // the caller’s XMLSettings. GetDefaultNamespace is not called. A grammar
  // failure, leftover source, or an unused hole does not call the
  // constructor. A constructor parse failure is ToXmlSyntaxError.
  // ToXmlTypeError is the mapping’s TypeError. An empty optional part is "".
  // The list production is "<>" content "</>".
  // -------------------------------------------------------------------------
  function XmlInitialiser(
    s: string,
    holes: seq<HoleValue>,
    defaultNamespace: Namespace,
    opts: XMLSettings
  ): InitialiserOutcome
    requires HolesWellFormed(holes)
    ensures XmlInitialiser(s, holes, defaultNamespace, opts).InitNode? ==>
      WellFormed(XmlInitialiser(s, holes, defaultNamespace, opts).node)
    ensures !XmlInitialiser(s, holes, defaultNamespace, opts).InitList?
  {
    var asm := AssembleXml(s, holes);
    if asm.AsmFail? then InitLexicalError
    else
      var r := E4XToXml.ToXMLFromString(asm.text, defaultNamespace.uri, opts);
      if r.ToXmlNode? then InitNode(r.node)
      else if r.ToXmlSyntaxError? then InitSyntaxError
      else InitTypeError
  }

  function XmlListInitialiser(
    s: string,
    holes: seq<HoleValue>,
    defaultNamespace: Namespace,
    opts: XMLSettings
  ): InitialiserOutcome
    requires HolesWellFormed(holes)
    ensures XmlListInitialiser(s, holes, defaultNamespace, opts).InitList? ==>
      WellFormedList(XmlListInitialiser(s, holes, defaultNamespace, opts).nodes)
    ensures !XmlListInitialiser(s, holes, defaultNamespace, opts).InitNode?
  {
    var asm := AssembleXmlList(s, holes);
    if asm.AsmFail? then InitLexicalError
    else
      var r := E4XToXml.ToXMLListFromString(asm.text, defaultNamespace.uri, opts);
      if r.ToXmlList? then InitList(r.nodes)
      else if r.ToXmlListSyntaxError? then InitSyntaxError
      else InitTypeError
  }
}
