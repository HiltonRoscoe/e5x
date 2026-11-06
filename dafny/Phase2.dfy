// Phase2.dfy — ECMA-357 2nd Edition (December 2005) §8, §11.1.1–§11.1.5,
// §11.2.3, §11.2.4, §12.1, §12.2, and §12.3.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// Not in this module:
//
//   The ECMA-262 IdentifierName and ReservedWord lexer, the punctuator
//   table this edition does not add, ToString of Boolean, Number, and
//   ordinary Object, GetDefaultNamespace's scope walk (§12.1.1),
//   CallMethod (§11.2.2), property access that needs a scope chain
//   (§11.2.1), break, continue, labels, completion records, DontEnum,
//   and prototypes. A string namespace argument of a qualified
//   identifier stays residue. It is not passed to GetDefaultNamespace.
//
// §8.3 XMLName is the XML 1.0 Fifth Edition Name already defined in
// XmlNames.dfy. UnicodeLetter and UnicodeDigit are not a new table.
// NameStartChar and NameChar are those productions. Colon stays in Name.
//
// The interior of a hole is not an ECMAScript parser. Braces are counted
// and a backslash is not an escape. A quote inside a hole does not end
// the hole and does not protect a brace.

module E4XPhase2 {

  import opened E4XTypes
  import opened E4XSettings
  import opened E4XXmlNames
  import opened E4XXmlParse
  import E4XToXml
  import opened E4XNames
  import opened E4XSerialise
  import opened E4XInternal
  import opened E4XConvert

  const Digits: seq<char> := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

  function DigitChar(d: nat): char
    requires d < 10
    ensures DigitChar(d) == Digits[d]
  {
    Digits[d]
  }

  function NatToDigits(n: nat): string
    ensures n < 10 ==> NatToDigits(n) == [DigitChar(n)]
    ensures |NatToDigits(n)| >= 1
    decreases n
  {
    if n < 10 then [DigitChar(n)]
    else NatToDigits(n / 10) + [DigitChar(n % 10)]
  }

  lemma NatToDigitsZero()
    ensures NatToDigits(0) == "0"
  {
    assert DigitChar(0) == '0';
  }

  // -------------------------------------------------------------------------
  // §8.1 Context keywords
  //
  // Identifier is IdentifierName, excluding ReservedWord and
  // ContextKeyword, or a ContextKeyword. The three words stay identifiers.
  // IdentifierName and ReservedWord are the ECMA-262 lexer and are not
  // transcribed.
  // -------------------------------------------------------------------------
  datatype ContextKeyword = KwEach | KwXml | KwNamespace

  function ContextKeywordSpelling(k: ContextKeyword): string
    ensures IsContextKeyword(ContextKeywordSpelling(k))
  {
    match k
    case KwEach => "each"
    case KwXml => "xml"
    case KwNamespace => "namespace"
  }

  predicate IsContextKeyword(s: string) {
    (s == "each") || ((s == "xml") || (s == "namespace"))
  }

  predicate ContextKeywordIsIdentifier(k: ContextKeyword)
    ensures ContextKeywordIsIdentifier(k)
  {
    IsContextKeyword(ContextKeywordSpelling(k))
  }

  // -------------------------------------------------------------------------
  // §8.2 Punctuators
  //
  // The three tokens added to Punctuator. The ECMA-262 punctuator table is
  // not rebuilt. Longest match: ".." before a single ".", "::" as two
  // characters, "@" as one character.
  // -------------------------------------------------------------------------
  datatype E4XPunctuator = PDotDot | PAt | PColonColon

  datatype PunctMatch = PunctSome(punct: E4XPunctuator, next: nat) | PunctNone(next: nat)

  function MatchE4XPunctuator(s: string, i: nat): PunctMatch
    requires i <= |s|
    ensures var r := MatchE4XPunctuator(s, i);
      i <= r.next <= |s| && (r.PunctNone? || (i < r.next <= i + 2))
    ensures (i + 2 <= |s|) && (s[i..i + 2] == "..") ==>
      MatchE4XPunctuator(s, i) == PunctSome(PDotDot, i + 2)
  {
    if (i + 2 <= |s|) && (s[i..i + 2] == "..") then PunctSome(PDotDot, i + 2)
    else if (i + 2 <= |s|) && (s[i..i + 2] == "::") then PunctSome(PColonColon, i + 2)
    else if (i < |s|) && (s[i] == '@') then PunctSome(PAt, i + 1)
    else PunctNone(i)
  }

  // -------------------------------------------------------------------------
  // §8.3 XML initialiser input elements
  //
  // InputElementXMLTag is XMLTagCharacters, XMLTagPunctuator,
  // XMLAttributeValue, XMLWhitespace, or "{".
  // InputElementXMLContent is XMLMarkup, XMLText, "{", "<" whose lookahead
  // is not "?" or "!", or "</".
  // XMLMarkup is a comment, a CDATA section, or a processing instruction.
  // The raw slice keeps the delimiters. ParseComment, ParseCData, and
  // ParsePI supply the end index. ParsePI rejects an xml target, so that
  // form fails here. The lexical production would accept the characters
  // and the constructor would reject them.
  // "{" inside an attribute value, a comment, CDATA, or a PI is literal.
  // Elsewhere a balanced "{...}" is a hole. "&#x7B;" and "&#x7D;" are
  // ordinary character data and are left for the constructor.
  // -------------------------------------------------------------------------
  predicate TextChar(c: char) {
    (c != '{') && ((c != '<') && Char(c))
  }

  predicate TagChar(c: char) {
    Char(c) && (c != '=') && (c != '>') && (c != '{') &&
    (c != '\'') && (c != '"') && (c != '/') && !IsS(c)
  }

  predicate XmlName(s: string) {
    Name(s)
  }

  predicate MarkupPrefix(s: string, i: nat)
    requires i <= |s|
  {
    StartsWith(s, i, "<!--") ||
    (StartsWith(s, i, "<![CDATA[") || StartsWith(s, i, "<?"))
  }

  function ScanTextEnd(s: string, i: nat): nat
    requires i <= |s|
    ensures i <= ScanTextEnd(s, i) <= |s|
    ensures (i < |s|) && TextChar(s[i]) ==> ScanTextEnd(s, i) > i
    decreases |s| - i
  {
    if (i < |s|) && TextChar(s[i]) then ScanTextEnd(s, i + 1) else i
  }

  function ScanTagEnd(s: string, i: nat): nat
    requires i <= |s|
    ensures i <= ScanTagEnd(s, i) <= |s|
    ensures (i < |s|) && TagChar(s[i]) ==> ScanTagEnd(s, i) > i
    decreases |s| - i
  {
    if (i < |s|) && TagChar(s[i]) then ScanTagEnd(s, i + 1) else i
  }

  function ScanWsEnd(s: string, i: nat): nat
    requires i <= |s|
    ensures i <= ScanWsEnd(s, i) <= |s|
    ensures (i < |s|) && IsS(s[i]) ==> ScanWsEnd(s, i) > i
    decreases |s| - i
  {
    if (i < |s|) && IsS(s[i]) then ScanWsEnd(s, i + 1) else i
  }

  function ScanQuoted(s: string, i: nat, quote: char): Option<nat>
    requires i <= |s|
    ensures ScanQuoted(s, i, quote).Some? ==>
      i < ScanQuoted(s, i, quote).value <= |s|
    decreases |s| - i
  {
    if i == |s| then None
    else if s[i] == quote then Some(i + 1)
    else if Char(s[i]) then ScanQuoted(s, i + 1, quote)
    else None
  }

  // depth 1 is the hole opened by the "{" already consumed. A quote is
  // an ordinary character. "\}" closes at "}" because "\" is not an escape.
  function ScanBalanced(s: string, i: nat, depth: nat): Option<nat>
    requires i <= |s|
    ensures ScanBalanced(s, i, depth).Some? ==>
      i < ScanBalanced(s, i, depth).value <= |s|
    decreases |s| - i
  {
    if i == |s| then None
    else if s[i] == '{' then ScanBalanced(s, i + 1, depth + 1)
    else if (s[i] == '}') && (depth == 1) then Some(i + 1)
    else if (s[i] == '}') && (depth > 1) then ScanBalanced(s, i + 1, depth - 1)
    else if s[i] == '}' then None
    else ScanBalanced(s, i + 1, depth)
  }

  function BalancedHoleEnd(s: string, i: nat): Option<nat>
    requires i <= |s|
    ensures BalancedHoleEnd(s, i).Some? ==>
      i < BalancedHoleEnd(s, i).value <= |s|
  {
    if (i < |s|) && (s[i] == '{') then ScanBalanced(s, i + 1, 1)
    else None
  }

  function MarkupRaw(s: string, i: nat): Parsed<string>
    requires i <= |s|
    ensures MarkupRaw(s, i).Ok? ==> i < MarkupRaw(s, i).next <= |s|
  {
    if StartsWith(s, i, "<!--") then
      var c := ParseComment(s, i);
      if c.Ok? then
        assert i < c.next <= |s|;
        Ok(s[i..c.next], c.next)
      else Fail
    else if StartsWith(s, i, "<![CDATA[") then
      var c := ParseCData(s, i);
      if c.Ok? then
        assert i < c.next <= |s|;
        Ok(s[i..c.next], c.next)
      else Fail
    else if StartsWith(s, i, "<?") then
      var c := ParsePI(s, i);
      if c.Ok? then
        assert i < c.next <= |s|;
        Ok(s[i..c.next], c.next)
      else Fail
    else Fail
  }

  datatype TagPunct = TagEq | TagGt | TagSlashGt

  datatype TagElement =
    | TeChars(text: string, next: nat)
    | TePunct(punct: TagPunct, next: nat)
    | TeAttr(text: string, next: nat)
    | TeWs(text: string, next: nat)
    | TeBrace(next: nat)
    | TeNone(next: nat)

  function ReadTagElement(s: string, i: nat): TagElement
    requires i <= |s|
    ensures var r := ReadTagElement(s, i);
      i <= r.next <= |s| && (r.TeNone? || i < r.next)
  {
    if StartsWith(s, i, "/>") then TePunct(TagSlashGt, i + 2)
    else if (i < |s|) && (s[i] == '=') then TePunct(TagEq, i + 1)
    else if (i < |s|) && (s[i] == '>') then TePunct(TagGt, i + 1)
    else if (i < |s|) && (s[i] == '{') then TeBrace(i + 1)
    else if (i < |s|) && ((s[i] == '"') || (s[i] == '\'')) then
      match ScanQuoted(s, i + 1, s[i])
      case None => TeNone(i)
      case Some(next) =>
        assert i < next <= |s|;
        TeAttr(s[i..next], next)
    else if (i < |s|) && IsS(s[i]) then
      var next := ScanWsEnd(s, i);
      assert i < next <= |s|;
      TeWs(s[i..next], next)
    else if (i < |s|) && TagChar(s[i]) then
      var next := ScanTagEnd(s, i);
      assert i < next <= |s|;
      TeChars(s[i..next], next)
    else TeNone(i)
  }

  datatype ContentElement =
    | CeMarkup(text: string, next: nat)
    | CeText(text: string, next: nat)
    | CeBrace(next: nat)
    | CeLt(next: nat)
    | CeEnd(next: nat)
    | CeNone(next: nat)

  function ReadContentElement(s: string, i: nat): ContentElement
    requires i <= |s|
    ensures var r := ReadContentElement(s, i);
      i <= r.next <= |s| && (r.CeNone? || i < r.next)
  {
    if i == |s| then CeNone(i)
    else if MarkupPrefix(s, i) then
      match MarkupRaw(s, i)
      case Fail => CeNone(i)
      case Ok(raw, next) => CeMarkup(raw, next)
    else if StartsWith(s, i, "</") then CeEnd(i + 2)
    else if (s[i] == '<') &&
             ((i + 1 == |s|) || ((s[i + 1] != '?') && (s[i + 1] != '!'))) then
      CeLt(i + 1)
    else if s[i] == '{' then CeBrace(i + 1)
    else if TextChar(s[i]) then
      var next := ScanTextEnd(s, i);
      assert i < next <= |s|;
      CeText(s[i..next], next)
    else CeNone(i)
  }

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

  function ToXMLStringItems(items: XMLList): string
    requires WellFormedList(items)
    decreases |items|
  {
    if |items| == 0 then ""
    else
      WellFormedListDrop(items);
      assert WellFormed(items[0]);
      ToXMLString(items[0]) + ToXMLStringItems(items[1..])
  }

  function HoleToXMLString(hole: HoleValue): string
    requires HoleWellFormed(hole)
  {
    match hole
    case HoleString(s) => EscapeElementValue(s)
    case HoleXml(node) => ToXMLString(node)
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
  // §12.1 default xml namespace = Expression
  //
  // The expression is already a string s. Step 3 is new Namespace("", s),
  // which is NamespaceTwo(Some(""), s). A non-empty uri fails IsXmlName("")
  // and stores prefix None. An empty uri stores Namespace("", Some("")).
  // Step 5 replaces [[DefaultNamespace]] on this context record. The scope
  // chain is not searched. The initial context is no namespace,
  // NamespaceZero(). The initialiser passes that uri string to
  // ToXMLFromString and ToXMLListFromString. A quote in the uri is not escaped.
  // -------------------------------------------------------------------------
  lemma EmptyPrefixDefined(s: string)
    ensures NamespaceTwoDefined(Some(""), s)
  {
  }

  // The context record’s modeled field is [[DefaultNamespace]]. A one-field
  // wrapper is erased by the JavaScript backend, so the value is the Namespace.
  function InitialXmlContext(): Namespace
    ensures InitialXmlContext() == NamespaceZero()
  {
    NamespaceZero()
  }

  function DefaultXmlNamespace(current: Namespace, s: string): Namespace
    ensures DefaultXmlNamespace(current, s) == NamespaceTwo(Some(""), s)
    ensures s == "" ==>
      DefaultXmlNamespace(current, s) == Namespace("", Some(""))
    ensures s != "" ==>
      DefaultXmlNamespace(current, s) == Namespace(s, None)
  {
    EmptyPrefixDefined(s);
    // Step 5 replaces the previous namespace. The previous uri is not read.
    assert |current.uri| >= 0;
    NamespaceTwo(Some(""), s)
  }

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

  // -------------------------------------------------------------------------
  // §11.1.1 Attribute identifiers
  //
  // The operands are already evaluated. @ PropertySelector calls
  // ToAttributeName on the selector’s character string. The wildcard’s
  // characters are "*", so @* is ToAttributeName("*"), which is
  // QName(Some(""), "*"). @ QualifiedIdentifier calls ToAttributeName on
  // the QName and returns that QName, including a non-empty uri. It does
  // not call ToAttributeName on the local name. @ [ Expression ] calls
  // ToAttributeName on the value.
  // -------------------------------------------------------------------------
  function AttributeFromSelector(name: string): QName
    ensures AttributeFromSelector(name) == ToAttributeName(name)
  {
    ToAttributeName(name)
  }

  function AttributeFromQualified(q: QName): QName
    ensures AttributeFromQualified(q) == q
  {
    var r := ToAttributeNameDispatch(QNameName(q));
    assert r == AttrValue(q);
    r.name
  }

  function AttributeFromExpression(v: NameInput): AttrNameOutcome
    requires NameInputWellFormed(v)
    ensures AttributeFromExpression(v) == ToAttributeNameDispatch(v)
  {
    ToAttributeNameDispatch(v)
  }

  // -------------------------------------------------------------------------
  // §11.1.2 Qualified identifiers
  //
  // The first selector is already evaluated. anyname sets the namespace to
  // null before new QName, which is QnNull, not GetDefaultNamespace. A
  // Namespace uses QnNamespace. A QName whose uri is not null uses
  // new Namespace of that QName (§13.2.2 step 3.b) and then QnNamespace.
  // A QName with a null uri would call ToString in the Namespace
  // constructor and is residue. A raw string is residue. The second
  // selector’s character string, or the bracket expression when that value
  // is already a string, is the local name. A non-string bracket value
  // needs ToString and is not accepted here.
  // -------------------------------------------------------------------------
  datatype QualNs =
    | QualAnyName
    | QualNamespace(ns: Namespace)
    | QualQName(q: QName)
    | QualResidue

  datatype QualOutcome =
    | QualValue(q: QName)
    | QualUnresolved

  function QualifiedIdentifier(ns: QualNs, localName: string): QualOutcome
    ensures ns.QualAnyName? ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(None, localName))
    ensures ns.QualNamespace? ==>
      QualifiedIdentifier(ns, localName) ==
        QualValue(QName(Some(ns.ns.uri), localName))
    ensures (ns.QualQName? && ns.q.uri.Some?) ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(ns.q.uri, localName))
    ensures (ns.QualQName? && ns.q.uri.None?) ==>
      QualifiedIdentifier(ns, localName).QualUnresolved?
    ensures ns.QualResidue? ==> QualifiedIdentifier(ns, localName).QualUnresolved?
  {
    match ns
    case QualAnyName => QualValue(QNameConstruct(localName, QnNull))
    case QualNamespace(n) => QualValue(QNameConstruct(localName, QnNamespace(n)))
    case QualQName(q) =>
      if q.uri.None? then QualUnresolved
      else QualValue(QNameConstruct(localName, QnNamespace(NamespaceFromQName(q))))
    case QualResidue => QualUnresolved
  }

  // -------------------------------------------------------------------------
  // §11.1.3 Wildcard identifier
  //
  // Step 1 returns anyname.
  // -------------------------------------------------------------------------
  function WildcardIdentifier(): NameInput
    ensures WildcardIdentifier() == anyname()
  {
    anyname()
  }

  // -------------------------------------------------------------------------
  // §11.2.3 XML descendant accessor
  //
  // The base is XML or XMLList. Any other type throws before the name is
  // read. [[Descendants]] step 1 is ToXMLName(P). The identifier production
  // passes the character string. "*" is QName(None, "*"), which is
  // ChildQuery("*", None). "@..." is an attribute name. A canonical integer
  // is TypeError. Any other string is XmlNameResidue and the walk is not
  // called. A PropertyIdentifier uses ToXMLName on that value.
  // XmlNameQName(q) is ChildQuery(q.localName, q.uri). XmlNameAttribute(name)
  // is AttrQuery(name.localName, name.uri). uri None matches any namespace.
  // ToAttributeName("*") is QName(Some(""), "*"), so @* matches attributes
  // whose uri is Some("") and does not match a null uri. attributes() stays
  // AttrQuery("*", None). ListDescendants queries element items only and
  // does not append the items themselves. The existing walk is called.
  // -------------------------------------------------------------------------
  datatype DescBase =
    | DescXml(node: XMLNode)
    | DescList(items: XMLList)
    | DescOther

  predicate DescWellFormed(base: DescBase) {
    if base.DescXml? then WellFormed(base.node)
    else if base.DescList? then WellFormedList(base.items)
    else true
  }

  datatype DescKeyResult =
    | DescKeyOk(key: XMLPropertyKey)
    | DescKeyTypeError
    | DescKeyResidue

  datatype DescOutcome =
    | DescNodes(items: XMLList)
    | DescTypeError
    | DescResidue

  function KeyFromName(o: XmlNameOutcome): DescKeyResult
    ensures o.XmlNameQName? ==>
      KeyFromName(o) == DescKeyOk(ChildQuery(o.q.localName, o.q.uri))
    ensures o.XmlNameAttribute? ==>
      KeyFromName(o) == DescKeyOk(AttrQuery(o.name.localName, o.name.uri))
    ensures o.XmlNameTypeError? ==> KeyFromName(o).DescKeyTypeError?
    ensures o.XmlNameResidue? ==> KeyFromName(o).DescKeyResidue?
    ensures KeyFromName(o).DescKeyOk? ==>
      (KeyFromName(o).key.ChildQuery? || KeyFromName(o).key.AttrQuery?)
  {
    match o
    case XmlNameTypeError => DescKeyTypeError
    case XmlNameResidue => DescKeyResidue
    case XmlNameQName(q) => DescKeyOk(ChildQuery(q.localName, q.uri))
    case XmlNameAttribute(name) => DescKeyOk(AttrQuery(name.localName, name.uri))
  }

  function QueryDescendants(base: DescBase, key: XMLPropertyKey): XMLList
    requires DescWellFormed(base)
    requires !base.DescOther?
    requires key.ChildQuery? || key.AttrQuery?
    ensures WellFormedList(QueryDescendants(base, key))
  {
    if base.DescXml? then Descendants(base.node, key)
    else ListDescendants(base.items, key)
  }

  function ApplyDesc(base: DescBase, resolved: DescKeyResult): DescOutcome
    requires DescWellFormed(base)
    requires !base.DescOther?
    requires resolved.DescKeyOk? ==>
      (resolved.key.ChildQuery? || resolved.key.AttrQuery?)
    ensures ApplyDesc(base, resolved).DescNodes? ==>
      WellFormedList(ApplyDesc(base, resolved).items)
  {
    match resolved
    case DescKeyTypeError => DescTypeError
    case DescKeyResidue => DescResidue
    case DescKeyOk(key) => DescNodes(QueryDescendants(base, key))
  }

  function DescendantsByIdent(base: DescBase, ident: string): DescOutcome
    requires DescWellFormed(base)
    ensures base.DescOther? ==> DescendantsByIdent(base, ident).DescTypeError?
    ensures DescendantsByIdent(base, ident).DescNodes? ==>
      WellFormedList(DescendantsByIdent(base, ident).items)
  {
    if base.DescOther? then DescTypeError
    else ApplyDesc(base, KeyFromName(ToXMLNameString(ident)))
  }

  function DescendantsByProperty(base: DescBase, v: NameInput): DescOutcome
    requires DescWellFormed(base)
    requires NameInputWellFormed(v)
    ensures base.DescOther? ==> DescendantsByProperty(base, v).DescTypeError?
    ensures DescendantsByProperty(base, v).DescNodes? ==>
      WellFormedList(DescendantsByProperty(base, v).items)
  {
    if base.DescOther? then DescTypeError
    else ApplyDesc(base, KeyFromName(ToXMLName(v)))
  }

  // -------------------------------------------------------------------------
  // §11.2.4 XML filtering predicate
  //
  // Steps 6.a–6.d push the item, evaluate an ECMAScript expression under
  // with, and convert the result with ToBoolean. The scope chain and with
  // are not modeled. The predicate is a closed set of tests: always, never,
  // node kind, and an element local name. For XML, ToXMLList is the
  // one-item list from §10.4. Targets are not stored. Each match is
  // [[Append]] in list order. Any other base type throws.
  // -------------------------------------------------------------------------
  datatype FilterTest =
    | FilterTrue
    | FilterFalse
    | FilterKind(k: NodeKind)
    | FilterLocalName(localName: string)

  datatype FilterBase =
    | FilterXml(node: XMLNode)
    | FilterList(items: XMLList)
    | FilterOther

  predicate FilterWellFormed(base: FilterBase) {
    if base.FilterXml? then WellFormed(base.node)
    else if base.FilterList? then WellFormedList(base.items)
    else true
  }

  datatype FilterOutcome =
    | FilterNodes(items: XMLList)
    | FilterTypeError

  predicate ElementNamed(node: XMLNode, localName: string) {
    if node.kind != Element then false
    else if node.name.None? then false
    else node.name.value.localName == localName
  }

  predicate Holds(test: FilterTest, node: XMLNode) {
    match test
    case FilterTrue => true
    case FilterFalse => false
    case FilterKind(k) => node.kind == k
    case FilterLocalName(localName) => ElementNamed(node, localName)
  }

  function FilterItems(items: XMLList, test: FilterTest): XMLList
    requires WellFormedList(items)
    ensures WellFormedList(FilterItems(items, test))
    decreases |items|
  {
    if |items| == 0 then []
    else
      WellFormedListDrop(items);
      assert WellFormed(items[0]);
      assert WellFormedList([items[0]]);
      var rest := FilterItems(items[1..], test);
      if Holds(test, items[0]) then
        ConcatWellFormed([items[0]], rest);
        [items[0]] + rest
      else rest
  }

  function FilterAccessor(base: FilterBase, test: FilterTest): FilterOutcome
    requires FilterWellFormed(base)
    ensures FilterAccessor(base, test).FilterNodes? ==>
      WellFormedList(FilterAccessor(base, test).items)
  {
    if base.FilterOther? then FilterTypeError
    else if base.FilterXml? then
      var listed := ToXMLListDispatch(ToXmlListXml(base.node));
      assert listed == ToXmlListValue([base.node]);
      FilterNodes(FilterItems(listed.items, test))
    else
      var listed := ToXMLListDispatch(ToXmlListItems(base.items));
      assert listed == ToXmlListValue(base.items);
      FilterNodes(FilterItems(listed.items, test))
  }

  // -------------------------------------------------------------------------
  // §12.2 for-in and §12.3 for-each-in
  //
  // The domain is XML or XMLList. Any other value would call ToObject and
  // throws here. XML becomes ToXMLList of that value, a one-item list, so
  // for-in yields the numeric name "0" and for-each yields the node. The
  // node’s children are not enumerated. An XMLList yields "0" .. "|list|-1"
  // in order, with no leading zeros, and "0" when the index is zero, or the
  // nodes in that order. DontEnum, prototypes, break, continue, labels, and
  // completion records are not modeled. The two productions of each
  // statement yield the same sequence. The var form evaluates its variable
  // first. That evaluation does not change the sequence.
  // -------------------------------------------------------------------------
  datatype EnumBase =
    | EnumXml(node: XMLNode)
    | EnumList(items: XMLList)
    | EnumOther

  predicate EnumWellFormed(base: EnumBase) {
    if base.EnumXml? then WellFormed(base.node)
    else if base.EnumList? then WellFormedList(base.items)
    else true
  }

  datatype EnumOutcome =
    | EnumNames(names: seq<string>)
    | EnumValues(items: XMLList)
    | EnumTypeError

  function NumericNames(n: nat): seq<string>
    ensures |NumericNames(n)| == n
    decreases n
  {
    if n == 0 then []
    else NumericNames(n - 1) + [NatToDigits(n - 1)]
  }

  lemma NumericNamesOne()
    ensures NumericNames(1) == ["0"]
  {
    NatToDigitsZero();
  }

  function ForIn(base: EnumBase): EnumOutcome
    requires EnumWellFormed(base)
    ensures base.EnumOther? ==> ForIn(base).EnumTypeError?
    ensures base.EnumXml? ==> ForIn(base) == EnumNames(["0"])
    ensures base.EnumList? ==> ForIn(base) == EnumNames(NumericNames(|base.items|))
    ensures !ForIn(base).EnumValues?
  {
    match base
    case EnumOther => EnumTypeError
    case EnumXml(node) =>
      NumericNamesOne();
      var listed := ToXMLListDispatch(ToXmlListXml(node));
      assert listed == ToXmlListValue([node]);
      EnumNames(NumericNames(|listed.items|))
    case EnumList(items) =>
      var listed := ToXMLListDispatch(ToXmlListItems(items));
      assert listed == ToXmlListValue(items);
      EnumNames(NumericNames(|items|))
  }

  function ForEach(base: EnumBase): EnumOutcome
    requires EnumWellFormed(base)
    ensures base.EnumOther? ==> ForEach(base).EnumTypeError?
    ensures base.EnumXml? ==> ForEach(base) == EnumValues([base.node])
    ensures base.EnumList? ==> ForEach(base) == EnumValues(base.items)
    ensures !ForEach(base).EnumNames?
  {
    match base
    case EnumOther => EnumTypeError
    case EnumXml(node) =>
      var listed := ToXMLListDispatch(ToXmlListXml(node));
      assert listed == ToXmlListValue([node]);
      EnumValues(listed.items)
    case EnumList(items) =>
      var listed := ToXMLListDispatch(ToXmlListItems(items));
      assert listed == ToXmlListValue(items);
      EnumValues(items)
  }

}
