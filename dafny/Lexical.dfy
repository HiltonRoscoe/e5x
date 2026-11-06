// Lexical.dfy — ECMA-357 2nd Edition (December 2005) §8–§8.3.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// The ECMA-262 IdentifierName and ReservedWord lexer, and the punctuator
// table this edition does not add, are not transcribed.
//
// §8.3 XMLName is the XML 1.0 Fifth Edition Name already defined in
// XmlNames.dfy. UnicodeLetter and UnicodeDigit are not a new table.
// NameStartChar and NameChar are those productions. Colon stays in Name.
//
// The interior of a hole is not an ECMAScript parser. Braces are counted
// and a backslash is not an escape. A quote inside a hole does not end
// the hole and does not protect a brace.

module E4XLexical {

  import opened E4XTypes
  import opened E4XXmlNames
  import opened E4XXmlParse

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
}
