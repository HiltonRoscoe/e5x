// XmlParse.dfy — fragment parser for ECMA-357 §10.3.1 step 3 and §10.4.1 step 3.
//
// The string is one element. Line breaks are normalized first
// (XML 1.0 Fifth Edition §2.11). The grammar is the element fragment:
// elements, attributes, comments, processing instructions, CDATA,
// character references, and the five predefined entities. A document type
// declaration, an undeclared entity, or any other unrecognised markup
// fails the parse. That failure is the SyntaxError outcome of §10.3.1.
//
// Namespaces in XML 1.0 Third Edition: QName, default-namespace scope,
// prefixed declarations must not be empty, and the reserved xml / xmlns
// bindings. Attribute values use the CDATA normalization in XML 1.0 §3.3.3
// because this fragment reads no DTD.
//
// Sources:
//   references/Extensible Markup Language (XML) 1.0 (Fifth Edition).xml
//   references/xml-names-10-3e.xml
//   references/ECMA-357_2nd_edition_december_2005.pdf §10.3.1, §10.4.1

module E4XXmlParse {

  import opened E4XTypes
  import opened E4XInfoset
  import opened E4XXmlNames

  const XmlNs: string := "http://www.w3.org/XML/1998/namespace"
  const XmlnsNs: string := "http://www.w3.org/2000/xmlns/"

  datatype Parsed<T> = Ok(value: T, next: nat) | Fail

  datatype ParseOutcome = Parsed(element: InfoItem) | SyntaxError

  datatype QParts = QParts(raw: string, namePrefix: Option<string>, local: string)

  datatype RawAttr =
    | NsDecl(nsPrefix: Option<string>, nsUri: string)
    | PlainAttr(parts: QParts, attrValue: string)

  datatype ResolvedName = ResolvedName(
    namespaceName: Option<string>,
    namePrefix: Option<string>,
    local: string)

  predicate IsS(c: char) {
    c == ' ' || c == '\t' || c == '\n' || c == '\r'
  }

  predicate StartsWith(s: string, i: nat, lit: string)
    requires i <= |s|
  {
    i + |lit| <= |s| && s[i..i + |lit|] == lit
  }

  predicate IsCharCode(n: nat) {
    n == 0x9 || n == 0xA || n == 0xD ||
    (0x20 <= n <= 0xD7FF) ||
    (0xE000 <= n <= 0xFFFD) ||
    (0x10000 <= n <= 0x10FFFF)
  }

  function CodeChar(n: nat): char
    requires IsCharCode(n)
  {
    n as char
  }

  predicate IsXmlTarget(target: string) {
    |target| == 3 &&
    (target[0] == 'x' || target[0] == 'X') &&
    (target[1] == 'm' || target[1] == 'M') &&
    (target[2] == 'l' || target[2] == 'L')
  }

  // §2.11. CRLF and a lone CR become LF before parsing.
  function NormalizeLines(s: string): string
    decreases |s|
  {
    if |s| == 0 then ""
    else if |s| >= 2 && s[0] == '\r' && s[1] == '\n' then
      "\n" + NormalizeLines(s[2..])
    else if s[0] == '\r' then
      "\n" + NormalizeLines(s[1..])
    else
      [s[0]] + NormalizeLines(s[1..])
  }

  function SkipS(s: string, i: nat): nat
    requires i <= |s|
    ensures i <= SkipS(s, i) <= |s|
    decreases |s| - i
  {
    if i < |s| && IsS(s[i]) then SkipS(s, i + 1) else i
  }

  function ParseNCNameFrom(s: string, i: nat, acc: string): (string, nat)
    requires i <= |s|
    ensures var r := ParseNCNameFrom(s, i, acc); i <= r.1 <= |s|
    decreases |s| - i
  {
    if i < |s| && NCNameChar(s[i]) then ParseNCNameFrom(s, i + 1, acc + [s[i]])
    else (acc, i)
  }

  function ParseNCName(s: string, i: nat): Parsed<string>
    requires i <= |s|
    ensures ParseNCName(s, i).Ok? ==> i < ParseNCName(s, i).next <= |s|
    decreases |s| - i
  {
    if i < |s| && NCNameStart(s[i]) then
      var rest := ParseNCNameFrom(s, i + 1, [s[i]]);
      Ok(rest.0, rest.1)
    else Fail
  }

  function ParseNameFrom(s: string, i: nat, acc: string): (string, nat)
    requires i <= |s|
    ensures var r := ParseNameFrom(s, i, acc); i <= r.1 <= |s|
    decreases |s| - i
  {
    if i < |s| && NameChar(s[i]) then ParseNameFrom(s, i + 1, acc + [s[i]])
    else (acc, i)
  }

  function ParseXmlName(s: string, i: nat): Parsed<string>
    requires i <= |s|
    ensures ParseXmlName(s, i).Ok? ==> i < ParseXmlName(s, i).next <= |s|
  {
    if i < |s| && NameStartChar(s[i]) then
      var rest := ParseNameFrom(s, i + 1, [s[i]]);
      Ok(rest.0, rest.1)
    else Fail
  }

  function ParseQName(s: string, i: nat): Parsed<QParts>
    requires i <= |s|
    ensures ParseQName(s, i).Ok? ==> i < ParseQName(s, i).next <= |s|
  {
    match ParseNCName(s, i)
    case Fail => Fail
    case Ok(first, j) =>
      if j < |s| && s[j] == ':' then
        match ParseNCName(s, j + 1)
        case Fail => Fail
        case Ok(second, k) =>
          Ok(QParts(first + ":" + second, Some(first), second), k)
      else
        Ok(QParts(first, None, first), j)
  }

  predicate HexDigit(c: char) {
    ('0' <= c <= '9') || ('a' <= c <= 'f') || ('A' <= c <= 'F')
  }

  function HexVal(c: char): nat
    requires HexDigit(c)
  {
    if '0' <= c <= '9' then (c as int - '0' as int) as nat
    else if 'a' <= c <= 'f' then (c as int - 'a' as int + 10) as nat
    else (c as int - 'A' as int + 10) as nat
  }

  function ParseDigits(s: string, i: nat, acc: nat, hex: bool, any: bool): Parsed<nat>
    requires i <= |s|
    ensures ParseDigits(s, i, acc, hex, any).Ok? ==>
      i <= ParseDigits(s, i, acc, hex, any).next <= |s|
    decreases |s| - i
  {
    if i < |s| && (if hex then HexDigit(s[i]) else '0' <= s[i] <= '9') then
      var d := if hex then HexVal(s[i]) else (s[i] as int - '0' as int) as nat;
      var base := if hex then 16 else 10;
      ParseDigits(s, i + 1, acc * base + d, hex, true)
    else if any then Ok(acc, i)
    else Fail
  }

  function ParseCharRef(s: string, i: nat): Parsed<char>
    requires i <= |s|
    ensures ParseCharRef(s, i).Ok? ==> i < ParseCharRef(s, i).next <= |s|
  {
    if !StartsWith(s, i, "&#") then Fail
    else if i + 2 < |s| && s[i + 2] == 'x' then
      match ParseDigits(s, i + 3, 0, true, false)
      case Fail => Fail
      case Ok(n, j) =>
        if j < |s| && s[j] == ';' && IsCharCode(n) then Ok(CodeChar(n), j + 1)
        else Fail
    else
      match ParseDigits(s, i + 2, 0, false, false)
      case Fail => Fail
      case Ok(n, j) =>
        if j < |s| && s[j] == ';' && IsCharCode(n) then Ok(CodeChar(n), j + 1)
        else Fail
  }

  function Predefined(name: string): Option<char> {
    if name == "lt" then Some('<')
    else if name == "gt" then Some('>')
    else if name == "amp" then Some('&')
    else if name == "apos" then Some('\'')
    else if name == "quot" then Some('"')
    else None
  }

  function ParseReference(s: string, i: nat): Parsed<char>
    requires i <= |s|
    ensures ParseReference(s, i).Ok? ==> i < ParseReference(s, i).next <= |s|
  {
    if StartsWith(s, i, "&#") then ParseCharRef(s, i)
    else if i < |s| && s[i] == '&' then
      match ParseXmlName(s, i + 1)
      case Fail => Fail
      case Ok(name, j) =>
        var ch := Predefined(name);
        if j < |s| && s[j] == ';' && ch.Some? then Ok(ch.value, j + 1)
        else Fail
    else Fail
  }

  function ParseAttRest(s: string, i: nat, quote: char, acc: string): Parsed<string>
    requires i <= |s|
    ensures ParseAttRest(s, i, quote, acc).Ok? ==> i < ParseAttRest(s, i, quote, acc).next <= |s|
    decreases |s| - i
  {
    if i >= |s| then Fail
    else if s[i] == quote then Ok(acc, i + 1)
    else if s[i] == '<' then Fail
    else if s[i] == '&' then
      match ParseReference(s, i)
      case Fail => Fail
      case Ok(ch, j) => ParseAttRest(s, j, quote, acc + [ch])
    else if IsS(s[i]) then ParseAttRest(s, i + 1, quote, acc + " ")
    else if Char(s[i]) then ParseAttRest(s, i + 1, quote, acc + [s[i]])
    else Fail
  }

  function ParseAttValue(s: string, i: nat): Parsed<string>
    requires i <= |s|
    ensures ParseAttValue(s, i).Ok? ==> i < ParseAttValue(s, i).next <= |s|
  {
    if i < |s| && (s[i] == '"' || s[i] == '\'') then ParseAttRest(s, i + 1, s[i], "")
    else Fail
  }

  function ClassifyAttr(parts: QParts, value: string): RawAttr {
    if parts.namePrefix.None? && parts.local == "xmlns" then NsDecl(None, value)
    else if parts.namePrefix == Some("xmlns") then NsDecl(Some(parts.local), value)
    else PlainAttr(parts, value)
  }

  function ParseOneAttr(s: string, i: nat): Parsed<RawAttr>
    requires i <= |s|
    ensures ParseOneAttr(s, i).Ok? ==> i < ParseOneAttr(s, i).next <= |s|
  {
    match ParseQName(s, i)
    case Fail => Fail
    case Ok(parts, j) =>
      var eq := SkipS(s, j);
      if eq >= |s| || s[eq] != '=' then Fail
      else
        var vat := SkipS(s, eq + 1);
        match ParseAttValue(s, vat)
        case Fail => Fail
        case Ok(value, k) => Ok(ClassifyAttr(parts, value), k)
  }

  function ParseAttrsFrom(s: string, i: nat, acc: seq<RawAttr>): Parsed<seq<RawAttr>>
    requires i <= |s|
    ensures ParseAttrsFrom(s, i, acc).Ok? ==> i <= ParseAttrsFrom(s, i, acc).next <= |s|
    decreases |s| - i
  {
    if i > |s| then Fail
    else
      var j := SkipS(s, i);
      if j < |s| && (s[j] == '>' || s[j] == '/') then Ok(acc, j)
      else if j == i then Fail
      else
        match ParseOneAttr(s, j)
        case Fail => Fail
        case Ok(attr, k) =>
          assert k > i;
          ParseAttrsFrom(s, k, acc + [attr])
  }

  function DropPrefix(scope: seq<NsItem>, prefix: Option<string>): seq<NsItem>
    decreases scope
  {
    if |scope| == 0 then []
    else if scope[0].prefix == prefix then DropPrefix(scope[1..], prefix)
    else [scope[0]] + DropPrefix(scope[1..], prefix)
  }

  function ApplyDecl(scope: seq<NsItem>, prefix: Option<string>, uri: string): Option<seq<NsItem>> {
    if prefix.None? then
      if uri == XmlNs || uri == XmlnsNs then None
      else if uri == "" then Some(DropPrefix(scope, None))
      else Some(DropPrefix(scope, None) + [NsItem(None, uri)])
    else if prefix.value == "xmlns" then None
    else if prefix.value == "xml" then
      if uri == XmlNs then Some(scope) else None
    else if uri == "" || uri == XmlNs || uri == XmlnsNs then None
    else Some(DropPrefix(scope, prefix) + [NsItem(prefix, uri)])
  }

  predicate SeenPrefix(seen: seq<Option<string>>, prefix: Option<string>)
    decreases seen
  {
    |seen| > 0 && (seen[0] == prefix || SeenPrefix(seen[1..], prefix))
  }

  // XML 1.0 Fifth Edition §3.1 (WFC: Unique Att Spec) and Namespaces in XML 1.0
  // Third Edition §3: a start-tag must not contain duplicate xmlns or
  // xmlns:prefix declarations. Nested child elements start with seen == [], so
  // ancestor shadowing remains valid.
  // Rationale: Tracking per-tag declared prefixes in `seen` rejects duplicate
  // declarations cleanly before resolving names and attributes.
  // Deviation: None.
  function ApplyDeclsSeen(
    scope: seq<NsItem>,
    raw: seq<RawAttr>,
    seen: seq<Option<string>>
  ): Option<seq<NsItem>>
    decreases raw
  {
    if |raw| == 0 then Some(scope)
    else if raw[0].PlainAttr? then ApplyDeclsSeen(scope, raw[1..], seen)
    else if SeenPrefix(seen, raw[0].nsPrefix) then None
    else
      match ApplyDecl(scope, raw[0].nsPrefix, raw[0].nsUri)
      case None => None
      case Some(next) => ApplyDeclsSeen(next, raw[1..], seen + [raw[0].nsPrefix])
  }

  function ApplyDecls(scope: seq<NsItem>, raw: seq<RawAttr>): Option<seq<NsItem>> {
    ApplyDeclsSeen(scope, raw, [])
  }

  // XML 1.0 §3.1 WFC: Unique Att Spec — duplicate default or prefixed xmlns
  // declarations on the same element are rejected, while child shadowing is kept.
  lemma DuplicateXmlnsRejected()
    ensures ApplyDecls(
      [NsItem(Some("xml"), XmlNs)],
      [NsDecl(None, "urn:a"), NsDecl(None, "urn:b")]
    ).None?
    ensures ApplyDecls(
      [NsItem(Some("xml"), XmlNs)],
      [NsDecl(Some("p"), "urn:a"), NsDecl(Some("p"), "urn:b")]
    ).None?
    ensures ApplyDecls(
      [NsItem(Some("xml"), XmlNs), NsItem(Some("p"), "urn:a")],
      [NsDecl(Some("p"), "urn:b")]
    ).Some?
  {
    assert SeenPrefix([None], None);
    assert SeenPrefix([Some("p")], Some("p"));
  }

  function FindNs(scope: seq<NsItem>, prefix: Option<string>): Option<string>
    decreases |scope|
  {
    if |scope| == 0 then None
    else if scope[|scope| - 1].prefix == prefix then Some(scope[|scope| - 1].uri)
    else FindNs(scope[..|scope| - 1], prefix)
  }

  predicate HasAttr(attrs: seq<InfoItem>, local: string, ns: Option<string>) {
    exists k :: 0 <= k < |attrs| && attrs[k].AttributeItem? &&
      attrs[k].localName == local && attrs[k].namespaceName == ns
  }

  function ResolveName(parts: QParts, scope: seq<NsItem>): Option<ResolvedName> {
    if parts.namePrefix == Some("xmlns") then None
    else if parts.namePrefix.Some? then
      var found := FindNs(scope, parts.namePrefix);
      if found.None? then None
      else Some(ResolvedName(found, parts.namePrefix, parts.local))
    else
      Some(ResolvedName(FindNs(scope, None), None, parts.local))
  }

  function ResolveAttrs(raw: seq<RawAttr>, scope: seq<NsItem>, acc: seq<InfoItem>): Option<seq<InfoItem>>
    requires forall k | 0 <= k < |acc| :: acc[k].AttributeItem?
    ensures ResolveAttrs(raw, scope, acc).Some? ==>
      (forall k | 0 <= k < |ResolveAttrs(raw, scope, acc).value| ::
        ResolveAttrs(raw, scope, acc).value[k].AttributeItem?)
    decreases raw
  {
    if |raw| == 0 then Some(acc)
    else if raw[0].NsDecl? then ResolveAttrs(raw[1..], scope, acc)
    else
      var parts := raw[0].parts;
      if parts.namePrefix == Some("xmlns") then None
      else if parts.namePrefix.Some? then
        var found := FindNs(scope, parts.namePrefix);
        if found.None? || HasAttr(acc, parts.local, found) then None
        else ResolveAttrs(raw[1..], scope, acc + [AttributeItem(parts.local, found, raw[0].attrValue)])
      else if HasAttr(acc, parts.local, None) then None
      else ResolveAttrs(raw[1..], scope, acc + [AttributeItem(parts.local, None, raw[0].attrValue)])
  }

  function ParseCommentRest(s: string, i: nat, acc: string): Parsed<string>
    requires i <= |s|
    ensures ParseCommentRest(s, i, acc).Ok? ==> i < ParseCommentRest(s, i, acc).next <= |s|
    decreases |s| - i
  {
    if StartsWith(s, i, "-->") then Ok(acc, i + 3)
    else if StartsWith(s, i, "--") then Fail
    else if i < |s| && Char(s[i]) then ParseCommentRest(s, i + 1, acc + [s[i]])
    else Fail
  }

  function ParseComment(s: string, i: nat): Parsed<string>
    requires i <= |s|
    ensures ParseComment(s, i).Ok? ==> i < ParseComment(s, i).next <= |s|
  {
    if StartsWith(s, i, "<!--") then ParseCommentRest(s, i + 4, "")
    else Fail
  }

  function ParseCDataRest(s: string, i: nat, acc: string): Parsed<string>
    requires i <= |s|
    ensures ParseCDataRest(s, i, acc).Ok? ==> i < ParseCDataRest(s, i, acc).next <= |s|
    decreases |s| - i
  {
    if StartsWith(s, i, "]]>") then Ok(acc, i + 3)
    else if i < |s| && Char(s[i]) then ParseCDataRest(s, i + 1, acc + [s[i]])
    else Fail
  }

  function ParseCData(s: string, i: nat): Parsed<string>
    requires i <= |s|
    ensures ParseCData(s, i).Ok? ==> i < ParseCData(s, i).next <= |s|
  {
    if StartsWith(s, i, "<![CDATA[") then ParseCDataRest(s, i + 9, "")
    else Fail
  }

  function ParsePIRest(s: string, i: nat, acc: string): Parsed<string>
    requires i <= |s|
    ensures ParsePIRest(s, i, acc).Ok? ==> i < ParsePIRest(s, i, acc).next <= |s|
    decreases |s| - i
  {
    if StartsWith(s, i, "?>") then Ok(acc, i + 2)
    else if i < |s| && Char(s[i]) then ParsePIRest(s, i + 1, acc + [s[i]])
    else Fail
  }

  function ParsePI(s: string, i: nat): Parsed<(string, string)>
    requires i <= |s|
    ensures ParsePI(s, i).Ok? ==> i < ParsePI(s, i).next <= |s|
  {
    if !StartsWith(s, i, "<?") then Fail
    else
      match ParseXmlName(s, i + 2)
      case Fail => Fail
      case Ok(target, j) =>
        if IsXmlTarget(target) then Fail
        else if StartsWith(s, j, "?>") then Ok((target, ""), j + 2)
        else if j < |s| && IsS(s[j]) then
          var k := SkipS(s, j);
          match ParsePIRest(s, k, "")
          case Fail => Fail
          case Ok(content, n) => Ok((target, content), n)
        else Fail
  }

  function ParseText(s: string, i: nat, acc: string): Parsed<string>
    requires i <= |s|
    // A stop returns the index of the following markup, so next may equal i
    // when earlier characters are already in acc. An empty acc succeeds only
    // after at least one character, which is what the callers assert.
    ensures ParseText(s, i, acc).Ok? ==> i <= ParseText(s, i, acc).next <= |s|
    ensures ParseText(s, i, acc).Ok? && |acc| == 0 ==> i < ParseText(s, i, acc).next
    decreases |s| - i
  {
    if i >= |s| || s[i] == '<' then
      if |acc| == 0 then Fail else Ok(acc, i)
    else if StartsWith(s, i, "]]>") then Fail
    else if s[i] == '&' then
      match ParseReference(s, i)
      case Fail => Fail
      case Ok(ch, j) => ParseText(s, j, acc + [ch])
    else if Char(s[i]) then ParseText(s, i + 1, acc + [s[i]])
    else Fail
  }

  function ParseEndTag(s: string, i: nat, raw: string): Parsed<bool>
    requires i <= |s|
    ensures ParseEndTag(s, i, raw).Ok? ==> i < ParseEndTag(s, i, raw).next <= |s|
  {
    if !StartsWith(s, i, "</") then Fail
    else
      match ParseQName(s, i + 2)
      case Fail => Fail
      case Ok(parts, j) =>
        if parts.raw != raw then Fail
        else
          var k := SkipS(s, j);
          if k < |s| && s[k] == '>' then Ok(true, k + 1) else Fail
  }

  function MergeText(items: seq<InfoItem>): seq<InfoItem>
    requires forall k | 0 <= k < |items| :: ChildItem(items[k]) && InfoWellFormed(items[k])
    ensures forall k | 0 <= k < |MergeText(items)| ::
      ChildItem(MergeText(items)[k]) && InfoWellFormed(MergeText(items)[k])
    decreases |items|
  {
    if |items| == 0 then []
    else if |items| >= 2 && items[0].TextRun? && items[1].TextRun? then
      MergeText([TextRun(items[0].value + items[1].value)] + items[2..])
    else
      assert ChildItem(items[0]) && InfoWellFormed(items[0]);
      [items[0]] + MergeText(items[1..])
  }

  function ContentItems(head: InfoItem, rest: seq<InfoItem>): seq<InfoItem> {
    [head] + rest
  }

  function ParseContent(s: string, i: nat, scope: seq<NsItem>): Parsed<seq<InfoItem>>
    requires i <= |s|
    ensures ParseContent(s, i, scope).Ok? ==>
      i <= ParseContent(s, i, scope).next <= |s| &&
      (forall k | 0 <= k < |ParseContent(s, i, scope).value| ::
        ChildItem(ParseContent(s, i, scope).value[k]) &&
        InfoWellFormed(ParseContent(s, i, scope).value[k]))
    decreases |s| - i, 1
  {
    if StartsWith(s, i, "</") then Ok([], i)
    else if i >= |s| then Fail
    else if StartsWith(s, i, "<!--") then
      match ParseComment(s, i)
      case Fail => Fail
      case Ok(text, j) =>
        assert j > i;
        match ParseContent(s, j, scope)
        case Fail => Fail
        case Ok(rest, n) => Ok(ContentItems(CommentItem(text), rest), n)
    else if StartsWith(s, i, "<![CDATA[") then
      match ParseCData(s, i)
      case Fail => Fail
      case Ok(text, j) =>
        assert j > i;
        match ParseContent(s, j, scope)
        case Fail => Fail
        case Ok(rest, n) => Ok(ContentItems(TextRun(text), rest), n)
    else if StartsWith(s, i, "<?") then
      match ParsePI(s, i)
      case Fail => Fail
      case Ok(pi, j) =>
        assert j > i;
        match ParseContent(s, j, scope)
        case Fail => Fail
        case Ok(rest, n) => Ok(ContentItems(PiItem(pi.0, pi.1), rest), n)
    else if StartsWith(s, i, "<!") then Fail
    else if s[i] == '<' then
      match ParseElement(s, i, scope)
      case Fail => Fail
      case Ok(elem, j) =>
        assert j > i;
        match ParseContent(s, j, scope)
        case Fail => Fail
        case Ok(rest, n) => Ok(ContentItems(elem, rest), n)
    else
      match ParseText(s, i, "")
      case Fail => Fail
      case Ok(text, j) =>
        assert j > i;
        match ParseContent(s, j, scope)
        case Fail => Fail
        case Ok(rest, n) => Ok(ContentItems(TextRun(text), rest), n)
  }

  function BuiltElement(resolved: ResolvedName, children: seq<InfoItem>,
                        attrs: seq<InfoItem>, scope: seq<NsItem>): InfoItem
    requires forall k | 0 <= k < |children| :: ChildItem(children[k]) && InfoWellFormed(children[k])
    requires forall k | 0 <= k < |attrs| :: attrs[k].AttributeItem?
    ensures InfoWellFormed(BuiltElement(resolved, children, attrs, scope))
    ensures BuiltElement(resolved, children, attrs, scope).ElementItem?
  {
    ElementItem(resolved.local, resolved.namespaceName, resolved.namePrefix,
                children, attrs, scope)
  }

  function ParseElement(s: string, i: nat, scope: seq<NsItem>): Parsed<InfoItem>
    requires i <= |s|
    ensures ParseElement(s, i, scope).Ok? ==>
      i < ParseElement(s, i, scope).next <= |s| &&
      ParseElement(s, i, scope).value.ElementItem? &&
      InfoWellFormed(ParseElement(s, i, scope).value)
    decreases |s| - i, 0
  {
    if i >= |s| || s[i] != '<' then Fail
    else if StartsWith(s, i, "</") || StartsWith(s, i, "<!") || StartsWith(s, i, "<?") then Fail
    else
      match ParseQName(s, i + 1)
      case Fail => Fail
      case Ok(parts, j) =>
        match ParseAttrsFrom(s, j, [])
        case Fail => Fail
        case Ok(raw, k) =>
          match ApplyDecls(scope, raw)
          case None => Fail
          case Some(newScope) =>
            match ResolveAttrs(raw, newScope, [])
            case None => Fail
            case Some(attrs) =>
              match ResolveName(parts, newScope)
              case None => Fail
              case Some(resolved) =>
                if StartsWith(s, k, "/>") then
                  Ok(BuiltElement(resolved, [], attrs, newScope), k + 2)
                else if k < |s| && s[k] == '>' then
                  assert k + 1 > i;
                  match ParseContent(s, k + 1, newScope)
                  case Fail => Fail
                  case Ok(kids, m) =>
                    var merged := MergeText(kids);
                    match ParseEndTag(s, m, parts.raw)
                    case Fail => Fail
                    case Ok(_, n) =>
                      Ok(BuiltElement(resolved, merged, attrs, newScope), n)
                else Fail
  }

  function XmlScope(): seq<NsItem> {
    [NsItem(Some("xml"), XmlNs)]
  }

  function ParseElementString(s: string): ParseOutcome
    ensures ParseElementString(s).Parsed? ==>
      InfoWellFormed(ParseElementString(s).element) &&
      ParseElementString(s).element.ElementItem?
  {
    var t := NormalizeLines(s);
    match ParseElement(t, 0, XmlScope())
    case Fail => SyntaxError
    case Ok(elem, j) =>
      if j == |t| then Parsed(elem) else SyntaxError
  }

}
