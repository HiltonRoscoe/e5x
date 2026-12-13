// Convert.dfy — ECMA-357 2nd Edition (December 2005) type conversions
// whose callees already exist on the immutable tree.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// Not in this module:
//
//   Boolean, Number, and ordinary Object rows that call ToString or
//   ToPrimitive. That includes the String, Number, and Boolean [[Class]]
//   subrows of §10.3 and §10.4, and the non-QName Object subrow of §10.5
//   and §10.6. Those property names stay residue.
//
//   §10.6.1 step 3 for a plain string is new QName(s). That constructor
//   is QNameConstruct with the namespace omitted, so the uri is the one
//   GetDefaultNamespace walks. Some("") stays distinct from None. The
//   spellings 1.0, 0x10, and 1e2 stay XmlNameResidue.
//
//   The string rows of §10.3 and §10.4 stay ToXMLFromString and
//   ToXMLListFromString. The W3C XML Information Item row stays
//   MapInfoItemToXML. The string row of §10.5 stays ToAttributeName.
//
//   §10.4's Object row names §10.3.1 for the ToString subrow. That subrow
//   is the residue above. The other Object case throws TypeError.
//
// §9.4 AnyName has one value, anyname. It is an intermediate result of
// expression evaluation and is not a field of XMLNode. The AnyName rows
// of §10.5 and §10.6 call the corresponding operator on "*".

module E4XConvert {

  import opened E4XTypes
  import opened E4XNames
  import opened E4XScope
  import E4XSerialise
  import E4XInternal

  // -------------------------------------------------------------------------
  // §9.4 The AnyName type
  //
  // One value. NameInput carries it beside the other operands of §10.5 and
  // §10.6 so the value survives compilation. It is not stored on a node.
  // -------------------------------------------------------------------------
  datatype NameInput =
    | UndefinedName
    | NullName
    | BooleanName
    | NumberName
    | StringName(s: string)
    | XmlName(node: XMLNode)
    | ListName(items: XMLList)
    | QNameName(q: QName)
    | AttributeNameValue(name: QName)
    | AnyName

  function anyname(): NameInput
    ensures anyname() == AnyName
  {
    AnyName
  }

  predicate NameInputWellFormed(v: NameInput) {
    if v.XmlName? then WellFormed(v.node)
    else if v.ListName? then WellFormedList(v.items)
    else true
  }

  // -------------------------------------------------------------------------
  // §10.1 ToString, AttributeName row
  //
  // "@" concatenated with ToString of a.[[Name]]. §13.3.4.2 is that string.
  // This is not the brace encoding QNameToString.
  // -------------------------------------------------------------------------
  function AttributeNameToString(name: QName): string
    ensures AttributeNameToString(name) == "@" + QNamePrototypeToString(name)
  {
    "@" + QNamePrototypeToString(name)
  }

  // -------------------------------------------------------------------------
  // §10.3 ToXML
  //
  // Undefined, Null, and an Object whose [[Class]] is not String, Number,
  // or Boolean throw TypeError. XML returns the input. An XMLList of length
  // 1 returns its item. Every item of seq<XMLNode> is an XML value, so the
  // "type is XML" test holds for that item. Any other length throws.
  // -------------------------------------------------------------------------
  datatype ToXmlArg =
    | ToXmlUndefined
    | ToXmlNull
    | ToXmlNode(node: XMLNode)
    | ToXmlItems(items: XMLList)
    | ToXmlOtherObject

  datatype ToXmlOutcome =
    | ToXmlTypeError
    | ToXmlValue(node: XMLNode)

  predicate ToXmlArgWellFormed(v: ToXmlArg) {
    if v.ToXmlNode? then WellFormed(v.node)
    else if v.ToXmlItems? then WellFormedList(v.items)
    else true
  }

  function ToXMLDispatch(v: ToXmlArg): ToXmlOutcome
    requires ToXmlArgWellFormed(v)
    ensures v.ToXmlUndefined? || v.ToXmlNull? || v.ToXmlOtherObject? ==>
      ToXMLDispatch(v).ToXmlTypeError?
    ensures v.ToXmlNode? ==> ToXMLDispatch(v) == ToXmlValue(v.node)
    ensures v.ToXmlItems? && |v.items| == 1 ==>
      ToXMLDispatch(v) == ToXmlValue(v.items[0])
    ensures v.ToXmlItems? && |v.items| != 1 ==> ToXMLDispatch(v).ToXmlTypeError?
    ensures ToXMLDispatch(v).ToXmlValue? ==> WellFormed(ToXMLDispatch(v).node)
  {
    match v
    case ToXmlUndefined => ToXmlTypeError
    case ToXmlNull => ToXmlTypeError
    case ToXmlOtherObject => ToXmlTypeError
    case ToXmlNode(node) => ToXmlValue(node)
    case ToXmlItems(items) =>
      if |items| == 1 then ToXmlValue(items[0])
      else ToXmlTypeError
  }

  // -------------------------------------------------------------------------
  // §10.4 ToXMLList
  //
  // Undefined, Null, and an Object whose [[Class]] is not String, Number,
  // or Boolean throw TypeError. XML returns a new one-item list.
  // [[TargetObject]] would be x.[[Parent]] and [[TargetProperty]] would be
  // x.[[Name]]. Neither is a field of seq<XMLNode>. XMLList returns the input.
  // -------------------------------------------------------------------------
  datatype ToXmlListArg =
    | ToXmlListUndefined
    | ToXmlListNull
    | ToXmlListXml(node: XMLNode)
    | ToXmlListItems(items: XMLList)
    | ToXmlListOtherObject

  datatype ToXmlListOutcome =
    | ToXmlListTypeError
    | ToXmlListValue(items: XMLList)

  predicate ToXmlListArgWellFormed(v: ToXmlListArg) {
    if v.ToXmlListXml? then WellFormed(v.node)
    else if v.ToXmlListItems? then WellFormedList(v.items)
    else true
  }

  function ToXMLListDispatch(v: ToXmlListArg): ToXmlListOutcome
    requires ToXmlListArgWellFormed(v)
    ensures v.ToXmlListUndefined? || v.ToXmlListNull? || v.ToXmlListOtherObject? ==>
      ToXMLListDispatch(v).ToXmlListTypeError?
    ensures v.ToXmlListXml? ==> ToXMLListDispatch(v) == ToXmlListValue([v.node])
    ensures v.ToXmlListItems? ==> ToXMLListDispatch(v) == ToXmlListValue(v.items)
    ensures ToXMLListDispatch(v).ToXmlListValue? ==>
      WellFormedList(ToXMLListDispatch(v).items)
  {
    match v
    case ToXmlListUndefined => ToXmlListTypeError
    case ToXmlListNull => ToXmlListTypeError
    case ToXmlListOtherObject => ToXmlListTypeError
    case ToXmlListXml(node) => ToXmlListValue([node])
    case ToXmlListItems(items) => ToXmlListValue(items)
  }

  // -------------------------------------------------------------------------
  // §10.5 ToAttributeName
  //
  // Undefined, Null, Boolean, and Number throw TypeError. A string uses
  // §10.5.1. XML and XMLList use ToString, then §10.5.1. A QName becomes
  // an AttributeName whose [[Name]] is that QName, including a non-empty
  // uri. An AttributeName is returned. AnyName uses ToAttributeName("*").
  // -------------------------------------------------------------------------
  datatype AttrNameOutcome =
    | AttrTypeError
    | AttrValue(name: QName)

  function ToAttributeNameDispatch(v: NameInput): AttrNameOutcome
    requires NameInputWellFormed(v)
    ensures v.UndefinedName? || v.NullName? || v.BooleanName? || v.NumberName? ==>
      ToAttributeNameDispatch(v).AttrTypeError?
    ensures v.StringName? ==>
      ToAttributeNameDispatch(v) == AttrValue(ToAttributeName(v.s))
    ensures v.XmlName? ==>
      ToAttributeNameDispatch(v) == AttrValue(ToAttributeName(
        E4XSerialise.ToString(v.node, E4XInternal.ElemDepth(v.node))))
    ensures v.ListName? ==>
      ToAttributeNameDispatch(v) == AttrValue(ToAttributeName(
        E4XInternal.ToStringList(v.items)))
    ensures v.QNameName? ==> ToAttributeNameDispatch(v) == AttrValue(v.q)
    ensures v.AttributeNameValue? ==> ToAttributeNameDispatch(v) == AttrValue(v.name)
    ensures v.AnyName? ==>
      ToAttributeNameDispatch(v) == AttrValue(ToAttributeName("*"))
  {
    match v
    case UndefinedName => AttrTypeError
    case NullName => AttrTypeError
    case BooleanName => AttrTypeError
    case NumberName => AttrTypeError
    case StringName(s) => AttrValue(ToAttributeName(s))
    case XmlName(node) =>
      AttrValue(ToAttributeName(E4XSerialise.ToString(node, E4XInternal.ElemDepth(node))))
    case ListName(items) =>
      AttrValue(ToAttributeName(E4XInternal.ToStringList(items)))
    case QNameName(q) => AttrValue(q)
    case AttributeNameValue(name) => AttrValue(name)
    case AnyName => AttrValue(ToAttributeName("*"))
  }

  // -------------------------------------------------------------------------
  // §10.6 ToXMLName and §10.6.1
  //
  // Step 1 throws when IsNonNegativeIntString holds. That is the canonical
  // digit string ToString(ToUint32(s)) == s. "0" throws. "@1" does not,
  // because the test reads the whole string and "@1" fails it. Step 2 then
  // returns ToAttributeName of the remainder.
  //
  // "*" is new QName("*"): §13.3.2 step 4.a.i sets the namespace to null,
  // which is QName(None, "*"). The chain is not read.
  //
  // Any other string that is not an undecided numeric spelling is step 3,
  // new QName(s). The namespace is omitted, so QNameConstruct walks
  // GetDefaultNamespace. The chain must contain a carrying frame, the same
  // requires as that constructor. The result is XmlNameQName whose uri is
  // that Namespace's uri. NamespaceZero stores Some(""), not None.
  // "foo", "", and "00" are that QName. "00" is not a canonical integer.
  //
  // 1.0, 0x10, and 1e2, and the same decimal, exponent, and hex spellings,
  // stay XmlNameResidue. IsNonNegativeIntString does not decide them, and
  // this model has no ToNumber. A name such as "element" is not one of
  // those spellings.
  //
  // Boolean, Number, and ordinary Object property names stay residue.
  // Boolean and Number still throw TypeError here and are not passed to
  // ToString. There is no ordinary Object NameInput.
  //
  // XML and XMLList go through ToString and then the same string cases.
  // Those two variants require a carrying frame so step 3 can walk when
  // the string is plain. A QName is returned. An AttributeName is returned.
  // AnyName is ToXMLName("*").
  // -------------------------------------------------------------------------
  datatype XmlNameOutcome =
    | XmlNameTypeError
    | XmlNameQName(q: QName)
    | XmlNameAttribute(name: QName)
    | XmlNameResidue

  predicate StartsWithAt(s: string) {
    |s| > 0 && s[0] == '@'
  }

  predicate DigitChar(c: char) {
    '0' <= c <= '9'
  }

  predicate HexChar(c: char) {
    DigitChar(c) || ('a' <= c <= 'f') || ('A' <= c <= 'F')
  }

  predicate AllDigits(s: string) {
    forall i | 0 <= i < |s| :: DigitChar(s[i])
  }

  predicate AllHexDigits(s: string) {
    forall i | 0 <= i < |s| :: HexChar(s[i])
  }

  // "0x10" / "0X10". The whole string is the spelling.
  predicate IsHexNumericSpelling(s: string) {
    |s| >= 3 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X') && AllHexDigits(s[2..])
  }

  function DigitRun(s: string): nat
    ensures DigitRun(s) <= |s|
    decreases |s|
  {
    if |s| == 0 || !DigitChar(s[0]) then 0
    else 1 + DigitRun(s[1..])
  }

  // "e2", "E+2", "e-2". The marker is included.
  predicate ExponentTail(s: string) {
    |s| >= 2 && (s[0] == 'e' || s[0] == 'E') &&
    (
      ((s[1] == '+' || s[1] == '-') && |s| >= 3 && AllDigits(s[2..])) ||
      (DigitChar(s[1]) && AllDigits(s[1..]))
    )
  }

  // "1.0", "1.", ".5", "1.0e2", and "1e2". A pure digit string is not
  // this spelling: "0" and "10" are canonical, and "00" is step 3.
  predicate DecimalOrExponentSpelling(s: string) {
    var n := DigitRun(s);
    if n == |s| then false
    else if s[n] == '.' then
      var after := s[n + 1..];
      var m := DigitRun(after);
      (n > 0 || m > 0) &&
      (m == |after| || (m < |after| && ExponentTail(after[m..])))
    else
      n > 0 && ExponentTail(s[n..])
  }

  predicate OtherNumericSpelling(s: string) {
    IsHexNumericSpelling(s) || DecimalOrExponentSpelling(s)
  }

  // Step 3's argument. The three earlier rows and the numeric spellings
  // are excluded.
  predicate PlainNameString(s: string) {
    !IsNonNegativeIntString(s) && !StartsWithAt(s) && s != "*" &&
    !OtherNumericSpelling(s)
  }

  // A string may call the omitted-namespace constructor. XML and XMLList
  // may, after ToString, so they require a carrying frame up front.
  // Boolean, Number, and an ordinary Object do not reach step 3.
  predicate NameNeedsDefault(v: NameInput, chain: ScopeChain) {
    if v.StringName? then PlainNameString(v.s) ==> HasDefault(chain)
    else if v.XmlName? || v.ListName? then HasDefault(chain)
    else true
  }

  function ToXMLNameString(s: string, chain: ScopeChain := []): XmlNameOutcome
    requires PlainNameString(s) ==> HasDefault(chain)
    ensures IsNonNegativeIntString(s) ==> ToXMLNameString(s, chain).XmlNameTypeError?
    ensures StartsWithAt(s) && !IsNonNegativeIntString(s) ==>
      ToXMLNameString(s, chain) == XmlNameAttribute(ToAttributeName(s[1..]))
    ensures s == "*" ==> ToXMLNameString(s, chain) == XmlNameQName(QName(None, "*"))
    ensures OtherNumericSpelling(s) && !IsNonNegativeIntString(s) && !StartsWithAt(s) ==>
      ToXMLNameString(s, chain).XmlNameResidue?
    ensures PlainNameString(s) ==>
      var walked := GetDefaultNamespace(chain);
      walked.GotDefault? &&
      ToXMLNameString(s, chain) == XmlNameQName(QNameConstruct(s, QnAbsent, chain)) &&
      ToXMLNameString(s, chain).q.uri == Some(walked.ns.uri) &&
      ToXMLNameString(s, chain).q.localName == s
  {
    if IsNonNegativeIntString(s) then XmlNameTypeError
    else if StartsWithAt(s) then XmlNameAttribute(ToAttributeName(s[1..]))
    else if s == "*" then XmlNameQName(QNameConstruct("*", QnAbsent, chain))
    else if OtherNumericSpelling(s) then XmlNameResidue
    else XmlNameQName(QNameConstruct(s, QnAbsent, chain))
  }

  function ToXMLName(v: NameInput, chain: ScopeChain := []): XmlNameOutcome
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures v.UndefinedName? || v.NullName? || v.BooleanName? || v.NumberName? ==>
      ToXMLName(v, chain).XmlNameTypeError?
    ensures v.StringName? ==> ToXMLName(v, chain) == ToXMLNameString(v.s, chain)
    ensures v.XmlName? ==> ToXMLName(v, chain) == ToXMLNameString(
      E4XSerialise.ToString(v.node, E4XInternal.ElemDepth(v.node)), chain)
    ensures v.ListName? ==>
      ToXMLName(v, chain) == ToXMLNameString(E4XInternal.ToStringList(v.items), chain)
    ensures v.QNameName? ==> ToXMLName(v, chain) == XmlNameQName(v.q)
    ensures v.AttributeNameValue? ==> ToXMLName(v, chain) == XmlNameAttribute(v.name)
    ensures v.AnyName? ==> ToXMLName(v, chain) == ToXMLNameString("*", chain)
  {
    match v
    case UndefinedName => XmlNameTypeError
    case NullName => XmlNameTypeError
    case BooleanName => XmlNameTypeError
    case NumberName => XmlNameTypeError
    case StringName(s) => ToXMLNameString(s, chain)
    case XmlName(node) =>
      ToXMLNameString(E4XSerialise.ToString(node, E4XInternal.ElemDepth(node)), chain)
    case ListName(items) => ToXMLNameString(E4XInternal.ToStringList(items), chain)
    case QNameName(q) => XmlNameQName(q)
    case AttributeNameValue(name) => XmlNameAttribute(name)
    case AnyName => ToXMLNameString("*", chain)
  }

  // 1.0, 0x10, and 1e2 stay residue. A plain name, including one that
  // contains "e" or "x", does not.
  lemma NameSpellingSplit()
    ensures OtherNumericSpelling("1.0")
    ensures OtherNumericSpelling("0x10")
    ensures OtherNumericSpelling("1e2")
    ensures !OtherNumericSpelling("item")
    ensures !OtherNumericSpelling("element")
    ensures !OtherNumericSpelling("text")
    ensures !OtherNumericSpelling("foo")
    ensures !OtherNumericSpelling("")
    ensures !OtherNumericSpelling("00")
    ensures PlainNameString("item")
    ensures PlainNameString("element")
    ensures PlainNameString("foo")
    ensures PlainNameString("")
    ensures PlainNameString("00")
    ensures !PlainNameString("1.0")
    ensures !PlainNameString("0x10")
    ensures !PlainNameString("1e2")
    ensures !PlainNameString("*")
    ensures !PlainNameString("0")
    ensures !PlainNameString("@id")
    ensures ToXMLNameString("1.0", []).XmlNameResidue?
    ensures ToXMLNameString("0x10", []).XmlNameResidue?
    ensures ToXMLNameString("1e2", []).XmlNameResidue?
  {
    assert DigitRun("1.0") == 1 + DigitRun(".0");
    assert DigitRun(".0") == 0;
    assert DigitRun("0") == 1;
    assert DigitRun("1e2") == 1;
    assert ExponentTail("e2");
    assert AllHexDigits("10");
    assert DigitRun("item") == 0;
    assert DigitRun("element") == 0;
    assert DigitRun("text") == 0;
    assert DigitRun("foo") == 0;
    assert DigitRun("") == 0;
    assert DigitRun("00") == 2;
  }

  // Step 3 stores the walked uri. An empty uri is Some(""), not None.
  // "*" stays a null uri on the same chain. A frame that does not carry
  // [[DefaultNamespace]] is skipped. "0" stays the step 1 TypeError, and
  // "@id" stays ToAttributeName.
  lemma PlainNameUsesWalkedUri(s: string, inner: Namespace, outer: Namespace)
    requires PlainNameString(s)
    ensures var chain := [CarriesDefault(inner)];
      ToXMLNameString(s, chain) == XmlNameQName(QName(Some(inner.uri), s))
    ensures var skipped := [NoDefaultNamespace, CarriesDefault(outer)];
      ToXMLNameString(s, skipped) == XmlNameQName(QName(Some(outer.uri), s))
    ensures ToXMLNameString("*", [CarriesDefault(inner)]) ==
      XmlNameQName(QName(None, "*"))
    ensures ToXMLNameString("0", [CarriesDefault(inner)]).XmlNameTypeError?
    ensures ToXMLNameString("@id", [CarriesDefault(inner)]) ==
      XmlNameAttribute(QName(Some(""), "id"))
  {
    var chain := [CarriesDefault(inner)];
    assert GetDefaultNamespace(chain) == GotDefault(inner);
    assert HasDefault(chain);
    assert ToXMLNameString(s, chain) ==
      XmlNameQName(QNameConstruct(s, QnAbsent, chain));
    assert QNameConstruct(s, QnAbsent, chain).uri == Some(inner.uri);
    assert QNameConstruct(s, QnAbsent, chain).localName == s;
    assert QNameConstruct(s, QnAbsent, chain) == QName(Some(inner.uri), s);
    var skipped := [NoDefaultNamespace, CarriesDefault(outer)];
    assert GetDefaultNamespace(skipped) == GetDefaultNamespace([CarriesDefault(outer)]);
    assert GetDefaultNamespace([CarriesDefault(outer)]) == GotDefault(outer);
    assert HasDefault(skipped);
    assert ToXMLNameString(s, skipped) ==
      XmlNameQName(QNameConstruct(s, QnAbsent, skipped));
    assert QNameConstruct(s, QnAbsent, skipped).uri == Some(outer.uri);
    assert QNameConstruct(s, QnAbsent, skipped).localName == s;
    assert QNameConstruct(s, QnAbsent, skipped) == QName(Some(outer.uri), s);
  }

  lemma EmptyDefaultUriIsNotNull()
    ensures var chain := [CarriesDefault(NamespaceZero())];
      ToXMLNameString("", chain) == XmlNameQName(QName(Some(""), "")) &&
      ToXMLNameString("", chain).q.uri.Some? &&
      ToXMLNameString("", chain).q.uri != None &&
      ToXMLNameString("item", chain).q.uri == Some("") &&
      ToXMLNameString("*", chain) == XmlNameQName(QName(None, "*")) &&
      ToXMLNameString("00", chain) == XmlNameQName(QName(Some(""), "00"))
  {
    NameSpellingSplit();
    var chain := [CarriesDefault(NamespaceZero())];
    assert NamespaceZero() == Namespace("", Some(""));
    PlainNameUsesWalkedUri("", NamespaceZero(), NamespaceZero());
    PlainNameUsesWalkedUri("item", NamespaceZero(), NamespaceZero());
    PlainNameUsesWalkedUri("00", NamespaceZero(), NamespaceZero());
    assert GetDefaultNamespace(chain) == GotDefault(NamespaceZero());
  }

}
