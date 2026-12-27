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
//   §10.6.1 step 1 tests ToString(ToUint32(s)) == ToString(s). Because
//   ECMA-262 §7.1.7 / §6.1.6.1.20 ToString(u) for any uint32 u < 2^32 yields
//   a canonical base-10 string satisfying IsNonNegativeIntString (proved by
//   Uint32ToStringCanonical / NonCanonicalNeverMatchesUint32), every string
//   failing IsNonNegativeIntString — including "1.0", "0x10", "1e2", "00",
//   and "4294967296" — cannot match step 1 and proceeds to step 3,
//   new QName(s), walking GetDefaultNamespace. Some("") stays distinct from
//   None. String ToXMLName has zero residue.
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
  // Spec: ECMA-357 2nd Edition §10.6, §10.6.1; ECMA-262 §7.1.7 (ToUint32),
  //   §6.1.6.1.20 (Number::toString).
  //
  // Step 1 throws when ToString(ToUint32(s)) == ToString(s). For every uint32
  // u < 2^32, Uint32ToString(u) satisfies IsNonNegativeIntString (proved in
  // Uint32ToStringCanonical). Consequently, any string s failing
  // IsNonNegativeIntString — including "1.0", "0x10", "1e2", "00", and
  // "4294967296" — can never equal Uint32ToString(u) for any uint32 u
  // (NonCanonicalNeverMatchesUint32), so it is never a step-1 TypeError.
  //
  // Step 2: "@..." returns ToAttributeName of the remainder.
  // Step 3: "*" is new QName("*") = QName(None, "*"). Any other string is
  //   new QName(s), walking GetDefaultNamespace. Some("") stays distinct
  //   from None.
  //
  // Rationale: Replacing the ad-hoc OtherNumericSpelling residue bucket with
  //   a canonical-form bijection proof eliminates XmlNameResidue completely
  //   without requiring an IEEE-754 ToNumber model.
  // Deviation: Boolean, Number, and ordinary Object property names still
  //   stay outside NameInput (BooleanName/NumberName throw TypeError per
  //   §10.6 table rows).
  // -------------------------------------------------------------------------
  datatype XmlNameOutcome =
    | XmlNameTypeError
    | XmlNameQName(q: QName)
    | XmlNameAttribute(name: QName)

  predicate StartsWithAt(s: string) {
    |s| > 0 && s[0] == '@'
  }

  function DecDigitChar(d: nat): char
    requires d < 10
    ensures '0' <= DecDigitChar(d) <= '9'
    ensures (DecDigitChar(d) as int - '0' as int) as nat == d
  {
    ('0' as int + d) as char
  }

  // Canonical base-10 string for a natural number (ECMA-262 §6.1.6.1.20
  // applied to non-negative integers).
  function NatToDecString(n: nat): string
    ensures |NatToDecString(n)| >= 1
    ensures forall i | 0 <= i < |NatToDecString(n)| :: '0' <= NatToDecString(n)[i] <= '9'
    ensures |NatToDecString(n)| == 1 || NatToDecString(n)[0] != '0'
    ensures n > 0 ==> NatToDecString(n)[0] != '0'
    ensures ParseNat(NatToDecString(n)) == n
    decreases n
  {
    if n < 10 then
      var s := [DecDigitChar(n)];
      assert s[..0] == "";
      assert ParseNat(s) == ParseNat("") * 10 + n;
      s
    else
      var prefix := NatToDecString(n / 10);
      var last := DecDigitChar(n % 10);
      var s := prefix + [last];
      assert s[..|s| - 1] == prefix;
      assert s[|s| - 1] == last;
      assert n / 10 > 0;
      assert prefix[0] != '0';
      s
  }

  // ECMA-262 ToString(u) for uint32 u < 2^32.
  function Uint32ToString(u: nat): string
    requires u < Uint32Limit
    ensures IsNonNegativeIntString(Uint32ToString(u))
    ensures ParseNat(Uint32ToString(u)) == u
  {
    NatToDecString(u)
  }

  lemma ParseNatPrefixZero(s: string)
    requires |s| >= 2
    requires forall i | 0 <= i < |s| :: '0' <= s[i] <= '9'
    requires s[0] != '0'
    ensures ParseNat(s) >= 10
    decreases |s|
  {
    var p := s[..|s| - 1];
    if |p| == 1 {
      assert p[0] == s[0] && '1' <= p[0] <= '9';
      assert p[..0] == "";
      assert ParseNat(p) >= 1;
    } else {
      ParseNatPrefixZero(p);
    }
  }

  // Every canonical uint32 string round-trips through ParseNat and Uint32ToString.
  lemma CanonicalRoundTrip(s: string)
    requires IsNonNegativeIntString(s)
    ensures Uint32ToString(ParseNat(s)) == s
    decreases |s|
  {
    var n := ParseNat(s);
    if |s| == 1 {
      assert s[..0] == "";
      assert n == (s[0] as int - '0' as int) as nat;
      assert n < 10;
      assert Uint32ToString(n) == [DecDigitChar(n)] == s;
    } else {
      var p := s[..|s| - 1];
      var last := s[|s| - 1];
      var d: nat := (last as int - '0' as int) as nat;
      assert n == ParseNat(p) * 10 + d;
      assert n / 10 == ParseNat(p) && n % 10 == d;
      ParseNatPrefixZero(s);
      assert n >= 10;
      assert IsNonNegativeIntString(p);
      CanonicalRoundTrip(p);
      assert NatToDecString(n / 10) == p;
      assert DecDigitChar(n % 10) == last;
      assert p + [last] == s;
    }
  }

  // Key ECMA-357 §10.6.1 step 1 theorem: any string that is not a canonical
  // decimal uint32 string can never equal ToString(u) for any uint32 u < 2^32.
  lemma NonCanonicalNeverMatchesUint32(s: string, u: nat)
    requires !IsNonNegativeIntString(s)
    requires u < Uint32Limit
    ensures Uint32ToString(u) != s
  {
    assert IsNonNegativeIntString(Uint32ToString(u));
  }

  // Step 3's argument: every string other than canonical uint32, "@...", and "*".
  predicate PlainNameString(s: string) {
    !IsNonNegativeIntString(s) && !StartsWithAt(s) && s != "*"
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

  // Non-canonical numeric spellings ("1.0", "0x10", "1e2", "00", "4294967296")
  // fail IsNonNegativeIntString, cannot match any Uint32ToString(u), and
  // resolve as plain names through GetDefaultNamespace (§10.6.1 step 3).
  lemma NameSpellingSplit()
    ensures PlainNameString("1.0")
    ensures PlainNameString("0x10")
    ensures PlainNameString("1e2")
    ensures PlainNameString("item")
    ensures PlainNameString("element")
    ensures PlainNameString("text")
    ensures PlainNameString("foo")
    ensures PlainNameString("")
    ensures PlainNameString("00")
    ensures PlainNameString("4294967296")
    ensures !PlainNameString("*")
    ensures !PlainNameString("0")
    ensures !PlainNameString("@id")
    ensures forall u: nat | u < Uint32Limit :: Uint32ToString(u) != "1.0"
    ensures forall u: nat | u < Uint32Limit :: Uint32ToString(u) != "0x10"
    ensures forall u: nat | u < Uint32Limit :: Uint32ToString(u) != "1e2"
    ensures var chain := [CarriesDefault(NamespaceZero())];
      ToXMLNameString("1.0", chain) == XmlNameQName(QName(Some(""), "1.0")) &&
      ToXMLNameString("0x10", chain) == XmlNameQName(QName(Some(""), "0x10")) &&
      ToXMLNameString("1e2", chain) == XmlNameQName(QName(Some(""), "1e2"))
  {
    Uint32Bounds();
    assert "1.0"[1] == '.';
    assert "0x10"[1] == 'x';
    assert "1e2"[1] == 'e';
    forall u: nat | u < Uint32Limit
      ensures Uint32ToString(u) != "1.0"
      ensures Uint32ToString(u) != "0x10"
      ensures Uint32ToString(u) != "1e2"
    {
      NonCanonicalNeverMatchesUint32("1.0", u);
      NonCanonicalNeverMatchesUint32("0x10", u);
      NonCanonicalNeverMatchesUint32("1e2", u);
    }
    var chain := [CarriesDefault(NamespaceZero())];
    assert GetDefaultNamespace(chain) == GotDefault(NamespaceZero());
    assert HasDefault(chain);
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
      ToXMLNameString("00", chain) == XmlNameQName(QName(Some(""), "00")) &&
      ToXMLNameString("1.0", chain) == XmlNameQName(QName(Some(""), "1.0"))
  {
    NameSpellingSplit();
    var chain := [CarriesDefault(NamespaceZero())];
    assert NamespaceZero() == Namespace("", Some(""));
    PlainNameUsesWalkedUri("", NamespaceZero(), NamespaceZero());
    PlainNameUsesWalkedUri("item", NamespaceZero(), NamespaceZero());
    PlainNameUsesWalkedUri("00", NamespaceZero(), NamespaceZero());
    PlainNameUsesWalkedUri("1.0", NamespaceZero(), NamespaceZero());
    assert GetDefaultNamespace(chain) == GotDefault(NamespaceZero());
  }

}
