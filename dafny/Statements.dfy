// Statements.dfy — ECMA-357 2nd Edition (December 2005) §12.1, §12.2, and §12.3.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// GetDefaultNamespace's scope walk (§12.1.1) is not in this module.
// Break, continue, labels, completion records, DontEnum, and prototypes
// are not modeled. NatToDigits spells the numeric names used by for-in.

module E4XStatements {

  import opened E4XTypes
  import opened E4XNames
  import opened E4XConvert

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
