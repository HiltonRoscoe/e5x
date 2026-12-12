// Statements.dfy — ECMA-357 2nd Edition (December 2005) §12.1, §12.2, and §12.3.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// §12.1.1's walk is E4XScope.GetDefaultNamespace. This module builds
// NamespaceTwo(Some(""), s) and writes it on the innermost carrying
// frame. §12.1's overview says which frame a FunctionDeclaration that
// contains the statement starts with. Popping that frame restores the
// outer uri. Break, continue, labels, completion records, DontEnum, and
// prototypes are not modeled. NatToDigits spells the numeric names used
// by for-in. §11.1, with, CallMethod, Boolean/Number/Object ToString,
// non-integer prettyIndent, and the [[Prefix]] NOTE stay out.

module E4XStatements {

  import opened E4XTypes
  import opened E4XNames
  import opened E4XScope
  import opened E4XConvert

  // -------------------------------------------------------------------------
  // §12.1 default xml namespace = Expression
  //
  // The expression is already a string s. Step 3 is new Namespace("", s),
  // which is NamespaceTwo(Some(""), s). A non-empty uri fails IsXmlName("")
  // and stores prefix None. An empty uri stores Namespace("", Some("")).
  // Steps 4 and 5 store that Namespace on the variable object. The
  // variable object is the innermost frame that carries
  // [[DefaultNamespace]]. A frame that does not carry the property stays
  // in front of it. The initial chain is one frame holding
  // NamespaceZero(), matching InitialXmlContext (§13.1.1.1, no arguments).
  //
  // §12.1 overview: when the statement occurs inside a FunctionDeclaration,
  // [[DefaultNamespace]] is added to the activation's variable object and
  // given the initial value of no namespace. That value hides
  // [[DefaultNamespace]] properties of outer scopes. ECMA-262 §10.1.3
  // makes the activation the variable object, and ECMA-262 §10.2 places
  // it first on the scope chain. The initial value is the Namespace
  // constructor with no arguments, NamespaceZero(). Returning from the
  // function pops that frame, so an inner assignment does not survive
  // and the outer uri is the walk's result again.
  //
  // The initialiser, ToXml, and XmlPut keep taking the uri the walk
  // already returned. A quote in the uri is not escaped.
  // -------------------------------------------------------------------------
  lemma EmptyPrefixDefined(s: string)
    ensures NamespaceTwoDefined(Some(""), s)
  {
  }

  // §13.1.1.1. The global [[DefaultNamespace]] is no namespace.
  function InitialXmlContext(): Namespace
    ensures InitialXmlContext() == NamespaceZero()
  {
    NamespaceZero()
  }

  // One frame, holding that same Namespace.
  function InitialScopeChain(): ScopeChain
    ensures |InitialScopeChain()| == 1
    ensures InitialScopeChain()[0] == CarriesDefault(NamespaceZero())
    ensures InitialScopeChain()[0] == CarriesDefault(InitialXmlContext())
    ensures GetDefaultNamespace(InitialScopeChain()) == GotDefault(NamespaceZero())
    ensures GetDefaultNamespace(InitialScopeChain()) == GotDefault(InitialXmlContext())
  {
    assert InitialXmlContext() == NamespaceZero();
    [CarriesDefault(NamespaceZero())]
  }

  // Steps 3–5. The chain must already contain a carrying frame. The
  // note on §12.1.1 step 2 says the global object has one.
  function DefaultXmlNamespace(chain: ScopeChain, s: string): ScopeChain
    requires HasDefault(chain)
    ensures DefaultXmlNamespace(chain, s) ==
      SetInnermostDefault(chain, NamespaceTwo(Some(""), s))
    ensures GetDefaultNamespace(DefaultXmlNamespace(chain, s)) ==
      GotDefault(NamespaceTwo(Some(""), s))
    ensures var r := GetDefaultNamespace(DefaultXmlNamespace(chain, s));
      r.GotDefault? &&
      (s == "" ==> r.ns == Namespace("", Some(""))) &&
      (s != "" ==> r.ns == Namespace(s, None))
    ensures chain[0].CarriesDefault? ==>
      DefaultXmlNamespace(chain, s) ==
        [CarriesDefault(NamespaceTwo(Some(""), s))] + chain[1..]
  {
    EmptyPrefixDefined(s);
    SetInnermostDefault(chain, NamespaceTwo(Some(""), s))
  }

  // §12.1 overview, the frame a function entry starts with. The
  // FunctionDeclaration contains default xml namespace, so the new
  // activation carries [[DefaultNamespace]] and its value is no namespace.
  function EnterFunctionContainingDefault(outer: ScopeChain): ScopeChain
    ensures |EnterFunctionContainingDefault(outer)| == |outer| + 1
    ensures EnterFunctionContainingDefault(outer)[0] == CarriesDefault(NamespaceZero())
    ensures EnterFunctionContainingDefault(outer)[1..] == outer
    ensures HasDefault(EnterFunctionContainingDefault(outer))
    ensures GetDefaultNamespace(EnterFunctionContainingDefault(outer)) ==
      GotDefault(NamespaceZero())
  {
    [CarriesDefault(NamespaceZero())] + outer
  }

  // The inner assignment writes the activation. Popping it on return
  // leaves the outer chain, so the walked uri is the outer uri again.
  lemma InnerAssignmentDoesNotSurviveReturn(outer: ScopeChain, s: string)
    requires GetDefaultNamespace(outer).GotDefault?
    ensures EnterFunctionContainingDefault(outer)[0] == CarriesDefault(NamespaceZero())
    ensures DefaultXmlNamespace(EnterFunctionContainingDefault(outer), s) ==
      [CarriesDefault(NamespaceTwo(Some(""), s))] + outer
    ensures PopScopeFrame(DefaultXmlNamespace(EnterFunctionContainingDefault(outer), s)) ==
      outer
    ensures GetDefaultNamespace(DefaultXmlNamespace(EnterFunctionContainingDefault(outer), s)) ==
      GotDefault(NamespaceTwo(Some(""), s))
    ensures GetDefaultNamespace(
        PopScopeFrame(DefaultXmlNamespace(EnterFunctionContainingDefault(outer), s))) ==
      GetDefaultNamespace(outer)
  {
    var entered := EnterFunctionContainingDefault(outer);
    var updated := DefaultXmlNamespace(entered, s);
    assert updated == [CarriesDefault(NamespaceTwo(Some(""), s))] + outer;
    assert PopScopeFrame(updated) == outer;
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
