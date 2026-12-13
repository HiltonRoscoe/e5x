// Accessors.dfy — ECMA-357 2nd Edition (December 2005) §11.2.3 and §11.2.4.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// The base is already XML or XMLList. A plain name is §10.6.1 step 3,
// new QName(s), and the walk uses that constructor's uri. 1.0, 0x10,
// and 1e2 stay residue and do not become a ChildQuery. Boolean, Number,
// and Object property names stay residue. The filter tests are
// FilterTrue, FilterFalse, FilterKind, and FilterLocalName. §11.2.4
// steps 6.a and 6.d push and pop a frame that holds the item and does
// not carry [[DefaultNamespace]]. Steps 6.b and 6.c stay residue.
// FramedChildEquals is one further shape on that frame: [[Get]] of a
// child key compared with a string by §11.5.1 step 4. It is not one of
// the four tests. Relational operators and calls stay residue.

module E4XAccessors {

  import opened E4XTypes
  import opened E4XCore
  import opened E4XInternal
  import opened E4XConvert
  import opened E4XScope

  // -------------------------------------------------------------------------
  // §11.2.3 XML descendant accessor
  //
  // The base is XML or XMLList. Any other type throws before the name is
  // read. [[Descendants]] step 1 is ToXMLName(P). The identifier production
  // passes the character string. "*" is QName(None, "*"), which is
  // ChildQuery("*", None). "@..." is an attribute name. A canonical integer
  // is TypeError. A plain name is new QName(s): KeyFromName yields
  // ChildQuery(localName, walked uri) and QueryDescendants runs. 1.0,
  // 0x10, and 1e2 stay XmlNameResidue and the walk is not called.
  // Boolean, Number, and Object property names stay residue.
  // A PropertyIdentifier uses ToXMLName on that value. A string uses the
  // same constructor. XmlNameQName(q) is ChildQuery(q.localName, q.uri).
  // XmlNameAttribute(name) is AttrQuery(name.localName, name.uri). uri None
  // matches any namespace. ToAttributeName("*") is QName(Some(""), "*"),
  // so @* matches attributes whose uri is Some("") and does not match a
  // null uri. attributes() stays AttrQuery("*", None). ListDescendants
  // queries element items only and does not append the items themselves.
  // The existing walk is called.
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

  function DescendantsByIdent(base: DescBase, ident: string, chain: ScopeChain := []): DescOutcome
    requires DescWellFormed(base)
    requires PlainNameString(ident) ==> HasDefault(chain)
    ensures base.DescOther? ==> DescendantsByIdent(base, ident, chain).DescTypeError?
    ensures DescendantsByIdent(base, ident, chain).DescNodes? ==>
      WellFormedList(DescendantsByIdent(base, ident, chain).items)
    ensures !base.DescOther? && ident == "*" ==>
      DescendantsByIdent(base, ident, chain) ==
        DescNodes(QueryDescendants(base, ChildQuery("*", None)))
    ensures !base.DescOther? && IsNonNegativeIntString(ident) ==>
      DescendantsByIdent(base, ident, chain).DescTypeError?
    ensures !base.DescOther? && StartsWithAt(ident) && !IsNonNegativeIntString(ident) ==>
      var named := ToXMLNameString(ident, chain);
      named.XmlNameAttribute? &&
      DescendantsByIdent(base, ident, chain) ==
        DescNodes(QueryDescendants(base, AttrQuery(named.name.localName, named.name.uri)))
    ensures (!base.DescOther? && OtherNumericSpelling(ident) &&
        !IsNonNegativeIntString(ident) && !StartsWithAt(ident)) ==>
      DescendantsByIdent(base, ident, chain).DescResidue?
    ensures !base.DescOther? && PlainNameString(ident) ==>
      var walked := GetDefaultNamespace(chain);
      walked.GotDefault? &&
      DescendantsByIdent(base, ident, chain) ==
        DescNodes(QueryDescendants(base, ChildQuery(ident, Some(walked.ns.uri))))
  {
    if base.DescOther? then DescTypeError
    else
      var named := ToXMLNameString(ident, chain);
      var resolved := KeyFromName(named);
      ApplyDesc(base, resolved)
  }

  function DescendantsByProperty(base: DescBase, v: NameInput, chain: ScopeChain := []): DescOutcome
    requires DescWellFormed(base)
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures base.DescOther? ==> DescendantsByProperty(base, v, chain).DescTypeError?
    ensures DescendantsByProperty(base, v, chain).DescNodes? ==>
      WellFormedList(DescendantsByProperty(base, v, chain).items)
    ensures !base.DescOther? && v.StringName? && PlainNameString(v.s) ==>
      var walked := GetDefaultNamespace(chain);
      walked.GotDefault? &&
      DescendantsByProperty(base, v, chain) ==
        DescNodes(QueryDescendants(base, ChildQuery(v.s, Some(walked.ns.uri))))
    ensures v.BooleanName? || v.NumberName? ==>
      DescendantsByProperty(base, v, chain).DescTypeError?
  {
    if base.DescOther? then DescTypeError
    else ApplyDesc(base, KeyFromName(ToXMLName(v, chain)))
  }

  // A plain identifier walks with the uri step 3 stored. Some("") is not
  // None, so the key is not the null-uri wildcard. A skipped frame uses
  // the outer uri. "*" ignores the chain. The numeric spellings do not
  // walk. "0" stays TypeError.
  lemma PlainIdentUsesConstructorUri(base: DescBase, ns: Namespace)
    requires DescWellFormed(base)
    requires !base.DescOther?
    ensures DescendantsByIdent(base, "item", [CarriesDefault(ns)]) ==
      DescNodes(QueryDescendants(base, ChildQuery("item", Some(ns.uri))))
    ensures DescendantsByIdent(base, "item", [NoDefaultNamespace, CarriesDefault(ns)]) ==
      DescNodes(QueryDescendants(base, ChildQuery("item", Some(ns.uri))))
    ensures var chain := [CarriesDefault(Namespace("", Some("")))];
      ToXMLNameString("item", chain).q.uri == Some("") &&
      ToXMLNameString("item", chain).q.uri != None &&
      DescendantsByIdent(base, "item", chain) ==
        DescNodes(QueryDescendants(base, ChildQuery("item", Some("")))) &&
      DescendantsByIdent(base, "*", chain) ==
        DescNodes(QueryDescendants(base, ChildQuery("*", None)))
    ensures DescendantsByIdent(base, "1.0", [CarriesDefault(ns)]).DescResidue?
    ensures DescendantsByIdent(base, "0x10", [CarriesDefault(ns)]).DescResidue?
    ensures DescendantsByIdent(base, "1e2", [CarriesDefault(ns)]).DescResidue?
    ensures DescendantsByIdent(base, "0", [CarriesDefault(ns)]).DescTypeError?
  {
    NameSpellingSplit();
    var direct := [CarriesDefault(ns)];
    assert HasDefault(direct);
    assert GetDefaultNamespace(direct) == GotDefault(ns);
    var skipped := [NoDefaultNamespace, CarriesDefault(ns)];
    assert GetDefaultNamespace(skipped) == GetDefaultNamespace([CarriesDefault(ns)]);
    assert HasDefault(skipped);
    var empty := [CarriesDefault(Namespace("", Some("")))];
    assert GetDefaultNamespace(empty) == GotDefault(Namespace("", Some("")));
    assert HasDefault(empty);
    assert ToXMLNameString("item", empty).q.uri == Some("");
  }

  // -------------------------------------------------------------------------
  // §11.2.4 XML filtering predicate
  //
  // Step 6.a adds list[i] to the front of the scope chain. That frame
  // holds the one XML value and does not carry [[DefaultNamespace]], so
  // §12.1.1 skips it. Step 6.d removes that frame. The match is one of
  // the four tests on the framed node: always, never, node kind, and an
  // element local name. Steps 6.b and 6.c (evaluate Expression,
  // ToBoolean of a general value) are not these tests. There is no
  // expression evaluator and no CallMethod. For XML, ToXMLList is the
  // one-item list from §10.4. Targets are not stored. Each match is
  // [[Append]] in list order. Any other base type throws.
  //
  // order.(x > 1) is not one of the four tests and is not
  // FramedChildEquals.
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

  // §11.2.4 step 6.a. PopScopeFrame of this chain is step 6.d.
  function PushWithFrame(chain: ScopeChain, node: XMLNode): ScopeChain
    ensures |PushWithFrame(chain, node)| == |chain| + 1
    ensures PushWithFrame(chain, node)[0] == WithXml(node)
    ensures !PushWithFrame(chain, node)[0].CarriesDefault?
    ensures PushWithFrame(chain, node)[1..] == chain
    ensures PopScopeFrame(PushWithFrame(chain, node)) == chain
    ensures GetDefaultNamespace(PushWithFrame(chain, node)) ==
      GetDefaultNamespace(chain)
  {
    [WithXml(node)] + chain
  }

  // Steps 6.a and 6.d around one of the four tests. The bool is Holds
  // of the framed node. Steps 6.b and 6.c are not called.
  function FilterItems(chain: ScopeChain, items: XMLList, test: FilterTest): XMLList
    requires WellFormedList(items)
    ensures WellFormedList(FilterItems(chain, items, test))
    ensures |items| == 0 ==> FilterItems(chain, items, test) == []
    decreases |items|
  {
    if |items| == 0 then []
    else
      WellFormedListDrop(items);
      assert WellFormed(items[0]);
      assert WellFormedList([items[0]]);
      var pushed := PushWithFrame(chain, items[0]);
      var kept := Holds(test, pushed[0].node);
      var restored := PopScopeFrame(pushed);
      assert restored == chain;
      assert GetDefaultNamespace(pushed) == GetDefaultNamespace(chain);
      var rest := FilterItems(chain, items[1..], test);
      if kept then
        ConcatWellFormed([items[0]], rest);
        [items[0]] + rest
      else rest
  }

  // The four tests do not read the outer chain, so two chains keep the
  // same nodes. Each item is still pushed and popped on its own chain.
  lemma FourTestsIgnoreChain(
    chain: ScopeChain,
    other: ScopeChain,
    items: XMLList,
    test: FilterTest
  )
    requires WellFormedList(items)
    ensures FilterItems(chain, items, test) == FilterItems(other, items, test)
    decreases |items|
  {
    if |items| >= 1 {
      WellFormedListDrop(items);
      FourTestsIgnoreChain(chain, other, items[1..], test);
    }
  }

  // Step 6.a puts this node on the front. Step 6.d takes that frame
  // off, and the kept sequence is still the four tests.
  lemma FilterPopsEachItem(chain: ScopeChain, items: XMLList, test: FilterTest)
    requires WellFormedList(items)
    ensures |items| == 0 ==> FilterItems(chain, items, test) == []
    ensures |items| >= 1 ==>
      var pushed := PushWithFrame(chain, items[0]);
      pushed[0] == WithXml(items[0]) &&
      !pushed[0].CarriesDefault? &&
      PopScopeFrame(pushed) == chain &&
      GetDefaultNamespace(pushed) == GetDefaultNamespace(chain) &&
      (Holds(test, items[0]) ==>
        FilterItems(chain, items, test) ==
          [items[0]] + FilterItems(chain, items[1..], test)) &&
      (!Holds(test, items[0]) ==>
        FilterItems(chain, items, test) == FilterItems(chain, items[1..], test))
    decreases |items|
  {
    if |items| >= 1 {
      WellFormedListDrop(items);
    }
  }

  function FilterAccessor(chain: ScopeChain, base: FilterBase, test: FilterTest): FilterOutcome
    requires FilterWellFormed(base)
    ensures base.FilterOther? ==>
      FilterAccessor(chain, base, test) == FilterTypeError
    ensures FilterAccessor(chain, base, test).FilterNodes? ==>
      WellFormedList(FilterAccessor(chain, base, test).items)
    ensures !base.FilterOther? && base.FilterXml? ==>
      FilterAccessor(chain, base, test) ==
        FilterNodes(FilterItems(chain, [base.node], test))
    ensures !base.FilterOther? && base.FilterList? ==>
      FilterAccessor(chain, base, test) ==
        FilterNodes(FilterItems(chain, base.items, test))
  {
    if base.FilterOther? then FilterTypeError
    else if base.FilterXml? then
      var listed := ToXMLListDispatch(ToXmlListXml(base.node));
      assert listed == ToXmlListValue([base.node]);
      FilterNodes(FilterItems(chain, listed.items, test))
    else
      var listed := ToXMLListDispatch(ToXmlListItems(base.items));
      assert listed == ToXmlListValue(base.items);
      FilterNodes(FilterItems(chain, listed.items, test))
  }

  // -------------------------------------------------------------------------
  // One filter shape past the four tests: base.(item == "Tea"), and the
  // same shape on a list. The framed node is the base. The name is
  // already a child key, the covered reading of §11.2.1, so this does
  // not resolve an identifier and does not read [[DefaultNamespace]].
  //
  // [[Get]] returns the list of matching children (§9.1.1.1). §9.2.1.9
  // step 3 compares the single item with the other operand; step 4 of
  // that method returns false for every other length. The item is an
  // XML value and the other operand is already a string, so the
  // comparison is §11.5.1 step 4: Contains with ArgString. ToString of
  // that string is the string. When the item does not have simple
  // content, steps 5–13 do not apply and the comparison is false.
  //
  // There is no relational operator, no call, and no expression
  // evaluator. base.(x > 1) is not this predicate.
  // -------------------------------------------------------------------------
  predicate FramedChildEquals(chain: ScopeChain, key: XMLPropertyKey, s: string)
    requires |chain| >= 1 && chain[0].WithXml?
    requires WellFormed(chain[0].node)
    requires key.ChildQuery?
    ensures var got := Get(chain[0].node, key);
      FramedChildEquals(chain, key, s) <==>
        (|got| == 1 && Contains(got[0], ArgString(s)))
  {
    var got := Get(chain[0].node, key);
    |got| == 1 && Contains(got[0], ArgString(s))
  }

  // The bool is step 4 on the one child [[Get]] returned. Any other
  // length is false. A chain that holds the same framed node agrees,
  // because the key is already built and the outer frames are not read.
  lemma FramedChildEqualsIsStep4(
    chain: ScopeChain,
    other: ScopeChain,
    key: XMLPropertyKey,
    s: string
  )
    requires |chain| >= 1 && chain[0].WithXml?
    requires |other| >= 1 && other[0] == chain[0]
    requires WellFormed(chain[0].node)
    requires key.ChildQuery?
    ensures var got := Get(chain[0].node, key);
      (|got| != 1 ==> !FramedChildEquals(chain, key, s)) &&
      (|got| == 1 ==>
        FramedChildEquals(chain, key, s) == Contains(got[0], ArgString(s)))
    ensures FramedChildEquals(chain, key, s) == FramedChildEquals(other, key, s)
  {
    var got := Get(chain[0].node, key);
    if |got| == 1 {
      assert WellFormed(got[0]);
    }
  }
}
