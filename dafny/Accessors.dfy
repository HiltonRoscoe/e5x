// Accessors.dfy — ECMA-357 2nd Edition (December 2005) §11.2.3 and §11.2.4.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// The base is already XML or XMLList. A residue string does not become
// a ChildQuery. The filter predicate is FilterTrue, FilterFalse,
// FilterKind, or FilterLocalName. §11.2.4 steps 6.a and 6.d push and
// pop a frame that holds the item and does not carry
// [[DefaultNamespace]]. Steps 6.b and 6.c stay residue.

module E4XAccessors {

  import opened E4XTypes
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
  // Step 6.a adds list[i] to the front of the scope chain. That frame
  // holds the one XML value and does not carry [[DefaultNamespace]], so
  // §12.1.1 skips it. Step 6.d removes that frame. The match is one of
  // the four tests on the framed node: always, never, node kind, and an
  // element local name. Steps 6.b and 6.c (evaluate Expression,
  // ToBoolean of a general value) are not this predicate. There is no
  // expression evaluator and no CallMethod. For XML, ToXMLList is the
  // one-item list from §10.4. Targets are not stored. Each match is
  // [[Append]] in list order. Any other base type throws.
  //
  // order.(x > 1) is not one of the four tests.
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
}
