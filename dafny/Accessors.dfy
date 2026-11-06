// Accessors.dfy — ECMA-357 2nd Edition (December 2005) §11.2.3 and §11.2.4.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// The base is already XML or XMLList. A residue string does not become
// a ChildQuery. The filter predicate is a closed set of tests. with is
// not modeled.

module E4XAccessors {

  import opened E4XTypes
  import opened E4XInternal
  import opened E4XConvert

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
}
