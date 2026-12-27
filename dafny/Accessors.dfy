// Accessors.dfy — ECMA-357 2nd Edition (December 2005) §11.2.3 and §11.2.4.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// The base is already XML or XMLList. A plain name is §10.6.1 step 3,
// new QName(s), and the walk uses that constructor's uri. Because
// Convert.dfy proves non-canonical numeric spellings ("1.0", "0x10", "1e2")
// can never equal ToString(ToUint32(s)), they resolve cleanly as plain names
// with zero string residue. Boolean, Number, and Object property names stay
// outside NameInput (Boolean/Number throw TypeError).
//
// For §11.2.4 filtering predicates:
// - FilterTest / FilterAccessor / FramedChildEquals preserve the legacy
//   four-test + child-equals surface.
// - FilterExpr / EvalFilterExpr / FilterAccessorExpr generalize this to a
//   verified compositional predicate AST supporting boolean connectives
//   (!, &&, ||), multi-step child/attribute paths (including qualified steps),
//   string equality/inequality (§11.5.1 step 4), signed integer equality and
//   relational comparisons (<, <=, >, >= per ECMA-262 §11.8.5 / §7.1.4.1.1),
//   path length() comparisons, hasOwnProperty, localName, and nodeKind,
//   while pushing/popping the §11.2.4 step 6.a/6.d WithXml frame on every item.
// Arbitrary ECMAScript expressions and CallMethod stay outside this model.

module E4XAccessors {

  import opened E4XTypes
  import opened E4XCore
  import opened E4XInternal
  import opened E4XConvert
  import opened E4XScope
  import E4XPrototype
  import E4XListPrototype

  // -------------------------------------------------------------------------
  // §11.2.3 XML descendant accessor
  //
  // The base is XML or XMLList. Any other type throws before the name is
  // read. [[Descendants]] step 1 is ToXMLName(P). The identifier production
  // passes the character string. "*" is QName(None, "*"), which is
  // ChildQuery("*", None). "@..." is an attribute name. A canonical uint32
  // integer is TypeError. Any other string (including "1.0", "0x10", "1e2")
  // is new QName(s): KeyFromName yields ChildQuery(localName, walked uri)
  // and QueryDescendants runs.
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

  datatype DescOutcome =
    | DescNodes(items: XMLList)
    | DescTypeError

  function KeyFromName(o: XmlNameOutcome): DescKeyResult
    ensures o.XmlNameQName? ==>
      KeyFromName(o) == DescKeyOk(ChildQuery(o.q.localName, o.q.uri))
    ensures o.XmlNameAttribute? ==>
      KeyFromName(o) == DescKeyOk(AttrQuery(o.name.localName, o.name.uri))
    ensures o.XmlNameTypeError? ==> KeyFromName(o).DescKeyTypeError?
    ensures KeyFromName(o).DescKeyOk? ==>
      (KeyFromName(o).key.ChildQuery? || KeyFromName(o).key.AttrQuery?)
  {
    match o
    case XmlNameTypeError => DescKeyTypeError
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
  // the outer uri. "*" ignores the chain. Non-canonical numeric spellings
  // ("1.0", "0x10", "1e2") resolve as plain names through the walked uri.
  // "0" stays TypeError.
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
    ensures DescendantsByIdent(base, "1.0", [CarriesDefault(ns)]) ==
      DescNodes(QueryDescendants(base, ChildQuery("1.0", Some(ns.uri))))
    ensures DescendantsByIdent(base, "0x10", [CarriesDefault(ns)]) ==
      DescNodes(QueryDescendants(base, ChildQuery("0x10", Some(ns.uri))))
    ensures DescendantsByIdent(base, "1e2", [CarriesDefault(ns)]) ==
      DescNodes(QueryDescendants(base, ChildQuery("1e2", Some(ns.uri))))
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

  // -------------------------------------------------------------------------
  // §11.2.4 Compositional verified filtering predicate DSL (FilterExpr)
  //
  // Spec: ECMA-357 2nd Edition §11.2.4 (XML Filtering Predicate Operator),
  //   §11.5.1 step 4 (Abstract Equality for XML/XMLList with String/Number),
  //   §9.1.1.1 / §9.2.1.1 ([[Get]]), §9.1.1.6 ([[HasProperty]]),
  //   §10.1.2 (ToString on XMLList);
  //   ECMA-262 §11.8.5 (Abstract Relational Comparison),
  //   §11.9.2 (!=), §7.1.4.1.1 (StringToNumber).
  //
  // Rationale: Generalizes FilterTest + FramedChildEquals to an inductive AST
  //   closed over boolean connectives (!, &&, ||), multi-step child/attribute
  //   paths (including qualified steps), string equality/inequality, signed
  //   integer equality and relational comparisons, path length() comparisons,
  //   hasOwnProperty, nodeKind, and localName. Each item evaluation pushes
  //   WithXml(item) on the scope chain (§11.2.4 step 6.a) and pops it on exit
  //   (§11.2.4 step 6.d) without perturbing GetDefaultNamespace.
  //
  // Deviation: Relational comparisons parse signed decimal integers (plus
  //   empty/whitespace -> 0 per ECMA-262 §7.1.4.1.1); non-integer floats and
  //   arbitrary ECMAScript expressions / CallMethod remain outside the DSL.
  // -------------------------------------------------------------------------
  datatype FilterStep =
    | StepChild(localName: string, uri: Option<string>)
    | StepAttr(localName: string, uri: Option<string>)

  function FilterStepKey(step: FilterStep): XMLPropertyKey
    ensures FilterStepKey(step).ChildQuery? || FilterStepKey(step).AttrQuery?
  {
    match step
    case StepChild(ln, uri) => ChildQuery(ln, uri)
    case StepAttr(ln, uri) => AttrQuery(ln, uri)
  }

  function EvalFilterPath(items: XMLList, path: seq<FilterStep>): XMLList
    requires WellFormedList(items)
    ensures WellFormedList(EvalFilterPath(items, path))
    ensures |path| == 0 ==> EvalFilterPath(items, path) == items
    decreases |path|
  {
    if |path| == 0 then items
    else
      var next := E4XListPrototype.Get(items, FilterStepKey(path[0]));
      EvalFilterPath(next, path[1..])
  }

  datatype RelOp =
    | RelEq
    | RelNe
    | RelLt
    | RelLe
    | RelGt
    | RelGe

  function EvalRelOp(op: RelOp, a: int, b: int): bool {
    match op
    case RelEq => a == b
    case RelNe => a != b
    case RelLt => a < b
    case RelLe => a <= b
    case RelGt => a > b
    case RelGe => a >= b
  }

  predicate IsXmlSpace(c: char) {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
  }

  function TrimLeftSpace(s: string): string
    ensures |TrimLeftSpace(s)| <= |s|
    decreases |s|
  {
    if |s| == 0 then ""
    else if IsXmlSpace(s[0]) then TrimLeftSpace(s[1..])
    else s
  }

  function TrimRightSpace(s: string): string
    ensures |TrimRightSpace(s)| <= |s|
    decreases |s|
  {
    if |s| == 0 then ""
    else if IsXmlSpace(s[|s| - 1]) then TrimRightSpace(s[..|s| - 1])
    else s
  }

  function TrimXmlSpace(s: string): string
    ensures |TrimXmlSpace(s)| <= |s|
  {
    TrimRightSpace(TrimLeftSpace(s))
  }

  predicate AllDecDigits(s: string) {
    |s| > 0 && forall i | 0 <= i < |s| :: '0' <= s[i] <= '9'
  }

  datatype IntParse =
    | IntNone
    | IntSome(n: int)

  // ECMA-262 §7.1.4.1.1 StringToNumber (signed decimal integer subset).
  // Empty / whitespace-only string parses as 0; optional '+'/'-' followed by
  // one or more ASCII digits parses to its exact integer value; all other
  // strings yield IntNone (analogous to NaN).
  function ParseSignedInt(s: string): IntParse {
    var t := TrimXmlSpace(s);
    if |t| == 0 then IntSome(0)
    else if t[0] == '-' then
      if AllDecDigits(t[1..]) then IntSome(-(ParseNat(t[1..]) as int))
      else IntNone
    else if t[0] == '+' then
      if AllDecDigits(t[1..]) then IntSome(ParseNat(t[1..]) as int)
      else IntNone
    else if AllDecDigits(t) then
      IntSome(ParseNat(t) as int)
    else
      IntNone
  }

  function IntToString(n: int): string
    ensures |IntToString(n)| >= 1
  {
    if n < 0 then "-" + NatToDecString((-n) as nat)
    else NatToDecString(n as nat)
  }

  datatype FilterExpr =
    | FTrue
    | FFalse
    | FKind(k: NodeKind)
    | FLocalName(localName: string)
    | FNot(inner: FilterExpr)
    | FAnd(left: FilterExpr, right: FilterExpr)
    | FOr(left: FilterExpr, right: FilterExpr)
    | FPathEqString(path: seq<FilterStep>, s: string)
    | FPathCmpInt(path: seq<FilterStep>, op: RelOp, n: int)
    | FPathLengthCmp(path: seq<FilterStep>, op: RelOp, n: int)
    | FHasOwn(key: XMLPropertyKey)

  predicate EvalFilterExpr(chain: ScopeChain, expr: FilterExpr)
    requires |chain| >= 1 && chain[0].WithXml?
    requires WellFormed(chain[0].node)
    decreases expr
  {
    var node := chain[0].node;
    match expr
    case FTrue => true
    case FFalse => false
    case FKind(k) => node.kind == k
    case FLocalName(localName) => ElementNamed(node, localName)
    case FNot(inner) => !EvalFilterExpr(chain, inner)
    case FAnd(left, right) =>
      EvalFilterExpr(chain, left) && EvalFilterExpr(chain, right)
    case FOr(left, right) =>
      EvalFilterExpr(chain, left) || EvalFilterExpr(chain, right)
    case FPathEqString(path, s) =>
      var got := EvalFilterPath([node], path);
      |got| == 1 && Contains(got[0], ArgString(s))
    case FPathCmpInt(path, op, n) =>
      var got := EvalFilterPath([node], path);
      if op.RelEq? then
        |got| == 1 && Contains(got[0], ArgString(IntToString(n)))
      else if op.RelNe? then
        !(|got| == 1 && Contains(got[0], ArgString(IntToString(n))))
      else
        var parsed := ParseSignedInt(ToStringList(got));
        parsed.IntSome? && EvalRelOp(op, parsed.n, n)
    case FPathLengthCmp(path, op, n) =>
      var got := EvalFilterPath([node], path);
      EvalRelOp(op, |got|, n)
    case FHasOwn(key) =>
      HasProperty(node, key)
  }

  function FilterItemsByExpr(chain: ScopeChain, items: XMLList, expr: FilterExpr): XMLList
    requires WellFormedList(items)
    ensures WellFormedList(FilterItemsByExpr(chain, items, expr))
    ensures |items| == 0 ==> FilterItemsByExpr(chain, items, expr) == []
    decreases |items|
  {
    if |items| == 0 then []
    else
      WellFormedListDrop(items);
      assert WellFormed(items[0]);
      assert WellFormedList([items[0]]);
      var pushed := PushWithFrame(chain, items[0]);
      var kept := EvalFilterExpr(pushed, expr);
      var restored := PopScopeFrame(pushed);
      assert restored == chain;
      assert GetDefaultNamespace(pushed) == GetDefaultNamespace(chain);
      var rest := FilterItemsByExpr(chain, items[1..], expr);
      if kept then
        ConcatWellFormed([items[0]], rest);
        [items[0]] + rest
      else rest
  }

  function FilterAccessorExpr(
    chain: ScopeChain,
    base: FilterBase,
    expr: FilterExpr
  ): FilterOutcome
    requires FilterWellFormed(base)
    ensures base.FilterOther? ==>
      FilterAccessorExpr(chain, base, expr) == FilterTypeError
    ensures FilterAccessorExpr(chain, base, expr).FilterNodes? ==>
      WellFormedList(FilterAccessorExpr(chain, base, expr).items)
    ensures !base.FilterOther? && base.FilterXml? ==>
      FilterAccessorExpr(chain, base, expr) ==
        FilterNodes(FilterItemsByExpr(chain, [base.node], expr))
    ensures !base.FilterOther? && base.FilterList? ==>
      FilterAccessorExpr(chain, base, expr) ==
        FilterNodes(FilterItemsByExpr(chain, base.items, expr))
  {
    if base.FilterOther? then FilterTypeError
    else if base.FilterXml? then
      var listed := ToXMLListDispatch(ToXmlListXml(base.node));
      assert listed == ToXmlListValue([base.node]);
      FilterNodes(FilterItemsByExpr(chain, listed.items, expr))
    else
      var listed := ToXMLListDispatch(ToXmlListItems(base.items));
      assert listed == ToXmlListValue(base.items);
      FilterNodes(FilterItemsByExpr(chain, listed.items, expr))
  }

  function LiftFilterTest(test: FilterTest): FilterExpr {
    match test
    case FilterTrue => FTrue
    case FilterFalse => FFalse
    case FilterKind(k) => FKind(k)
    case FilterLocalName(ln) => FLocalName(ln)
  }

  // FilterExpr strictly generalizes FilterTest on every well-formed node.
  lemma FilterExprMatchesFilterTest(chain: ScopeChain, items: XMLList, test: FilterTest)
    requires WellFormedList(items)
    ensures FilterItemsByExpr(chain, items, LiftFilterTest(test)) ==
      FilterItems(chain, items, test)
    decreases |items|
  {
    if |items| >= 1 {
      WellFormedListDrop(items);
      var pushed := PushWithFrame(chain, items[0]);
      assert EvalFilterExpr(pushed, LiftFilterTest(test)) == Holds(test, items[0]);
      FilterExprMatchesFilterTest(chain, items[1..], test);
    }
  }

  // Single-step FPathEqString agrees identically with FramedChildEquals.
  lemma FilterExprMatchesFramedChildEquals(
    chain: ScopeChain,
    key: XMLPropertyKey,
    s: string
  )
    requires |chain| >= 1 && chain[0].WithXml?
    requires WellFormed(chain[0].node)
    requires key.ChildQuery?
    ensures EvalFilterExpr(chain, FPathEqString([StepChild(key.localName, key.uri)], s)) ==
      FramedChildEquals(chain, key, s)
  {
    var node := chain[0].node;
    var step := StepChild(key.localName, key.uri);
    assert FilterStepKey(step) == key;
    assert [node][1..] == [];
    assert E4XListPrototype.Get([], key) == [];
    assert E4XListPrototype.Get([node], key) == Get(node, key) + E4XListPrototype.Get([], key);
    assert E4XListPrototype.Get([node], key) == Get(node, key);
    assert [step][1..] == [];
    assert EvalFilterPath([node], [step]) == Get(node, key);
  }

  // Boolean algebra laws for FilterExpr (De Morgan, double negation, constants).
  lemma FilterExprBooleanAlgebra(chain: ScopeChain, a: FilterExpr, b: FilterExpr)
    requires |chain| >= 1 && chain[0].WithXml?
    requires WellFormed(chain[0].node)
    ensures EvalFilterExpr(chain, FNot(FAnd(a, b))) ==
      EvalFilterExpr(chain, FOr(FNot(a), FNot(b)))
    ensures EvalFilterExpr(chain, FNot(FOr(a, b))) ==
      EvalFilterExpr(chain, FAnd(FNot(a), FNot(b)))
    ensures EvalFilterExpr(chain, FNot(FNot(a))) == EvalFilterExpr(chain, a)
    ensures EvalFilterExpr(chain, FNot(FTrue)) == EvalFilterExpr(chain, FFalse)
  {
  }

  // Scope frame push/pop and outer-chain invariance for FilterItemsByExpr.
  lemma FilterExprPopsEachItem(
    chain: ScopeChain,
    other: ScopeChain,
    items: XMLList,
    expr: FilterExpr
  )
    requires WellFormedList(items)
    ensures FilterItemsByExpr(chain, items, expr) == FilterItemsByExpr(other, items, expr)
    ensures |items| >= 1 ==>
      var pushed := PushWithFrame(chain, items[0]);
      pushed[0] == WithXml(items[0]) &&
      !pushed[0].CarriesDefault? &&
      PopScopeFrame(pushed) == chain &&
      GetDefaultNamespace(pushed) == GetDefaultNamespace(chain)
    decreases |items|
  {
    if |items| >= 1 {
      WellFormedListDrop(items);
      FilterExprFrameOnly(PushWithFrame(chain, items[0]), PushWithFrame(other, items[0]), expr);
      FilterExprPopsEachItem(chain, other, items[1..], expr);
    }
  }

  lemma FilterExprFrameOnly(chain: ScopeChain, other: ScopeChain, expr: FilterExpr)
    requires |chain| >= 1 && chain[0].WithXml?
    requires |other| >= 1 && other[0] == chain[0]
    requires WellFormed(chain[0].node)
    ensures EvalFilterExpr(chain, expr) == EvalFilterExpr(other, expr)
    decreases expr
  {
    match expr
    case FNot(inner) => FilterExprFrameOnly(chain, other, inner);
    case FAnd(l, r) =>
      FilterExprFrameOnly(chain, other, l);
      FilterExprFrameOnly(chain, other, r);
    case FOr(l, r) =>
      FilterExprFrameOnly(chain, other, l);
      FilterExprFrameOnly(chain, other, r);
    case _ =>
  }

  lemma FilterExprIntParseExamples()
    ensures ParseSignedInt("") == IntSome(0)
    ensures ParseSignedInt("  ") == IntSome(0)
    ensures ParseSignedInt(" 42 ") == IntSome(42)
    ensures ParseSignedInt("-7") == IntSome(-7)
    ensures ParseSignedInt("+0") == IntSome(0)
    ensures ParseSignedInt("abc") == IntNone
    ensures IntToString(0) == "0"
    ensures IntToString(42) == "42"
    ensures IntToString(-7) == "-7"
  {
    assert TrimLeftSpace("  ") == "";
    assert TrimLeftSpace(" 42 ") == "42 ";
    assert TrimRightSpace("42 ") == "42";
    assert "42"[..1] == "4" && ParseNat("42") == 42;
    assert "-7"[1..] == "7" && ParseNat("7") == 7;
    assert "+0"[1..] == "0" && ParseNat("0") == 0;
    assert TrimXmlSpace("abc") == "abc" && !AllDecDigits("abc");
    assert NatToDecString(42) == "42";
    assert NatToDecString(7) == "7";
  }

  // -------------------------------------------------------------------------
  // §13.4.4.6 XML.prototype.child(propertyName) &
  // §13.5.4.4 XMLList.prototype.child(propertyName) — full numeric + named
  //
  // Spec: ECMA-357 2nd Edition §13.4.4.6 & §13.5.4.4.
  // Step 1: If propertyName is a canonical uint32 string (ToString(ToUint32(P))
  //   == P, i.e., IsNonNegativeIntString), index into [[Get]](x, "*").
  // Step 2: Otherwise resolve name = ToXMLName(propertyName) and return
  //   [[Get]](x, name).
  // Rationale: Closes the §13.4.4.6 / §13.5.4.4 step 2 gap (plain names via
  //   GetDefaultNamespace, "*", "@attr", and QName) while keeping ChildIndex /
  //   ChildIndexList intact.
  // Deviation: None for string/QName/XML/XMLList NameInput values.
  // -------------------------------------------------------------------------
  datatype ChildOutcome =
    | ChildNodes(items: XMLList)
    | ChildTypeError

  function ChildByName(x: XMLNode, v: NameInput, chain: ScopeChain := []): ChildOutcome
    requires WellFormed(x)
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures ChildByName(x, v, chain).ChildNodes? ==>
      WellFormedList(ChildByName(x, v, chain).items)
    ensures v.StringName? && IsNonNegativeIntString(v.s) ==>
      ChildByName(x, v, chain) == ChildNodes(ChildIndex(x, v.s))
  {
    if v.StringName? && IsNonNegativeIntString(v.s) then
      ChildNodes(ChildIndex(x, v.s))
    else
      match ToXMLName(v, chain)
      case XmlNameTypeError => ChildTypeError
      case XmlNameQName(q) => ChildNodes(Get(x, ChildQuery(q.localName, q.uri)))
      case XmlNameAttribute(a) => ChildNodes(Get(x, AttrQuery(a.localName, a.uri)))
  }

  function ChildListByName(list: XMLList, v: NameInput, chain: ScopeChain := []): ChildOutcome
    requires WellFormedList(list)
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures ChildListByName(list, v, chain).ChildNodes? ==>
      WellFormedList(ChildListByName(list, v, chain).items)
    ensures v.StringName? && IsNonNegativeIntString(v.s) ==>
      ChildListByName(list, v, chain) == ChildNodes(ChildIndexList(list, v.s))
  {
    if v.StringName? && IsNonNegativeIntString(v.s) then
      ChildNodes(ChildIndexList(list, v.s))
    else
      match ToXMLName(v, chain)
      case XmlNameTypeError => ChildTypeError
      case XmlNameQName(q) =>
        ChildNodes(E4XListPrototype.Get(list, ChildQuery(q.localName, q.uri)))
      case XmlNameAttribute(a) =>
        ChildNodes(E4XListPrototype.Get(list, AttrQuery(a.localName, a.uri)))
  }

  // -------------------------------------------------------------------------
  // §13.4.4.4 XML.prototype.attribute(attributeName) &
  // §13.5.4.2 XMLList.prototype.attribute(attributeName) — full NameInput
  //
  // Spec: ECMA-357 2nd Edition §13.4.4.4 & §13.5.4.2.
  // Step 1: Let name = ToAttributeName(attributeName) (via ToAttributeNameDispatch).
  // Step 2: Return [[Get]](x, name).
  // Rationale: Supports QName arguments (preserving concrete or null namespace
  //   URI) in addition to strings, while keeping Prototype.attribute intact.
  // Deviation: None for in-scope NameInput values.
  // -------------------------------------------------------------------------
  datatype AttrLookupOutcome =
    | AttrLookupNodes(items: XMLList)
    | AttrLookupTypeError

  function AttributeByName(x: XMLNode, v: NameInput): AttrLookupOutcome
    requires WellFormed(x)
    requires NameInputWellFormed(v)
    ensures AttributeByName(x, v).AttrLookupNodes? ==>
      WellFormedList(AttributeByName(x, v).items) &&
      (forall i | 0 <= i < |AttributeByName(x, v).items| ::
        AttributeByName(x, v).items[i].kind == Attribute)
    ensures v.QNameName? ==>
      AttributeByName(x, v) ==
        AttrLookupNodes(Get(x, AttrQuery(v.q.localName, v.q.uri)))
  {
    match ToAttributeNameDispatch(v)
    case AttrTypeError => AttrLookupTypeError
    case AttrValue(q) => AttrLookupNodes(Get(x, AttrQuery(q.localName, q.uri)))
  }

  function ListAttributeByName(list: XMLList, v: NameInput): AttrLookupOutcome
    requires WellFormedList(list)
    requires NameInputWellFormed(v)
    ensures ListAttributeByName(list, v).AttrLookupNodes? ==>
      WellFormedList(ListAttributeByName(list, v).items) &&
      (forall i | 0 <= i < |ListAttributeByName(list, v).items| ::
        ListAttributeByName(list, v).items[i].kind == Attribute)
    ensures v.QNameName? ==>
      ListAttributeByName(list, v) ==
        AttrLookupNodes(E4XListPrototype.Get(list, AttrQuery(v.q.localName, v.q.uri)))
  {
    match ToAttributeNameDispatch(v)
    case AttrTypeError => AttrLookupTypeError
    case AttrValue(q) =>
      AttrLookupNodes(E4XListPrototype.Get(list, AttrQuery(q.localName, q.uri)))
  }

  lemma ChildAndAttributeNameSpec(x: XMLNode, ns: Namespace)
    requires WellFormed(x)
    ensures ChildByName(x, StringName("0"), [CarriesDefault(ns)]) ==
      ChildNodes(ChildIndex(x, "0"))
    ensures ChildByName(x, StringName("*"), [CarriesDefault(ns)]) ==
      ChildNodes(Get(x, ChildQuery("*", None)))
    ensures ChildByName(x, StringName("item"), [CarriesDefault(ns)]) ==
      ChildNodes(Get(x, ChildQuery("item", Some(ns.uri))))
    ensures ChildByName(x, QNameName(QName(Some("urn:a"), "item")), []) ==
      ChildNodes(Get(x, ChildQuery("item", Some("urn:a"))))
    ensures AttributeByName(x, QNameName(QName(Some("urn:a"), "id"))) ==
      AttrLookupNodes(Get(x, AttrQuery("id", Some("urn:a"))))
    ensures AttributeByName(x, QNameName(QName(None, "id"))) ==
      AttrLookupNodes(Get(x, AttrQuery("id", None)))
  {
    NameSpellingSplit();
    assert IsNonNegativeIntString("0");
    assert !IsNonNegativeIntString("*");
    assert !IsNonNegativeIntString("item");
    var chain := [CarriesDefault(ns)];
    assert HasDefault(chain);
    assert GetDefaultNamespace(chain) == GotDefault(ns);
  }

  // -------------------------------------------------------------------------
  // §13.4.4.13 XML.prototype.elements([name]) &
  // §13.5.4.11 XMLList.prototype.elements([name]) — full ToXMLName + QName
  //
  // Spec: ECMA-357 2nd Edition §13.4.4.13 & §13.5.4.11.
  // Step 1: Omitted name defaults to "*" (caller passes StringName("*")).
  // Step 2: Let name = ToXMLName(name). Canonical uint32 strings throw
  //   TypeError; AttributeName matches no elements (returns []).
  // Step 4: Keep only Element children where (localName == "*" || localName ==
  //   c.localName) && (uri == None || uri == c.uri).
  // Rationale: Closes QName and default-namespace matching for elements() while
  //   keeping Prototype.elements intact for legacy callers.
  // Deviation: None for string/QName/XML/XMLList NameInput values.
  // -------------------------------------------------------------------------
  function FilterElementsByQName(
    cs: seq<XMLNode>, localName: string, uri: Option<string>
  ): XMLList
    requires forall i | 0 <= i < |cs| :: WellFormed(cs[i])
    ensures WellFormedList(FilterElementsByQName(cs, localName, uri))
    ensures forall i | 0 <= i < |FilterElementsByQName(cs, localName, uri)| ::
      FilterElementsByQName(cs, localName, uri)[i].kind == Element
    ensures |FilterElementsByQName(cs, localName, uri)| <= |cs|
    decreases cs
  {
    if |cs| == 0 then []
    else
      var c := cs[0];
      var rest := FilterElementsByQName(cs[1..], localName, uri);
      if c.kind == Element && c.name.Some? &&
         (localName == "*" || c.name.value.localName == localName) &&
         (uri.None? || c.name.value.uri == uri) then
        [c] + rest
      else rest
  }

  function ElementsByName(x: XMLNode, v: NameInput, chain: ScopeChain := []): ChildOutcome
    requires WellFormed(x)
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures ElementsByName(x, v, chain).ChildNodes? ==>
      WellFormedList(ElementsByName(x, v, chain).items) &&
      (forall i | 0 <= i < |ElementsByName(x, v, chain).items| ::
        ElementsByName(x, v, chain).items[i].kind == Element)
  {
    match ToXMLName(v, chain)
    case XmlNameTypeError => ChildTypeError
    case XmlNameAttribute(_) => ChildNodes([])
    case XmlNameQName(q) =>
      if x.kind != Element then ChildNodes([])
      else ChildNodes(FilterElementsByQName(x.children, q.localName, q.uri))
  }

  function ElementsListFromQName(list: XMLList, localName: string, uri: Option<string>): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(ElementsListFromQName(list, localName, uri))
    ensures forall i | 0 <= i < |ElementsListFromQName(list, localName, uri)| ::
      ElementsListFromQName(list, localName, uri)[i].kind == Element
    decreases |list|
  {
    if |list| == 0 then []
    else
      WellFormedListDrop(list);
      var hd := if list[0].kind != Element then []
                else FilterElementsByQName(list[0].children, localName, uri);
      var tl := ElementsListFromQName(list[1..], localName, uri);
      ConcatWellFormed(hd, tl);
      hd + tl
  }

  function ListElementsByName(list: XMLList, v: NameInput, chain: ScopeChain := []): ChildOutcome
    requires WellFormedList(list)
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures ListElementsByName(list, v, chain).ChildNodes? ==>
      WellFormedList(ListElementsByName(list, v, chain).items) &&
      (forall i | 0 <= i < |ListElementsByName(list, v, chain).items| ::
        ListElementsByName(list, v, chain).items[i].kind == Element)
  {
    match ToXMLName(v, chain)
    case XmlNameTypeError => ChildTypeError
    case XmlNameAttribute(_) => ChildNodes([])
    case XmlNameQName(q) => ChildNodes(ElementsListFromQName(list, q.localName, q.uri))
  }

  // -------------------------------------------------------------------------
  // §13.4.4.28 XML.prototype.processingInstructions([name]) &
  // §13.5.4.18 XMLList.prototype.processingInstructions([name]) — full ToXMLName
  //
  // Spec: ECMA-357 2nd Edition §13.4.4.28 & §13.5.4.18.
  // Step 1: Omitted name defaults to "*".
  // Step 2: Let name = ToXMLName(name). Canonical uint32 strings throw
  //   TypeError; AttributeName matches no PIs (returns []).
  // Step 4: Keep PI children where localName == "*" || localName == pi.localName.
  // Rationale: Closes QName and ToXMLName validation on processingInstructions().
  // Deviation: None for string/QName/XML/XMLList NameInput values.
  // -------------------------------------------------------------------------
  function PIsByName(x: XMLNode, v: NameInput, chain: ScopeChain := []): ChildOutcome
    requires WellFormed(x)
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures PIsByName(x, v, chain).ChildNodes? ==>
      WellFormedList(PIsByName(x, v, chain).items) &&
      (forall i | 0 <= i < |PIsByName(x, v, chain).items| ::
        PIsByName(x, v, chain).items[i].kind == ProcessingInstruction)
  {
    match ToXMLName(v, chain)
    case XmlNameTypeError => ChildTypeError
    case XmlNameAttribute(_) => ChildNodes([])
    case XmlNameQName(q) =>
      ChildNodes(E4XPrototype.processingInstructions(x, q.localName))
  }

  function ListPIsByName(list: XMLList, v: NameInput, chain: ScopeChain := []): ChildOutcome
    requires WellFormedList(list)
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures ListPIsByName(list, v, chain).ChildNodes? ==>
      WellFormedList(ListPIsByName(list, v, chain).items) &&
      (forall i | 0 <= i < |ListPIsByName(list, v, chain).items| ::
        ListPIsByName(list, v, chain).items[i].kind == ProcessingInstruction)
  {
    match ToXMLName(v, chain)
    case XmlNameTypeError => ChildTypeError
    case XmlNameAttribute(_) => ChildNodes([])
    case XmlNameQName(q) =>
      ChildNodes(E4XListPrototype.processingInstructions(list, q.localName))
  }

  // -------------------------------------------------------------------------
  // §13.5.4 XMLList.prototype length-1 XML method forwarding
  //
  // Spec: ECMA-357 2nd Edition §13.5.4 (opening clause):
  //   "All properties and methods of XML objects are also available on XMLList
  //    objects containing only one XML object."
  // Rationale: Models the length-1 dispatch guard: |list| == 1 forwards to
  //   list[0]; any other length (0 or >= 2) returns SingleTypeError.
  // Deviation: None.
  // -------------------------------------------------------------------------
  datatype SingleOutcome<T> =
    | SingleValue(value: T)
    | SingleTypeError

  function SingleXmlItem(list: XMLList): SingleOutcome<XMLNode>
    requires WellFormedList(list)
    ensures |list| == 1 ==> SingleXmlItem(list) == SingleValue(list[0])
    ensures |list| != 1 ==> SingleXmlItem(list) == SingleTypeError
    ensures SingleXmlItem(list).SingleValue? ==> WellFormed(SingleXmlItem(list).value)
  {
    if |list| == 1 then SingleValue(list[0])
    else SingleTypeError
  }

  function SingleLocalName(list: XMLList): SingleOutcome<Option<string>>
    requires WellFormedList(list)
  {
    match SingleXmlItem(list)
    case SingleTypeError => SingleTypeError
    case SingleValue(x) => SingleValue(E4XPrototype.localName(x))
  }

  function SingleName(list: XMLList): SingleOutcome<Option<QName>>
    requires WellFormedList(list)
  {
    match SingleXmlItem(list)
    case SingleTypeError => SingleTypeError
    case SingleValue(x) => SingleValue(E4XPrototype.name(x))
  }

  function SingleNodeKind(list: XMLList): SingleOutcome<string>
    requires WellFormedList(list)
  {
    match SingleXmlItem(list)
    case SingleTypeError => SingleTypeError
    case SingleValue(x) => SingleValue(E4XPrototype.nodeKind(x))
  }

  lemma ElementsPIsAndSingleListSpec(x: XMLNode, ns: Namespace)
    requires WellFormed(x)
    ensures ElementsByName(x, StringName("0"), [CarriesDefault(ns)]) == ChildTypeError
    ensures ElementsByName(x, StringName("@id"), [CarriesDefault(ns)]) == ChildNodes([])
    ensures PIsByName(x, StringName("0"), [CarriesDefault(ns)]) == ChildTypeError
    ensures PIsByName(x, StringName("@id"), [CarriesDefault(ns)]) == ChildNodes([])
    ensures SingleXmlItem([x]) == SingleValue(x)
    ensures SingleXmlItem([]) == SingleTypeError
    ensures SingleXmlItem([x, x]) == SingleTypeError
  {
    NameSpellingSplit();
    assert IsNonNegativeIntString("0");
    assert StartsWithAt("@id") && !IsNonNegativeIntString("@id");
  }

  // -------------------------------------------------------------------------
  // §13.4.4.14 XML.prototype.hasOwnProperty(P) &
  // §13.5.4.12 XMLList.prototype.hasOwnProperty(P) — full ToXMLName
  //
  // Spec: ECMA-357 2nd Edition §13.4.4.14 & §13.5.4.12.
  // Step 1: Canonical uint32 indices query [[HasProperty]](NumericKey(i)):
  //   true iff i == 0 on XML (§9.1.1.6 step 1), or i < |list| on XMLList
  //   (§9.2.1.5 step 1). Any other name converts via ToXMLName(P): "@attr"
  //   queries AttrQuery; "*", plain strings (resolved through
  //   GetDefaultNamespace), and QNames query ChildQuery.
  // Step 2: Expando properties are outside the value model (false).
  // Deviation: None for string/QName/XML/XMLList NameInput values.
  // -------------------------------------------------------------------------
  datatype HasOwnOutcome =
    | HasOwnResult(ok: bool)
    | HasOwnTypeError

  function HasOwnPropertyByName(x: XMLNode, v: NameInput, chain: ScopeChain := []): HasOwnOutcome
    requires WellFormed(x)
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures v.StringName? && IsNonNegativeIntString(v.s) ==>
      HasOwnPropertyByName(x, v, chain) == HasOwnResult(ParseNat(v.s) == 0)
  {
    if v.StringName? && IsNonNegativeIntString(v.s) then
      HasOwnResult(HasProperty(x, NumericKey(ParseNat(v.s))))
    else
      match ToXMLName(v, chain)
      case XmlNameTypeError => HasOwnTypeError
      case XmlNameAttribute(q) =>
        HasOwnResult(HasProperty(x, AttrQuery(q.localName, q.uri)))
      case XmlNameQName(q) =>
        HasOwnResult(HasProperty(x, ChildQuery(q.localName, q.uri)))
  }

  function HasOwnPropertyListByName(list: XMLList, v: NameInput, chain: ScopeChain := []): HasOwnOutcome
    requires WellFormedList(list)
    requires NameInputWellFormed(v)
    requires NameNeedsDefault(v, chain)
    ensures v.StringName? && IsNonNegativeIntString(v.s) ==>
      HasOwnPropertyListByName(list, v, chain) == HasOwnResult(ParseNat(v.s) < |list|)
  {
    if v.StringName? && IsNonNegativeIntString(v.s) then
      HasOwnResult(E4XListPrototype.HasProperty(list, NumericKey(ParseNat(v.s))))
    else
      match ToXMLName(v, chain)
      case XmlNameTypeError => HasOwnTypeError
      case XmlNameAttribute(q) =>
        HasOwnResult(E4XListPrototype.HasProperty(list, AttrQuery(q.localName, q.uri)))
      case XmlNameQName(q) =>
        HasOwnResult(E4XListPrototype.HasProperty(list, ChildQuery(q.localName, q.uri)))
  }

  lemma HasOwnAndEnumerableSpec(x: XMLNode, list: XMLList, ns: Namespace)
    requires WellFormed(x) && WellFormedList(list)
    ensures HasOwnPropertyByName(x, StringName("0"), [CarriesDefault(ns)]) == HasOwnResult(true)
    ensures HasOwnPropertyByName(x, StringName("1"), [CarriesDefault(ns)]) == HasOwnResult(false)
    ensures HasOwnPropertyListByName(list, StringName("0"), [CarriesDefault(ns)]) == HasOwnResult(|list| > 0)
    ensures PropertyIsEnumerable(NumericKey(0))
    ensures !PropertyIsEnumerable(NumericKey(1))
    ensures PropertyIsEnumerableList(list, NumericKey(0)) == (|list| > 0)
  {
    assert IsNonNegativeIntString("0") && ParseNat("0") == 0;
    assert IsNonNegativeIntString("1") && ParseNat("1") == 1;
  }
}
