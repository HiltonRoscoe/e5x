// Internal.dfy — ECMA-357 2nd Edition (December 2005) internal methods
// that the immutable XMLNode tree can express.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
// Namespaces: references/xml-names-10-3e.xml (Namespaces in XML 1.0 3rd Ed.)
//
// [[Parent]] is not a field of XMLNode. Clauses that walk or assign
// [[Parent]] ( [[Insert]] step 4, [[Replace]] step 5.a, [[Put]],
// [[ResolveValue]] for an empty XMLList, and childIndex ) are not defined
// here. inScopeNamespaces, namespace, and namespaceDeclarations for a
// null parent are in Names.dfy.
//
// Printed defects, followed as specified below:
//
//   §9.1.1.9 step 7 writes y[[Value]]. The parameter is V, and the overview
//   compares x with V. ContentEquals reads V.[[Value]].
//
//   §9.1.1.8 step 4.a reads n.localName. §9.3.1 gives AttributeName only
//   [[Name]]. Step 4.a therefore runs for a QName (ChildQuery). Attribute
//   matches are step 3 and the recursive call.
//
//   §9.2.1.6 step 3.f is blank in the 2nd edition. The 1st edition
//   (references/ECMA-357.pdf, June 2004) §9.2.1.6 step 4 stores an XML
//   value at x[i]. AppendXml follows that item update. [[TargetObject]] and
//   [[TargetProperty]] are not fields of seq<XMLNode>.
//
//   §9.2.1.9 step 2.b says "for i = 0 to x.[[Length]]". §7.1.3 includes the
//   end value. That index is missing. Object [[Get]] yields undefined, and
//   §11.5.1 step 3.d makes undefined == undefined, so the extra iteration
//   cannot fail. PairwiseXmlEqual compares 0 .. Length-1.

module E4XInternal {

  import opened E4XTypes
  import opened E4XCore
  import opened E4XPrototype
  import opened E4XSettings
  import opened E4XSerialise
  import E4XListPrototype
  import E4XNames

  // Element nesting depth. ToString / valueOf consume one unit of fuel
  // per element entered, so ElemDepth(x) is enough fuel for ToString(x).
  function ElemDepth(x: XMLNode): nat
    decreases x
  {
    if x.kind != Element then 0
    else 1 + MaxElemDepth(x.children)
  }

  function MaxElemDepth(cs: seq<XMLNode>): nat
    decreases cs
  {
    if |cs| == 0 then 0
    else
      var h := ElemDepth(cs[0]);
      var t := MaxElemDepth(cs[1..]);
      if h > t then h else t
  }

  lemma ConcatWellFormed(a: XMLList, b: XMLList)
    requires WellFormedList(a) && WellFormedList(b)
    ensures WellFormedList(a + b)
  {
    forall i | 0 <= i < |a + b| ensures WellFormed((a + b)[i]) {
      if i < |a| {
        assert (a + b)[i] == a[i];
      } else {
        assert (a + b)[i] == b[i - |a|];
      }
    }
  }

  // -------------------------------------------------------------------------
  // §9.1.1.5 [[DefaultValue]](hint)
  // The hint is ignored. The result is ToString(x) (§10.1.1 via ToString).
  // -------------------------------------------------------------------------
  function DefaultValue(x: XMLNode): string
    requires WellFormed(x)
  {
    ToString(x, ElemDepth(x))
  }

  // -------------------------------------------------------------------------
  // §10.1.2 ToString applied to the XMLList type.
  // §13.5.4.21 XMLList.prototype.toString() returns this value.
  //
  // Printed defects: step 1.b.i writes x[i], and step 2 writes ToXMLString(x).
  // The parameter is list. Both sites read list.
  //
  // Step 2 calls ToXMLString(list) (§10.2.2). This function concatenates the
  // subset ToXMLString of each item, the same serialiser XML ToString uses
  // when the node is complex. It does not call ToXMLStringList.
  // -------------------------------------------------------------------------
  lemma WellFormedListDrop(list: XMLList)
    requires WellFormedList(list) && |list| > 0
    ensures WellFormedList(list[1..])
  {
    forall i | 0 <= i < |list[1..]| ensures WellFormed(list[1..][i]) {
      assert list[1..][i] == list[i + 1];
    }
  }

  lemma WellFormedListSkipTwo(list: XMLList)
    requires WellFormedList(list) && |list| >= 2
    ensures WellFormedList(list[2..])
    ensures list[2..] == list[1..][1..]
  {
    WellFormedListDrop(list);
    WellFormedListDrop(list[1..]);
  }

  lemma MergedTextWellFormed(a: XMLNode, b: XMLNode)
    requires WellFormed(a) && WellFormed(b)
    requires a.kind == Text && b.kind == Text
    ensures WellFormed(a.(value := a.value + b.value))
    ensures (a.(value := a.value + b.value)).kind == Text
    ensures (a.(value := a.value + b.value)).value == a.value + b.value
  {
    var merged := a.(value := a.value + b.value);
    assert a.name.None? && a.children == [] && a.attributes == [] && a.inScopeNamespaces == [];
    assert merged.name == a.name && merged.children == a.children;
    assert merged.attributes == a.attributes && merged.inScopeNamespaces == a.inScopeNamespaces;
    assert merged.kind == Text;
  }

  function ToStringListSimple(list: XMLList): string
    requires WellFormedList(list)
    decreases |list|
  {
    if |list| == 0 then ""
    else
      WellFormedListDrop(list);
      var item := list[0];
      var piece :=
        if item.kind == Comment then ""
        else if item.kind == ProcessingInstruction then ""
        else ToString(item, ElemDepth(item));
      piece + ToStringListSimple(list[1..])
  }

  function ToStringListXml(list: XMLList): string
    requires WellFormedList(list)
    decreases |list|
  {
    if |list| == 0 then ""
    else
      WellFormedListDrop(list);
      ToXMLString(list[0]) + ToStringListXml(list[1..])
  }

  function ToStringList(list: XMLList): string
    requires WellFormedList(list)
    ensures |list| == 0 ==> ToStringList(list) == ""
  {
    if E4XListPrototype.hasSimpleContent(list) then ToStringListSimple(list)
    else ToStringListXml(list)
  }

  // §10.1.2 ToString applied to the XMLList type (full spec).
  // Spec: ECMA-357 2nd Edition §10.1.2.
  // Step 1: If list.hasSimpleContent(), concatenate ToString of each item
  //   that is not a comment or processing-instruction.
  // Step 2: Otherwise return ToXMLString(list) (§10.2.2 ToXMLStringList with
  //   active XMLSettings) when SerializableList(list), falling back to
  //   ToStringListXml only for non-serializable prototype nodes.
  // Rationale: Closes §10.1.2 step 2 while keeping legacy ToStringList intact.
  // Deviation: None for SerializableList inputs.
  function ToStringListFull(list: XMLList, opts: XMLSettings): string
    requires WellFormedList(list)
    ensures |list| == 0 ==> ToStringListFull(list, opts) == ""
  {
    if E4XListPrototype.hasSimpleContent(list) then ToStringListSimple(list)
    else if SerializableList(list) then ToXMLStringList(list, [], opts)
    else ToStringListXml(list)
  }

  lemma ToStringListFullUsesSpecSerialiser(list: XMLList, opts: XMLSettings)
    requires WellFormedList(list)
    ensures E4XListPrototype.hasSimpleContent(list) ==>
      ToStringListFull(list, opts) == ToStringListSimple(list)
    ensures !E4XListPrototype.hasSimpleContent(list) && SerializableList(list) ==>
      ToStringListFull(list, opts) == ToXMLStringList(list, [], opts)
  {
  }

  // -------------------------------------------------------------------------
  // §9.2.1.4 [[DefaultValue]](hint)
  // The hint is ignored. Step 1 returns ToString(list).
  // -------------------------------------------------------------------------
  function DefaultValueList(list: XMLList): string
    requires WellFormedList(list)
    ensures DefaultValueList(list) == ToStringList(list)
  {
    ToStringList(list)
  }

  // -------------------------------------------------------------------------
  // §9.1.1.7 [[DeepCopy]]()
  // Steps 1–6 rebuild [[Class]], [[Value]], [[Name]], [[InScopeNamespaces]],
  // attributes and children. [[Parent]] of the result is null because the
  // result is a root. Namespace and QName values are datatypes, so the copy
  // required by step 2.a is the value itself.
  // -------------------------------------------------------------------------
  function DeepCopy(x: XMLNode): XMLNode
    requires WellFormed(x)
    ensures WellFormed(DeepCopy(x))
    ensures DeepCopy(x) == x
    decreases x
  {
    XMLNode(
      x.kind,
      x.name,
      x.value,
      DeepCopySeq(x.children),
      DeepCopySeq(x.attributes),
      x.inScopeNamespaces)
  }

  function DeepCopySeq(s: seq<XMLNode>): seq<XMLNode>
    requires forall i | 0 <= i < |s| :: WellFormed(s[i])
    ensures DeepCopySeq(s) == s
    ensures WellFormedList(DeepCopySeq(s))
    decreases s
  {
    if |s| == 0 then []
    else [DeepCopy(s[0])] + DeepCopySeq(s[1..])
  }

  // §13.4.4.11 XML.prototype.copy() is [[DeepCopy]]().
  function Copy(x: XMLNode): XMLNode
    requires WellFormed(x)
    ensures Copy(x) == DeepCopy(x)
  {
    DeepCopy(x)
  }

  // -------------------------------------------------------------------------
  // §9.2.1.7 [[DeepCopy]]() and §13.5.4.9 XMLList.prototype.copy()
  //
  // Step 2 copies every internal property. [[TargetObject]] and
  // [[TargetProperty]] are not fields of seq<XMLNode>. Each item is
  // [[DeepCopy]] of that item. DeepCopy(x) == x, so the list equals its copy.
  // -------------------------------------------------------------------------
  function DeepCopyList(list: XMLList): XMLList
    requires WellFormedList(list)
    ensures DeepCopyList(list) == DeepCopySeq(list)
    ensures WellFormedList(DeepCopyList(list))
  {
    DeepCopySeq(list)
  }

  function CopyList(list: XMLList): XMLList
    requires WellFormedList(list)
    ensures CopyList(list) == DeepCopyList(list)
  {
    DeepCopyList(list)
  }

  // -------------------------------------------------------------------------
  // §9.1.1.4 [[DeleteByIndex]](P)
  // P is already a nat (ToUint32, and ToString(i) == P is the caller's check).
  // The spec returns true. This function returns the updated node. When
  // i >= [[Length]] the node is unchanged and the spec still returns true.
  // -------------------------------------------------------------------------
  function DeleteByIndex(x: XMLNode, i: nat): XMLNode
    requires WellFormed(x)
    ensures WellFormed(DeleteByIndex(x, i))
    ensures i >= |x.children| ==> DeleteByIndex(x, i) == x
    ensures i < |x.children| ==>
      DeleteByIndex(x, i).children == x.children[..i] + x.children[i + 1..]
  {
    if i >= |x.children| then x
    else
      var next := x.(children := x.children[..i] + x.children[i + 1..]);
      ChildRemovalWellFormed(x, i);
      next
  }

  lemma ChildRemovalWellFormed(x: XMLNode, i: nat)
    requires WellFormed(x)
    requires i < |x.children|
    ensures WellFormed(x.(children := x.children[..i] + x.children[i + 1..]))
  {
    match x.kind {
      case Attribute => assert x.children == [];
      case Text => assert x.children == [];
      case Comment => assert x.children == [];
      case ProcessingInstruction => assert x.children == [];
      case Element =>
        var next := x.(children := x.children[..i] + x.children[i + 1..]);
        forall j | 0 <= j < |next.children|
          ensures WellFormed(next.children[j]) && next.children[j].kind != Attribute
        {
          if j < i {
            assert next.children[j] == x.children[j];
          } else {
            assert next.children[j] == x.children[j + 1];
          }
        }
    }
  }

  // -------------------------------------------------------------------------
  // §9.1.1.8 [[Descendants]](P)
  // key is the result of ToXMLName (a QName or an AttributeName), not a
  // numeric index. [[Get]]'s numeric shortcut does not apply here.
  // -------------------------------------------------------------------------
  function Descendants(x: XMLNode, key: XMLPropertyKey): XMLList
    requires WellFormed(x)
    requires key.ChildQuery? || key.AttrQuery?
    ensures WellFormedList(Descendants(x, key))
    decreases x, 1, 0
  {
    var attrs :=
      if key.AttrQuery? then FilterAttrs(x.attributes, key.localName, key.uri)
      else [];
    var below := DescendantWalk(x, 0, key);
    ConcatWellFormed(attrs, below);
    attrs + below
  }

  function DescendantWalk(x: XMLNode, k: nat, key: XMLPropertyKey): XMLList
    requires WellFormed(x)
    requires k <= |x.children|
    requires key.ChildQuery? || key.AttrQuery?
    ensures WellFormedList(DescendantWalk(x, k, key))
    decreases x, 0, |x.children| - k
  {
    if k == |x.children| then []
    else
      var here := MatchChild(x.children[k], key);
      var deeper := Descendants(x.children[k], key);
      var rest := DescendantWalk(x, k + 1, key);
      ConcatWellFormed(here, deeper);
      ConcatWellFormed(here + deeper, rest);
      here + deeper + rest
  }

  // Step 4.a. AttributeName has no localName (§9.3.1), so an attribute
  // query does not append the child itself.
  function MatchChild(c: XMLNode, key: XMLPropertyKey): XMLList
    requires WellFormed(c) && c.kind != Attribute
    requires key.ChildQuery? || key.AttrQuery?
    ensures WellFormedList(MatchChild(c, key))
  {
    match key
    case AttrQuery(_, _) => []
    case NumericKey(_) => []
    case ChildQuery(localName, uri) =>
      if localName == "*" then FilterChildrenWildcard([c], uri)
      else FilterChildrenNamed([c], localName, uri)
  }

  // §13.4.4.12 XML.prototype.descendants([name])
  // Omitted name is "*". Some(key) is a name already passed through ToXMLName.
  function DescendantsMethod(x: XMLNode, name: Option<XMLPropertyKey>): XMLList
    requires WellFormed(x)
    requires name.Some? ==> name.value.ChildQuery? || name.value.AttrQuery?
    ensures WellFormedList(DescendantsMethod(x, name))
  {
    var key := if name.None? then ChildQuery("*", None) else name.value;
    Descendants(x, key)
  }

  // §9.2.1.8 XMLList [[Descendants]](P)
  // Only element items are queried. The items themselves are not appended.
  function ListDescendants(list: XMLList, key: XMLPropertyKey): XMLList
    requires WellFormedList(list)
    requires key.ChildQuery? || key.AttrQuery?
    ensures WellFormedList(ListDescendants(list, key))
    decreases |list|
  {
    if |list| == 0 then []
    else if list[0].kind != Element then ListDescendants(list[1..], key)
    else
      var dq := Descendants(list[0], key);
      var rest := ListDescendants(list[1..], key);
      if |dq| == 0 then rest
      else
        ConcatWellFormed(dq, rest);
        dq + rest
  }

  // -------------------------------------------------------------------------
  // §9.2.1.6 [[Append]](V) — item sequence only.
  // 1st edition step 4.d: x[i] = V when V is XML, then [[Length]] increases.
  // -------------------------------------------------------------------------
  function AppendXml(list: XMLList, v: XMLNode): XMLList
    requires WellFormedList(list) && WellFormed(v)
    ensures AppendXml(list, v) == list + [v]
    ensures WellFormedList(AppendXml(list, v))
  {
    ConcatWellFormed(list, [v]);
    list + [v]
  }

  function AppendList(list: XMLList, v: XMLList): XMLList
    requires WellFormedList(list) && WellFormedList(v)
    ensures |v| == 0 ==> AppendList(list, v) == list
    ensures |v| > 0 ==> AppendList(list, v) == list + v
    ensures WellFormedList(AppendList(list, v))
  {
    // Step 3.d: if n == 0, return. Otherwise steps 3.e and 4.
    if |v| == 0 then list
    else
      ConcatWellFormed(list, v);
      list + v
  }

  // -------------------------------------------------------------------------
  // §11.4.1 The addition operator, step 5.
  //
  // Both operands are XML or XMLList. Steps 6–9 are ToPrimitive, ToNumber,
  // and string concatenation. They are not defined here.
  //
  // Steps 5.b and 5.c write [[Append]](x) and [[Append]](y). Steps 2 and 4
  // bind left and right. The overview appends the left operand, then the
  // right. This function appends left, then right.
  // -------------------------------------------------------------------------
  datatype XmlAddend =
    | AddXml(node: XMLNode)
    | AddList(items: XMLList)

  predicate AddendWellFormed(a: XmlAddend) {
    match a
    case AddXml(node) => WellFormed(node)
    case AddList(items) => WellFormedList(items)
  }

  function AppendAddend(list: XMLList, v: XmlAddend): XMLList
    requires WellFormedList(list) && AddendWellFormed(v)
    ensures WellFormedList(AppendAddend(list, v))
  {
    match v
    case AddXml(node) => AppendXml(list, node)
    case AddList(items) => AppendList(list, items)
  }

  function XmlAddition(left: XmlAddend, right: XmlAddend): XMLList
    requires AddendWellFormed(left) && AddendWellFormed(right)
    ensures WellFormedList(XmlAddition(left, right))
  {
    AppendAddend(AppendAddend([], left), right)
  }

  // -------------------------------------------------------------------------
  // §11.3.2 typeof
  //
  // The XML row and the XMLList row both return "xml". The other rows of
  // the table are the ECMA-262 typeof table.
  // -------------------------------------------------------------------------
  datatype TypeofArg =
    | TypeofXml(node: XMLNode)
    | TypeofList(items: XMLList)

  function TypeofE4X(v: TypeofArg): string
    ensures TypeofE4X(v) == "xml"
  {
    match v
    case TypeofXml(_) => "xml"
    case TypeofList(_) => "xml"
  }

  // -------------------------------------------------------------------------
  // §13.4.3.10 [[HasInstance]](V)
  //
  // The overview states that x instanceof XML is true for an XML value and
  // for an XMLList value. Steps 5–6 walk [[Prototype]] and test joined
  // objects (ECMA-262 Edition 3 §13.1.2). Those steps are not re-encoded.
  // An argument that is XML or XMLList returns true. Any other argument
  // returns false.
  // -------------------------------------------------------------------------
  datatype HasInstanceArg =
    | HiXml(node: XMLNode)
    | HiList(items: XMLList)
    | HiOther

  function HasInstance(v: HasInstanceArg): bool
    ensures (v.HiXml? || v.HiList?) ==> HasInstance(v)
    ensures v.HiOther? ==> !HasInstance(v)
  {
    match v
    case HiOther => false
    case HiXml(_) => true
    case HiList(_) => true
  }

  // -------------------------------------------------------------------------
  // §13.5.4.2 XMLList.prototype.attribute(attributeName)
  //
  // 1. name = ToAttributeName(attributeName). The argument is already a string.
  // 2. Return list.[[Get]](name).
  // -------------------------------------------------------------------------
  function ListAttribute(list: XMLList, attributeName: string): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(ListAttribute(list, attributeName))
    ensures forall i | 0 <= i < |ListAttribute(list, attributeName)| ::
              ListAttribute(list, attributeName)[i].kind == Attribute
  {
    var name := E4XNames.ToAttributeName(attributeName);
    E4XListPrototype.Get(list, AttrQuery(name.localName, name.uri))
  }

  // -------------------------------------------------------------------------
  // §13.5.4.12 XMLList.prototype.hasOwnProperty(P)
  //
  // Step 1 is [[HasProperty]](P). Step 2 is an expando property of the
  // XMLList object. An XMLList value has none, the same reading as
  // §13.4.4.14 step 2 on an XML value. P is already an XMLPropertyKey.
  // -------------------------------------------------------------------------
  function HasOwnPropertyList(list: XMLList, key: XMLPropertyKey): bool
    requires WellFormedList(list)
    ensures HasOwnPropertyList(list, key) == E4XListPrototype.HasProperty(list, key)
  {
    E4XListPrototype.HasProperty(list, key)
  }

  // -------------------------------------------------------------------------
  // §13.5.4.19 XMLList.prototype.propertyIsEnumerable(P)
  //
  // Step 1 is true when ToNumber(P) is greater than or equal to 0 and less
  // than [[Length]]. A key that is already NumericKey(i) names that index.
  // A child or attribute key is not that number.
  // -------------------------------------------------------------------------
  function PropertyIsEnumerableList(list: XMLList, key: XMLPropertyKey): bool
    requires WellFormedList(list)
    ensures key.NumericKey? ==> PropertyIsEnumerableList(list, key) == (key.index < |list|)
    ensures !key.NumericKey? ==> !PropertyIsEnumerableList(list, key)
  {
    match key
    case NumericKey(i) => i < |list|
    case ChildQuery(_, _) => false
    case AttrQuery(_, _) => false
  }

  // -------------------------------------------------------------------------
  // §13.4.4.6 XML.prototype.child(propertyName), numeric branch
  //
  // Step 1 applies when ToString(ToUint32(propertyName)) == propertyName.
  // The argument is already a canonical digit string: IsNonNegativeIntString.
  // Any other spelling is step 2, which calls ToXMLName. That step is not
  // defined here.
  //
  // 1.a children = [[Get]](x, "*"). 1.b [[Get]](children, propertyName).
  // NumericKey on x itself is not this step: NumericKey(0) on an XML value
  // returns [x]. An out-of-range list [[Get]] returns [], which is the
  // empty XMLList step 1.c builds when the indexed get is undefined.
  // -------------------------------------------------------------------------
  function ChildIndex(x: XMLNode, propertyName: string): XMLList
    requires WellFormed(x)
    requires IsNonNegativeIntString(propertyName)
    ensures WellFormedList(ChildIndex(x, propertyName))
    ensures |ChildIndex(x, propertyName)| <= 1
    ensures ChildIndex(x, propertyName) ==
      E4XListPrototype.Get(Get(x, ChildQuery("*", None)), NumericKey(ParseNat(propertyName)))
  {
    var children := Get(x, ChildQuery("*", None));
    E4XListPrototype.Get(children, NumericKey(ParseNat(propertyName)))
  }

  // -------------------------------------------------------------------------
  // §13.5.4.4 XMLList.prototype.child(propertyName), numeric branch
  //
  // Each item is XML.child on the same canonical digit string. [[Append]]
  // runs only when that result is non-empty. m.[[TargetObject]] = list is
  // not stored. Step 2 of XML.child is not reached: propertyName already
  // passed the numeric test.
  // -------------------------------------------------------------------------
  function ChildIndexList(list: XMLList, propertyName: string): XMLList
    requires WellFormedList(list)
    requires IsNonNegativeIntString(propertyName)
    ensures WellFormedList(ChildIndexList(list, propertyName))
    ensures |ChildIndexList(list, propertyName)| <= |list|
    decreases |list|
  {
    if |list| == 0 then []
    else
      WellFormedListDrop(list);
      var r := ChildIndex(list[0], propertyName);
      var rest := ChildIndexList(list[1..], propertyName);
      if |r| == 0 then rest
      else
        ConcatWellFormed(r, rest);
        r + rest
  }

  // -------------------------------------------------------------------------
  // §9.1.1.9 [[Equals]](V)
  // Step 7 reads V.[[Value]] (the printed y[[Value]] names no parameter).
  // Step 8 is existence of a matching attribute, together with step 5's
  // equal counts. It is not a multiset bijection.
  // -------------------------------------------------------------------------
  predicate NamesEqual(a: Option<QName>, b: Option<QName>) {
    match (a, b)
    case (None, None) => true
    case (Some(qa), Some(qb)) =>
      qa.localName == qb.localName && qa.uri == qb.uri
    case (_, _) => false
  }

  predicate SameAttribute(a: XMLNode, b: XMLNode) {
    a.kind == Attribute && b.kind == Attribute
    && a.name.Some? && b.name.Some?
    && a.name.value.localName == b.name.value.localName
    && a.name.value.uri == b.name.value.uri
    && a.value == b.value
  }

  predicate AttributesCovered(xs: seq<XMLNode>, ys: seq<XMLNode>) {
    forall i | 0 <= i < |xs| ::
      exists j | 0 <= j < |ys| :: SameAttribute(xs[i], ys[j])
  }

  predicate ContentEquals(x: XMLNode, v: XMLNode)
    requires WellFormed(x) && WellFormed(v)
    decreases x
  {
    && x.kind == v.kind
    && NamesEqual(x.name, v.name)
    && |x.attributes| == |v.attributes|
    && |x.children| == |v.children|
    && x.value == v.value
    && AttributesCovered(x.attributes, v.attributes)
    && (forall i | 0 <= i < |x.children| ::
          ContentEquals(x.children[i], v.children[i]))
  }

  // §11.5.1 step 3.a, both sides XML.
  // Fuel is ElemDepth, which covers one valueOf descent per element.
  predicate XmlEqual(x: XMLNode, y: XMLNode)
    requires WellFormed(x) && WellFormed(y)
  {
    if ((x.kind == Text || x.kind == Attribute) && hasSimpleContent(y))
       || ((y.kind == Text || y.kind == Attribute) && hasSimpleContent(x))
    then ToString(x, ElemDepth(x)) == ToString(y, ElemDepth(y))
    else ContentEquals(x, y)
  }

  // §9.2.1.9. V is undefined, an XMLList, or an XML value.
  // §11.5.1 steps 4–13 (numbers, strings, booleans, ordinary objects) are
  // ECMA-262 and are not this predicate.
  datatype ListCompare =
    | CmpUndefined
    | CmpList(items: XMLList)
    | CmpXml(node: XMLNode)

  predicate PairwiseXmlEqual(a: XMLList, b: XMLList)
    requires WellFormedList(a) && WellFormedList(b)
    requires |a| == |b|
    decreases |a|
  {
    |a| == 0 || (XmlEqual(a[0], b[0]) && PairwiseXmlEqual(a[1..], b[1..]))
  }

  predicate ListEquals(x: XMLList, v: ListCompare)
    requires WellFormedList(x)
    requires v.CmpList? ==> WellFormedList(v.items)
    requires v.CmpXml? ==> WellFormed(v.node)
  {
    if v.CmpUndefined? && |x| == 0 then true
    else if v.CmpList? then
      |x| == |v.items| && PairwiseXmlEqual(x, v.items)
    else if |x| == 1 && v.CmpXml? then XmlEqual(x[0], v.node)
    else false
  }

  // §13.4.4.10 contains(value) is the comparison x == value (§11.5.1).
  // ArgXml is step 3.a. ArgList is step 2, [[Equals]] of that list.
  // ArgString is step 4 when this XML has simple content. ToString of a
  // string is that string. When this XML does not have simple content,
  // steps 5–13 do not apply to an XML value and a string, so step 13
  // returns false. Boolean, Number, Null, Undefined, and Object stay out.
  // §13.5.4.8 list contains returns true when some item compares equal.
  datatype ContainsArg =
    | ArgXml(node: XMLNode)
    | ArgList(items: XMLList)
    | ArgString(s: string)

  predicate Contains(x: XMLNode, value: ContainsArg)
    requires WellFormed(x)
    requires value.ArgXml? ==> WellFormed(value.node)
    requires value.ArgList? ==> WellFormedList(value.items)
  {
    match value
    case ArgXml(node) => XmlEqual(x, node)
    case ArgList(items) => ListEquals(items, CmpXml(x))
    case ArgString(s) => hasSimpleContent(x) && ToString(x, ElemDepth(x)) == s
  }

  predicate ListContains(list: XMLList, value: ContainsArg)
    requires WellFormedList(list)
    requires value.ArgXml? ==> WellFormed(value.node)
    requires value.ArgList? ==> WellFormedList(value.items)
    decreases |list|
  {
    |list| != 0 && (Contains(list[0], value) || ListContains(list[1..], value))
  }

  // §9.1.1.10 [[ResolveValue]]() returns this XML object.
  function ResolveValue(x: XMLNode): XMLNode
    ensures ResolveValue(x) == x
  {
    x
  }

  // §13.4.4.30. ToString(P) == "0". NumericKey(0) is that canonical index.
  predicate PropertyIsEnumerable(key: XMLPropertyKey) {
    key == NumericKey(0)
  }

  // §13.4.4.14 for an XML instance. Step 1 is [[HasProperty]].
  // Step 2 looks for an own property named ToString(P). An XMLNode value
  // has no expando properties, and the XML prototype object is not an XMLNode,
  // so step 2 is false here.
  predicate HasOwnPropertyInstance(x: XMLNode, key: XMLPropertyKey)
    requires WellFormed(x)
  {
    HasProperty(x, key)
  }

  // -------------------------------------------------------------------------
  // §13.4.4.26 XML.prototype.normalize()
  //
  // The spec mutates x and returns x. XMLNode is immutable, so the result
  // is the normalized tree. The loop walks integer properties, which are
  // children. Attributes stay as they are. A non-element has no children,
  // so the loop does not run.
  // Adjacent text nodes are concatenated from left to right. An empty text
  // node is removed. Element children are normalized. Any other child is kept.
  // -------------------------------------------------------------------------
  predicate GoodChildren(cs: seq<XMLNode>) {
    forall j | 0 <= j < |cs| :: WellFormed(cs[j]) && cs[j].kind != Attribute
  }

  function NodeSize(x: XMLNode): nat
    ensures NodeSize(x) >= 1
    decreases x
  {
    1 + ChildrenSize(x.children)
  }

  function ChildrenSize(cs: seq<XMLNode>): nat
    decreases cs
  {
    if |cs| == 0 then 0
    else NodeSize(cs[0]) + ChildrenSize(cs[1..])
  }

  function Normalize(x: XMLNode): XMLNode
    requires WellFormed(x)
    ensures WellFormed(Normalize(x))
    ensures Normalize(x).kind == x.kind
    ensures x.kind != Element ==> Normalize(x) == x
    decreases NodeSize(x), 0
  {
    if x.kind != Element then x
    else
      var kids := NormalizeChildren(x.children);
      x.(children := kids)
  }

  function NormalizeChildren(cs: seq<XMLNode>): seq<XMLNode>
    requires GoodChildren(cs)
    ensures GoodChildren(NormalizeChildren(cs))
    decreases ChildrenSize(cs), 1
  {
    if |cs| == 0 then []
    else if cs[0].kind == Element then
      [Normalize(cs[0])] + NormalizeChildren(cs[1..])
    else if cs[0].kind == Text then
      NormalizeText(cs)
    else
      [cs[0]] + NormalizeChildren(cs[1..])
  }

  function NormalizeText(cs: seq<XMLNode>): seq<XMLNode>
    requires |cs| > 0 && cs[0].kind == Text && GoodChildren(cs)
    ensures GoodChildren(NormalizeText(cs))
    decreases ChildrenSize(cs), 0
  {
    if |cs| > 1 && cs[1].kind == Text then
      var merged := cs[0].(value := cs[0].value + cs[1].value);
      var cs1 := [merged] + cs[2..];
      assert cs[0].children == [] && cs[1].children == [];
      assert merged.children == [];
      assert NodeSize(merged) == 1;
      assert ChildrenSize(cs) ==
        NodeSize(cs[0]) + NodeSize(cs[1]) + ChildrenSize(cs[2..]);
      assert ChildrenSize(cs1) == NodeSize(merged) + ChildrenSize(cs[2..]);
      assert ChildrenSize(cs1) < ChildrenSize(cs);
      NormalizeText(cs1)
    else if |cs[0].value| == 0 then
      NormalizeChildren(cs[1..])
    else
      [cs[0]] + NormalizeChildren(cs[1..])
  }

  // -------------------------------------------------------------------------
  // §13.5.4.16 XMLList.prototype.normalize()
  //
  // The spec mutates list and returns it. The result here is a new list.
  // An element is replaced by Normalize of that item, then the walk advances.
  // Adjacent text items of the list itself are concatenated and the later
  // item is dropped. Empty text is dropped and the walk does not advance.
  // Any other kind is kept. This is the list walk, not a map of Normalize
  // over the items: a non-element Normalize returns the item unchanged, so
  // adjacent text of the list would stay split.
  // -------------------------------------------------------------------------
  function NormalizeList(list: XMLList): XMLList
    requires WellFormedList(list)
    ensures WellFormedList(NormalizeList(list))
    ensures |NormalizeList(list)| <= |list|
    decreases |list|
  {
    if |list| == 0 then []
    else if list[0].kind == Element then
      var item := Normalize(list[0]);
      WellFormedListDrop(list);
      var rest := NormalizeList(list[1..]);
      assert WellFormedList([item]);
      ConcatWellFormed([item], rest);
      [item] + rest
    else if list[0].kind == Text then
      if |list| > 1 && list[1].kind == Text then
        MergedTextWellFormed(list[0], list[1]);
        var merged := list[0].(value := list[0].value + list[1].value);
        WellFormedListSkipTwo(list);
        assert WellFormedList([merged]);
        ConcatWellFormed([merged], list[2..]);
        var shorter := [merged] + list[2..];
        assert |shorter| == |list| - 1;
        NormalizeList(shorter)
      else if |list[0].value| == 0 then
        if |list| == 1 then []
        else
          WellFormedListDrop(list);
          NormalizeList(list[1..])
      else
        WellFormedListDrop(list);
        var rest := NormalizeList(list[1..]);
        assert WellFormedList([list[0]]);
        ConcatWellFormed([list[0]], rest);
        [list[0]] + rest
    else
      WellFormedListDrop(list);
      var rest := NormalizeList(list[1..]);
      assert WellFormedList([list[0]]);
      ConcatWellFormed([list[0]], rest);
      [list[0]] + rest
  }

  // Normalized sequence invariant: no empty Text node and no two adjacent Text
  // nodes. Proved for both §13.4.4.26 Normalize and §13.5.4.16 NormalizeList.
  predicate NormalizedSeq(cs: seq<XMLNode>) {
    (forall i | 0 <= i < |cs| :: cs[i].kind == Text ==> |cs[i].value| > 0) &&
    (forall i | 0 <= i && i + 1 < |cs| :: !(cs[i].kind == Text && cs[i + 1].kind == Text))
  }

  lemma ConsNormalized(x: XMLNode, rest: seq<XMLNode>)
    requires NormalizedSeq(rest)
    requires x.kind == Text ==> |x.value| > 0 && (|rest| > 0 ==> rest[0].kind != Text)
    ensures NormalizedSeq([x] + rest)
  {
    var res := [x] + rest;
    forall i | 0 <= i < |res| ensures res[i].kind == Text ==> |res[i].value| > 0 {
      if i == 0 {
        assert res[0] == x;
      } else {
        assert res[i] == rest[i - 1];
      }
    }
    forall i | 0 <= i && i + 1 < |res| ensures !(res[i].kind == Text && res[i + 1].kind == Text) {
      if i == 0 {
        assert res[0] == x && res[1] == rest[0];
      } else {
        assert res[i] == rest[i - 1] && res[i + 1] == rest[i];
      }
    }
  }

  lemma NormalizeChildrenNormalized(cs: seq<XMLNode>)
    requires GoodChildren(cs)
    ensures NormalizedSeq(NormalizeChildren(cs))
    ensures |cs| > 0 && cs[0].kind != Text ==>
      |NormalizeChildren(cs)| > 0 && NormalizeChildren(cs)[0].kind != Text
    decreases ChildrenSize(cs), 1
  {
    if |cs| == 0 {
    } else if cs[0].kind == Element {
      NormalizeChildrenNormalized(cs[1..]);
      ConsNormalized(Normalize(cs[0]), NormalizeChildren(cs[1..]));
    } else if cs[0].kind == Text {
      NormalizeTextNormalized(cs);
    } else {
      NormalizeChildrenNormalized(cs[1..]);
      ConsNormalized(cs[0], NormalizeChildren(cs[1..]));
    }
  }

  lemma NormalizeTextNormalized(cs: seq<XMLNode>)
    requires |cs| > 0 && cs[0].kind == Text && GoodChildren(cs)
    ensures NormalizedSeq(NormalizeText(cs))
    decreases ChildrenSize(cs), 0
  {
    if |cs| > 1 && cs[1].kind == Text {
      var merged := cs[0].(value := cs[0].value + cs[1].value);
      var cs1 := [merged] + cs[2..];
      assert NodeSize(merged) == 1;
      assert ChildrenSize(cs) ==
        NodeSize(cs[0]) + NodeSize(cs[1]) + ChildrenSize(cs[2..]);
      assert ChildrenSize(cs1) == NodeSize(merged) + ChildrenSize(cs[2..]);
      NormalizeTextNormalized(cs1);
    } else if |cs[0].value| == 0 {
      NormalizeChildrenNormalized(cs[1..]);
    } else {
      NormalizeChildrenNormalized(cs[1..]);
      ConsNormalized(cs[0], NormalizeChildren(cs[1..]));
    }
  }

  lemma NormalizeListNormalized(list: XMLList)
    requires WellFormedList(list)
    ensures NormalizedSeq(NormalizeList(list))
    ensures |list| > 0 && list[0].kind != Text ==>
      |NormalizeList(list)| > 0 && NormalizeList(list)[0].kind != Text
    decreases |list|
  {
    if |list| == 0 {
    } else if list[0].kind == Element {
      WellFormedListDrop(list);
      NormalizeListNormalized(list[1..]);
      ConsNormalized(Normalize(list[0]), NormalizeList(list[1..]));
    } else if list[0].kind == Text {
      if |list| > 1 && list[1].kind == Text {
        MergedTextWellFormed(list[0], list[1]);
        var merged := list[0].(value := list[0].value + list[1].value);
        WellFormedListSkipTwo(list);
        ConcatWellFormed([merged], list[2..]);
        NormalizeListNormalized([merged] + list[2..]);
      } else if |list[0].value| == 0 {
        if |list| > 1 {
          WellFormedListDrop(list);
          NormalizeListNormalized(list[1..]);
        }
      } else {
        WellFormedListDrop(list);
        NormalizeListNormalized(list[1..]);
        ConsNormalized(list[0], NormalizeList(list[1..]));
      }
    } else {
      WellFormedListDrop(list);
      NormalizeListNormalized(list[1..]);
      ConsNormalized(list[0], NormalizeList(list[1..]));
    }
  }

}
