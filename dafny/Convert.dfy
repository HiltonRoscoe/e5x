// Convert.dfy — ECMA-357 2nd Edition (December 2005) type conversions
// whose callees already exist on the immutable tree.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// Not in this module:
//
//   Boolean, Number, and ordinary Object rows that call ToString or
//   ToPrimitive. That includes the String, Number, and Boolean [[Class]]
//   subrows of §10.3 and §10.4, the non-QName Object subrow of §10.5 and
//   §10.6, and §10.6.1 step 3 for a string other than "*". Step 3 is
//   new QName(s), which calls GetDefaultNamespace (§12.1.1).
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
  // §10.6 ToXMLName and §10.6.1 on the strings this model can decide
  //
  // Step 1 throws when IsNonNegativeIntString holds. That is the canonical
  // digit string ToString(ToUint32(s)) == s. "0" throws. "@1" does not,
  // because the test reads the whole string and "@1" fails it. Step 2 then
  // returns ToAttributeName of the remainder.
  //
  // "*" is new QName("*"): §13.3.2 step 4.a.i sets the namespace to null,
  // which is QName(None, "*"). Any other string is step 3, new QName(s).
  // That call needs GetDefaultNamespace, so the result is XmlNameResidue.
  // "00", "", and "foo" are that residue. XML and XMLList go through
  // ToString and then the same string cases. A QName is returned. An
  // AttributeName is returned. AnyName is ToXMLName("*").
  // -------------------------------------------------------------------------
  datatype XmlNameOutcome =
    | XmlNameTypeError
    | XmlNameQName(q: QName)
    | XmlNameAttribute(name: QName)
    | XmlNameResidue

  predicate StartsWithAt(s: string) {
    |s| > 0 && s[0] == '@'
  }

  function ToXMLNameString(s: string): XmlNameOutcome
    ensures IsNonNegativeIntString(s) ==> ToXMLNameString(s).XmlNameTypeError?
    ensures StartsWithAt(s) && !IsNonNegativeIntString(s) ==>
      ToXMLNameString(s) == XmlNameAttribute(ToAttributeName(s[1..]))
    ensures s == "*" ==> ToXMLNameString(s) == XmlNameQName(QName(None, "*"))
    ensures !IsNonNegativeIntString(s) && !StartsWithAt(s) && s != "*" ==>
      ToXMLNameString(s).XmlNameResidue?
  {
    if IsNonNegativeIntString(s) then XmlNameTypeError
    else if StartsWithAt(s) then XmlNameAttribute(ToAttributeName(s[1..]))
    else if s == "*" then XmlNameQName(QNameConstruct("*", QnAbsent))
    else XmlNameResidue
  }

  function ToXMLName(v: NameInput): XmlNameOutcome
    requires NameInputWellFormed(v)
    ensures v.UndefinedName? || v.NullName? || v.BooleanName? || v.NumberName? ==>
      ToXMLName(v).XmlNameTypeError?
    ensures v.StringName? ==> ToXMLName(v) == ToXMLNameString(v.s)
    ensures v.XmlName? ==> ToXMLName(v) == ToXMLNameString(
      E4XSerialise.ToString(v.node, E4XInternal.ElemDepth(v.node)))
    ensures v.ListName? ==> ToXMLName(v) == ToXMLNameString(E4XInternal.ToStringList(v.items))
    ensures v.QNameName? ==> ToXMLName(v) == XmlNameQName(v.q)
    ensures v.AttributeNameValue? ==> ToXMLName(v) == XmlNameAttribute(v.name)
    ensures v.AnyName? ==> ToXMLName(v) == ToXMLNameString("*")
  {
    match v
    case UndefinedName => XmlNameTypeError
    case NullName => XmlNameTypeError
    case BooleanName => XmlNameTypeError
    case NumberName => XmlNameTypeError
    case StringName(s) => ToXMLNameString(s)
    case XmlName(node) =>
      ToXMLNameString(E4XSerialise.ToString(node, E4XInternal.ElemDepth(node)))
    case ListName(items) => ToXMLNameString(E4XInternal.ToStringList(items))
    case QNameName(q) => XmlNameQName(q)
    case AttributeNameValue(name) => XmlNameAttribute(name)
    case AnyName => ToXMLNameString("*")
  }

}
