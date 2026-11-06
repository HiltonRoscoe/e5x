// Identifiers.dfy — ECMA-357 2nd Edition (December 2005) §11.1.1–§11.1.3.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// The operands are already evaluated. A raw string namespace and a
// null-uri QName stay residue. They are not passed to GetDefaultNamespace.

module E4XIdentifiers {

  import opened E4XTypes
  import opened E4XNames
  import opened E4XConvert

  // -------------------------------------------------------------------------
  // §11.1.1 Attribute identifiers
  //
  // The operands are already evaluated. @ PropertySelector calls
  // ToAttributeName on the selector’s character string. The wildcard’s
  // characters are "*", so @* is ToAttributeName("*"), which is
  // QName(Some(""), "*"). @ QualifiedIdentifier calls ToAttributeName on
  // the QName and returns that QName, including a non-empty uri. It does
  // not call ToAttributeName on the local name. @ [ Expression ] calls
  // ToAttributeName on the value.
  // -------------------------------------------------------------------------
  function AttributeFromSelector(name: string): QName
    ensures AttributeFromSelector(name) == ToAttributeName(name)
  {
    ToAttributeName(name)
  }

  function AttributeFromQualified(q: QName): QName
    ensures AttributeFromQualified(q) == q
  {
    var r := ToAttributeNameDispatch(QNameName(q));
    assert r == AttrValue(q);
    r.name
  }

  function AttributeFromExpression(v: NameInput): AttrNameOutcome
    requires NameInputWellFormed(v)
    ensures AttributeFromExpression(v) == ToAttributeNameDispatch(v)
  {
    ToAttributeNameDispatch(v)
  }

  // -------------------------------------------------------------------------
  // §11.1.2 Qualified identifiers
  //
  // The first selector is already evaluated. anyname sets the namespace to
  // null before new QName, which is QnNull, not GetDefaultNamespace. A
  // Namespace uses QnNamespace. A QName whose uri is not null uses
  // new Namespace of that QName (§13.2.2 step 3.b) and then QnNamespace.
  // A QName with a null uri would call ToString in the Namespace
  // constructor and is residue. A raw string is residue. The second
  // selector’s character string, or the bracket expression when that value
  // is already a string, is the local name. A non-string bracket value
  // needs ToString and is not accepted here.
  // -------------------------------------------------------------------------
  datatype QualNs =
    | QualAnyName
    | QualNamespace(ns: Namespace)
    | QualQName(q: QName)
    | QualResidue

  datatype QualOutcome =
    | QualValue(q: QName)
    | QualUnresolved

  function QualifiedIdentifier(ns: QualNs, localName: string): QualOutcome
    ensures ns.QualAnyName? ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(None, localName))
    ensures ns.QualNamespace? ==>
      QualifiedIdentifier(ns, localName) ==
        QualValue(QName(Some(ns.ns.uri), localName))
    ensures (ns.QualQName? && ns.q.uri.Some?) ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(ns.q.uri, localName))
    ensures (ns.QualQName? && ns.q.uri.None?) ==>
      QualifiedIdentifier(ns, localName).QualUnresolved?
    ensures ns.QualResidue? ==> QualifiedIdentifier(ns, localName).QualUnresolved?
  {
    match ns
    case QualAnyName => QualValue(QNameConstruct(localName, QnNull))
    case QualNamespace(n) => QualValue(QNameConstruct(localName, QnNamespace(n)))
    case QualQName(q) =>
      if q.uri.None? then QualUnresolved
      else QualValue(QNameConstruct(localName, QnNamespace(NamespaceFromQName(q))))
    case QualResidue => QualUnresolved
  }

  // -------------------------------------------------------------------------
  // §11.1.3 Wildcard identifier
  //
  // Step 1 returns anyname.
  // -------------------------------------------------------------------------
  function WildcardIdentifier(): NameInput
    ensures WildcardIdentifier() == anyname()
  {
    anyname()
  }
}
