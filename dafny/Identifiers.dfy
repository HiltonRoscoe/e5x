// Identifiers.dfy — ECMA-357 2nd Edition (December 2005) §11.1.1–§11.1.3.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// The operands are already evaluated. A raw string uses
// NamespaceFromUriString. A null-uri QName uses ToString of null
// (§13.2.2 step 3.c). Neither is passed to GetDefaultNamespace.

module E4XIdentifiers {

  import opened E4XTypes
  import opened E4XNames
  import opened E4XConvert
  import E4XScope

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
  // The first selector is already evaluated. Step 4 is
  // new QName(GetValue(ns), localName). Namespace is specified, so
  // §13.3.2 step 4 does not call GetDefaultNamespace. anyname was set to
  // null before that call, which is QnNull. A Namespace uses QnNamespace.
  // A raw string is already a string, so step 7.a is NamespaceFromUriString
  // and then QnNamespace. Some("") stays distinct from a null uri. A QName
  // whose uri is not null uses new Namespace of that QName (§13.2.2 step
  // 3.b) and then QnNamespace. A QName with a null uri, including
  // new QName("*") and new QName(null, "x"), is §13.2.2 step 3.c beside
  // NamespaceFromQName: ToString of null is "null", and the prefix stays
  // undefined. The second selector’s character string, or the bracket
  // expression when that value is already a string, is the local name. A
  // non-string bracket value needs ToString and is not accepted here.
  // Boolean, Number, and Object ToString stay QualResidue. The
  // prefix-preserving NOTE is not applied.
  // -------------------------------------------------------------------------
  // Spec: ECMA-357 2nd Edition §11.1.2 (Qualified Identifiers), §13.3.2 step 6–7.
  // Rationale: QualNull covers `null::local` directly via QNameConstruct(local, QnNull)
  //   (§13.3.2 step 6 sets q.uri = null). QualQName covers both concrete-URI QNames
  //   (including those constructed via new QName() / new QName(name) through
  //   GetDefaultNamespace) and null-URI QNames (via NamespaceFromNullUriQName).
  // Deviation: Non-string bracket operands and Boolean/Number/Object ToString
  //   remain QualResidue. The prefix-preserving NOTE is not applied.
  datatype QualNs =
    | QualAnyName
    | QualNull
    | QualNamespace(ns: Namespace)
    | QualQName(q: QName)
    | QualString(s: string)
    | QualResidue

  datatype QualOutcome =
    | QualValue(q: QName)
    | QualUnresolved

  function QualifiedIdentifier(ns: QualNs, localName: string): QualOutcome
    ensures ns.QualAnyName? ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(None, localName))
    ensures ns.QualNull? ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(None, localName))
    ensures ns.QualNamespace? ==>
      QualifiedIdentifier(ns, localName) ==
        QualValue(QName(Some(ns.ns.uri), localName))
    ensures (ns.QualQName? && ns.q.uri.Some?) ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(ns.q.uri, localName))
    ensures (ns.QualQName? && ns.q.uri.None?) ==>
      QualifiedIdentifier(ns, localName) ==
        QualValue(QNameConstruct(localName, QnNamespace(NamespaceFromNullUriQName(ns.q))))
    ensures (ns.QualQName? && ns.q.uri.None?) ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(Some("null"), localName))
    ensures ns.QualString? ==>
      QualifiedIdentifier(ns, localName) ==
        QualValue(QNameConstruct(localName, QnNamespace(NamespaceFromUriString(ns.s))))
    ensures ns.QualString? ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(Some(ns.s), localName))
    ensures ns.QualString? && ns.s == "" ==>
      QualifiedIdentifier(ns, localName) == QualValue(QName(Some(""), localName))
    ensures ns.QualResidue? ==> QualifiedIdentifier(ns, localName).QualUnresolved?
  {
    match ns
    case QualAnyName => QualValue(QNameConstruct(localName, QnNull))
    case QualNull => QualValue(QNameConstruct(localName, QnNull))
    case QualNamespace(n) => QualValue(QNameConstruct(localName, QnNamespace(n)))
    case QualQName(q) =>
      if q.uri.None? then
        QualValue(QNameConstruct(localName, QnNamespace(NamespaceFromNullUriQName(q))))
      else QualValue(QNameConstruct(localName, QnNamespace(NamespaceFromQName(q))))
    case QualString(s) =>
      QualValue(QNameConstruct(localName, QnNamespace(NamespaceFromUriString(s))))
    case QualResidue => QualUnresolved
  }

  // §11.1.2 + §13.3.2: null::local yields QName(None, local); new QName()::local
  // and new QName(name)::local (name != "*") carry the walked default namespace URI.
  lemma QualifiedIdentifierNullAndDefaultQName(
    ns: Namespace,
    name: string,
    localName: string
  )
    requires name != "*"
    ensures QualifiedIdentifier(QualNull, localName) == QualValue(QName(None, localName))
    ensures var chain := [E4XScope.CarriesDefault(ns)];
      var qEmpty := QNameConstruct("", QnAbsent, chain);
      var qNamed := QNameConstruct(name, QnAbsent, chain);
      QualifiedIdentifier(QualQName(qEmpty), localName) ==
        QualValue(QName(Some(ns.uri), localName)) &&
      QualifiedIdentifier(QualQName(qNamed), localName) ==
        QualValue(QName(Some(ns.uri), localName))
  {
    var chain := [E4XScope.CarriesDefault(ns)];
    assert E4XScope.GetDefaultNamespace(chain) == E4XScope.GotDefault(ns);
    assert E4XScope.HasDefault(chain);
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
