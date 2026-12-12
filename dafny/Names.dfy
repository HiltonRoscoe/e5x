// Names.dfy — ECMA-357 2nd Edition (December 2005) name and namespace
// operations. [[Parent]] walks stay in Heap.dfy. QNameConstruct takes the
// caller's scope chain when the namespace is omitted.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// Not in this module:
//
//   §13.2.2 step 3.b is NamespaceFromQName. The argument is a QName whose
//   uri is not null. The step assigns n.uri and does not assign n.prefix.
//   The NOTE that copies QName.[[Prefix]] is not applied, so the prefix
//   stays undefined. A null uri is step 3.c. ToString of null is the
//   string "null" (the Null row only). NamespaceFromNullUriQName is that
//   row. Boolean, Number, and Object ToString are not defined here.
//
//   §13.2.2 steps 4.e–4.f are NamespaceTwo. isXMLName on a string is
//   NCName of that string (§13.1.2.1). A prefix that fails it becomes
//   undefined. The overview sentence that calls an empty prefix a default
//   namespace is step 4.c, which runs only when the uri is empty. A
//   non-empty uri and an empty prefix fail isXMLName and leave the prefix
//   undefined.
//
//   §13.3.2 step 3, ToString of a Name that is not already a string, is
//   not defined. A string namespace argument is not a QNameNsArg. The
//   prefix-preserving NOTE on steps 6 and 7 is not applied.
//
//   §13.4.4.35 setName is SetName when [[Parent]] is absent. Step 7.b,
//   [[AddInScopeNamespace]] on [[Parent]], is HeapSetName in HeapMut.dfy.
//   QNamePrefix is None. A Boolean, Number, or Object name is not a
//   SetNameSource.
//
// Printed reading: §13.4.4.31 step 8.a is "p.[[Class]] = \"element\"" in
// both editions. The overview calls the method on element descendants.
// The model compares [[Class]] with "element". The 1st edition adds a
// NOTE that an implementation may also edit ancestors. The 2nd edition
// does not. Ancestors are not edited.

module E4XNames {

  import opened E4XTypes
  import opened E4XXmlNames
  import opened E4XScope

  // -------------------------------------------------------------------------
  // §13.2.4.2 Namespace.prototype.toString
  // Step 1 throws unless [[Class]] is "Namespace". Every value here is one.
  // -------------------------------------------------------------------------
  function NamespacePrototypeToString(n: Namespace): string
    ensures NamespacePrototypeToString(n) == n.uri
  {
    n.uri
  }

  // §11.5.1 step 3.b. Two QName objects compare by uri and localName.
  predicate QNamesEqual(a: QName, b: QName) {
    a.uri == b.uri && a.localName == b.localName
  }

  // §11.5.1 step 3.c. Two Namespace objects compare by uri. Prefix is not read.
  predicate NamespacesEqual(a: Namespace, b: Namespace) {
    a.uri == b.uri
  }

  // -------------------------------------------------------------------------
  // §13.2.2 Namespace constructor
  //
  // NamespaceZero is no arguments (step 2).
  // NamespaceCopy is one Namespace argument (step 3.a). The constructor
  // copies the fields. §13.2.1 step 1, the function-call form, returns the
  // same object instead. These values have no identity, so both are this copy.
  // NamespaceFromUriString is step 3.c. The string is already ToString(uriValue).
  // NamespaceFromQName is step 3.b. The QName uri is not null. Prefix stays
  // undefined. The prefix-preserving NOTE is not applied.
  // NamespaceTwo is steps 4.c–4.f. The prefix string is already ToString.
  // NamespacePrefixRejected is the TypeError in step 4.c.ii.
  // -------------------------------------------------------------------------
  function NamespaceZero(): Namespace
    ensures NamespaceZero() == Namespace("", Some(""))
  {
    Namespace("", Some(""))
  }

  function NamespaceCopy(n: Namespace): Namespace
    ensures NamespaceCopy(n) == n
  {
    n
  }

  function NamespaceFromUriString(s: string): Namespace
    ensures NamespaceFromUriString(s).uri == s
    ensures s == "" ==> NamespaceFromUriString(s).prefix == Some("")
    ensures s != "" ==> NamespaceFromUriString(s).prefix == None
  {
    if s == "" then Namespace("", Some(""))
    else Namespace(s, None)
  }

  // §13.2.2 step 3.b. uriValue is a QName and uriValue.uri is not null.
  // Step 3.b.i assigns n.uri. It does not assign n.prefix, so the prefix
  // created in step 1 stays undefined. Some("") is a uri, not a null uri.
  function NamespaceFromQName(q: QName): Namespace
    requires q.uri.Some?
    ensures NamespaceFromQName(q) == Namespace(q.uri.value, None)
    ensures NamespaceFromQName(q).prefix.None?
  {
    Namespace(q.uri.value, None)
  }

  // ECMA-262 ToString, the Null row only. ToString(null) is "null".
  // Boolean, Number, and Object are not this function.
  function ToStringNull(): string
    ensures ToStringNull() == "null"
  {
    "null"
  }

  // §13.2.2 step 3.c when uriValue is a QName and uriValue.uri is null.
  // Step 3.b does not apply. ToString of that null is "null", which is
  // not the empty string, so step 3.c.iii leaves the prefix undefined.
  // new QName("*") and new QName(null, "x") are both this row. The
  // prefix NOTE is not applied.
  function NamespaceFromNullUriQName(q: QName): Namespace
    requires q.uri.None?
    ensures NamespaceFromNullUriQName(q) == NamespaceFromUriString(ToStringNull())
    ensures NamespaceFromNullUriQName(q) == Namespace("null", None)
    ensures NamespaceFromNullUriQName(q).prefix.None?
    ensures NamespaceFromNullUriQName(q).uri == "null"
  {
    assert q.uri.None?;
    NamespaceFromUriString(ToStringNull())
  }

  predicate NamespacePrefixRejected(prefix: Option<string>, uri: string) {
    uri == "" && prefix.Some? && prefix.value != ""
  }

  predicate NamespaceTwoDefined(prefix: Option<string>, uri: string) {
    !NamespacePrefixRejected(prefix, uri)
  }

  // §13.1.2.1 isXMLName, when the argument is already a string.
  // Step 1 calls new QName(value). A string is not a QName, so §13.3.2
  // step 3 lets Name be that string. Step 4.a.i sets Namespace to null
  // when Name is "*"; otherwise step 4.b.i calls GetDefaultNamespace.
  // §12.1.1 step 2 throws TypeError only when the scope chain has no
  // [[DefaultNamespace]]. The note says that does not occur. Neither
  // branch changes localName. Step 2 of isXMLName rejects a localName
  // that is not an NCName. "*" fails that production.
  function IsXmlName(s: string): bool
    ensures IsXmlName(s) == NCName(s)
  {
    NCName(s)
  }

  // §13.1.2.1 when the argument is a QName. §13.3.2 step 1.a returns a
  // copy before GetDefaultNamespace. The check is NCName of localName.
  // [[Put]] step 6.a calls isXMLName on an AttributeName's [[Name]].
  function IsXmlNameQName(q: QName): bool
    ensures IsXmlNameQName(q) == NCName(q.localName)
  {
    NCName(q.localName)
  }

  function NamespaceTwo(prefix: Option<string>, uri: string): Namespace
    requires NamespaceTwoDefined(prefix, uri)
    ensures uri == "" ==> NamespaceTwo(prefix, uri) == Namespace("", Some(""))
    ensures uri != "" && prefix.None? ==>
      NamespaceTwo(prefix, uri) == Namespace(uri, None)
    ensures uri != "" && prefix.Some? && IsXmlName(prefix.value) ==>
      NamespaceTwo(prefix, uri) == Namespace(uri, prefix)
    ensures uri != "" && prefix.Some? && !IsXmlName(prefix.value) ==>
      NamespaceTwo(prefix, uri) == Namespace(uri, None)
  {
    if uri == "" then Namespace("", Some(""))
    else if prefix.Some? && IsXmlName(prefix.value) then Namespace(uri, prefix)
    else Namespace(uri, None)
  }

  // §10.5.1 ToAttributeName on a string.
  // Step 1 is new Namespace(), which is NamespaceZero.
  // Step 2 is new QName(ns, s). Step 7 stores ns.uri, the empty string.
  // The overview calls that empty string "no namespace". It is not null.
  // Step 3 returns an AttributeName. §9.3.1 gives that object only [[Name]],
  // and the result here is that QName.
  function ToAttributeName(s: string): QName
    ensures ToAttributeName(s) == QName(Some(""), s)
  {
    QNameConstruct(s, QnNamespace(NamespaceZero()))
  }

  // -------------------------------------------------------------------------
  // §13.3.2 QName constructor
  //
  // QNameCopy is step 1.a (Name is a QName and Namespace is omitted).
  // QNameConstruct is steps 4–7 for a local name that is already a string.
  // When Name is itself a QName and Namespace is supplied, step 1.b replaces
  // Name with Name.localName before these steps. The caller passes that string.
  // Step 2's omitted or undefined Name is the empty string. new QName() is
  // QNameConstruct("", QnAbsent, chain). ToString of any other Name is not
  // accepted here.
  // QnAbsent is step 4, Namespace not specified.
  //   Step 4.a.i, Name == "*", sets Namespace to null, then step 6.
  //   Step 4.b.i, every other local name, sets Namespace to
  //   GetDefaultNamespace(). The chain must contain a carrying frame.
  //   §12.1.1 step 2's TypeError is that missing frame. The note says the
  //   global object has one, so the requires is that note.
  //   Step 7.a is new Namespace(Namespace), which is NamespaceCopy, then
  //   step 7.b stores Namespace.uri. That is QnNamespace.
  // QnNull is an explicit null Namespace, step 6. QnNamespace is a Namespace
  // argument, step 7. A string namespace is not a QNameNsArg.
  // [[Prefix]] is not stored. The NOTE on steps 6 and 7 is not applied.
  // The chain is unused for "*", QnNull, and QnNamespace. Callers of those
  // shapes omit it.
  // -------------------------------------------------------------------------
  datatype QNameNsArg =
    | QnAbsent
    | QnNull
    | QnNamespace(ns: Namespace)

  function QNameCopy(q: QName): QName
    ensures QNameCopy(q) == q
  {
    q
  }

  function QNameConstruct(name: string, nsArg: QNameNsArg, chain: ScopeChain := []): QName
    requires nsArg.QnAbsent? && name != "*" ==> HasDefault(chain)
    decreases if nsArg.QnAbsent? then 1 else 0
    ensures QNameConstruct(name, nsArg, chain).localName == name
    ensures nsArg.QnNamespace? ==>
      QNameConstruct(name, nsArg, chain).uri == Some(nsArg.ns.uri)
    ensures nsArg.QnNull? ==>
      QNameConstruct(name, nsArg, chain).uri == None
    ensures nsArg.QnAbsent? && name == "*" ==>
      QNameConstruct(name, nsArg, chain) == QNameConstruct(name, QnNull, chain)
    ensures nsArg.QnAbsent? && name != "*" ==>
      GetDefaultNamespace(chain).GotDefault? &&
      QNameConstruct(name, nsArg, chain) ==
        QNameConstruct(name,
          QnNamespace(NamespaceCopy(GetDefaultNamespace(chain).ns)), chain) &&
      QNameConstruct(name, nsArg, chain).uri ==
        Some(GetDefaultNamespace(chain).ns.uri)
  {
    match nsArg
    case QnAbsent =>
      if name == "*" then QNameConstruct(name, QnNull, chain)
      else
        var walked := GetDefaultNamespace(chain);
        QNameConstruct(name, QnNamespace(NamespaceCopy(walked.ns)), chain)
    case QnNull => QName(None, name)
    case QnNamespace(ns) => QName(Some(ns.uri), name)
  }

  // Step 4.b.i reads the innermost carrying frame. A frame that does not
  // carry [[DefaultNamespace]] is skipped. "*" stays a null uri. new QName()
  // stores the walked uri, and NamespaceZero's empty uri stays Some(""),
  // not None. Two namespaces that differ only in prefix build equal QNames.
  lemma QNameOmittedNamespaceUsesWalk(inner: Namespace, outer: Namespace)
    ensures QNameConstruct("local", QnAbsent, [CarriesDefault(inner), CarriesDefault(outer)]) ==
      QName(Some(inner.uri), "local")
    ensures QNameConstruct("local", QnAbsent, [NoDefaultNamespace, CarriesDefault(outer)]) ==
      QName(Some(outer.uri), "local")
    ensures QNameConstruct("", QnAbsent, [CarriesDefault(NamespaceZero())]) ==
      QName(Some(""), "")
    ensures QNameConstruct("", QnAbsent, [CarriesDefault(NamespaceZero())]).uri.Some?
    ensures QNameConstruct("*", QnAbsent, [CarriesDefault(inner)]) == QName(None, "*")
    ensures QNameConstruct("*", QnAbsent, [CarriesDefault(outer)]) ==
      QNameConstruct("*", QnAbsent, [])
    ensures QNamesEqual(
      QNameConstruct("local", QnAbsent, [CarriesDefault(Namespace(inner.uri, Some("p")))]),
      QNameConstruct("local", QnAbsent, [CarriesDefault(Namespace(inner.uri, None))]))
    ensures QNameConstruct("local", QnNull, [CarriesDefault(inner)]) == QName(None, "local")
    ensures QNameConstruct("local", QnNamespace(inner), [CarriesDefault(outer)]) ==
      QName(Some(inner.uri), "local")
    ensures QNameCopy(QName(Some(inner.uri), "local")) == QName(Some(inner.uri), "local")
  {
    var hidden := [CarriesDefault(inner), CarriesDefault(outer)];
    assert GetDefaultNamespace(hidden) == GotDefault(inner);
    var skipped := [NoDefaultNamespace, CarriesDefault(outer)];
    assert GetDefaultNamespace(skipped) == GetDefaultNamespace([CarriesDefault(outer)]);
    assert GetDefaultNamespace([CarriesDefault(outer)]) == GotDefault(outer);
  }

  // -------------------------------------------------------------------------
  // §13.3.5.4 [[GetNamespace]]([InScopeNamespaces])
  //
  // Step 1 throws when q.uri is null. The requires is that throw.
  // An omitted InScopeNamespaces argument is the empty sequence (step 2).
  // Step 3 may choose any namespace with the same uri. This chooses the
  // earliest in the sequence. The prefix-preserving NOTE is not applied.
  // Step 4.a is new Namespace(q.uri), which is NamespaceFromUriString.
  // -------------------------------------------------------------------------
  function FindNamespaceByUri(nss: seq<Namespace>, uri: string): Option<Namespace>
    ensures FindNamespaceByUri(nss, uri).Some? ==>
      FindNamespaceByUri(nss, uri).value.uri == uri &&
      (exists i | 0 <= i < |nss| :: nss[i] == FindNamespaceByUri(nss, uri).value)
    decreases nss
  {
    if |nss| == 0 then None
    else if nss[0].uri == uri then Some(nss[0])
    else FindNamespaceByUri(nss[1..], uri)
  }

  function GetNamespace(q: QName, inScope: seq<Namespace>): Namespace
    requires q.uri.Some?
    ensures GetNamespace(q, inScope).uri == q.uri.value
  {
    var found := FindNamespaceByUri(inScope, q.uri.value);
    if found.Some? then found.value
    else NamespaceFromUriString(q.uri.value)
  }

  // -------------------------------------------------------------------------
  // §13.4.4.17 inScopeNamespaces, §13.4.4.23 namespace([prefix]),
  // §13.4.4.24 namespaceDeclarations
  //
  // [[Parent]] is null. Each while loop sets y to this node, reads its
  // [[InScopeNamespaces]], then sets y to null and stops.
  // §7.1.3 leaves set order implementation-dependent. The walk follows the
  // stored sequence. The first namespace with a given prefix is kept.
  // Prefix equality is Option equality, so two undefined prefixes match
  // (§11.5.1 step 3.d). A string prefix matches only Some(that string).
  // namespace() with no prefix returns null for text, comment, and
  // processing-instruction. Otherwise it calls [[GetNamespace]], which
  // throws TypeError when the name uri is null. A supplied prefix is
  // already ToString(prefix). namespaceDeclarations returns the empty
  // array for text, comment, processing-instruction, and attribute.
  // The ancestor set is empty, so an element's own namespaces are the
  // declarations, in stored order.
  // -------------------------------------------------------------------------
  datatype NamespaceQuery =
    | NqNamespace(ns: Namespace)
    | NqNull
    | NqUndefined
    | NqTypeError

  function FirstPrefixIndex(nss: seq<Namespace>, prefix: Option<string>): Option<nat>
    ensures FirstPrefixIndex(nss, prefix).Some? ==>
      FirstPrefixIndex(nss, prefix).value < |nss| &&
      nss[FirstPrefixIndex(nss, prefix).value].prefix == prefix
    decreases |nss|
  {
    if |nss| == 0 then None
    else if nss[0].prefix == prefix then Some(0)
    else
      var tail := FirstPrefixIndex(nss[1..], prefix);
      if tail.None? then None else Some(tail.value + 1)
  }

  function VisibleFrom(acc: seq<Namespace>, nss: seq<Namespace>): seq<Namespace>
    decreases |nss|
  {
    if |nss| == 0 then acc
    else if FirstPrefixIndex(acc, nss[0].prefix).Some? then
      VisibleFrom(acc, nss[1..])
    else
      VisibleFrom(acc + [nss[0]], nss[1..])
  }

  function InScopeNamespacesMethod(x: XMLNode): seq<Namespace>
    requires WellFormed(x)
    ensures InScopeNamespacesMethod(x) == VisibleFrom([], x.inScopeNamespaces)
  {
    VisibleFrom([], x.inScopeNamespaces)
  }

  function NamespaceQueryOmitted(x: XMLNode): NamespaceQuery
    requires WellFormed(x)
    ensures x.kind == Text || x.kind == Comment || x.kind == ProcessingInstruction ==>
      NamespaceQueryOmitted(x) == NqNull
    ensures (x.kind == Element || x.kind == Attribute) && x.name.Some? && x.name.value.uri.None? ==>
      NamespaceQueryOmitted(x) == NqTypeError
    ensures (x.kind == Element || x.kind == Attribute) && x.name.Some? && x.name.value.uri.Some? ==>
      NamespaceQueryOmitted(x) ==
        NqNamespace(GetNamespace(x.name.value, VisibleFrom([], x.inScopeNamespaces)))
  {
    match x.kind
    case Text | Comment | ProcessingInstruction => NqNull
    case Element | Attribute =>
      if x.name.value.uri.None? then NqTypeError
      else NqNamespace(GetNamespace(x.name.value, VisibleFrom([], x.inScopeNamespaces)))
  }

  function NamespaceQueryPrefix(x: XMLNode, prefix: string): NamespaceQuery
    requires WellFormed(x)
    ensures NamespaceQueryPrefix(x, prefix).NqNamespace? ==>
      NamespaceQueryPrefix(x, prefix).ns.prefix == Some(prefix)
    ensures NamespaceQueryPrefix(x, prefix).NqUndefined? ||
      NamespaceQueryPrefix(x, prefix).NqNamespace?
  {
    var visible := VisibleFrom([], x.inScopeNamespaces);
    var found := FirstPrefixIndex(visible, Some(prefix));
    if found.Some? then NqNamespace(visible[found.value])
    else NqUndefined
  }

  function NamespaceDeclarations(x: XMLNode): seq<Namespace>
    requires WellFormed(x)
    ensures x.kind != Element ==> NamespaceDeclarations(x) == []
    ensures x.kind == Element ==> NamespaceDeclarations(x) == x.inScopeNamespaces
  {
    if x.kind == Element then x.inScopeNamespaces else []
  }

  // -------------------------------------------------------------------------
  // §9.1.1.13 [[AddInScopeNamespace]](N)
  //
  // Step 1 returns on text, comment, processing-instruction, and attribute.
  // Step 2 runs only when N.prefix is not undefined.
  // Step 2.a returns when the prefix is empty and x.[[Name]].uri is empty.
  // null uri is not the empty string, so None does not take step 2.a.
  // The loop keeps one match variable, so only the last namespace with that
  // prefix is remembered. Step 2.d removes it only when its uri differs.
  // Step 2.e always unions N. Values have no identity, so the union appends N.
  // Steps 2.f and 2.g read QName.[[Prefix]]. §13.3.5.3 says an absent
  // [[Prefix]] is unknown. It is not equal to N.prefix, so the name is not
  // rewritten.
  // -------------------------------------------------------------------------
  function LastPrefixIndex(nss: seq<Namespace>, prefix: string): Option<nat>
    ensures LastPrefixIndex(nss, prefix).Some? ==>
      LastPrefixIndex(nss, prefix).value < |nss| &&
      nss[LastPrefixIndex(nss, prefix).value].prefix == Some(prefix)
    decreases |nss|
  {
    if |nss| == 0 then None
    else
      var tail := LastPrefixIndex(nss[1..], prefix);
      if tail.Some? then Some(tail.value + 1)
      else if nss[0].prefix == Some(prefix) then Some(0)
      else None
  }

  function RemoveAt(nss: seq<Namespace>, i: nat): seq<Namespace>
    requires i < |nss|
    ensures |RemoveAt(nss, i)| == |nss| - 1
  {
    nss[..i] + nss[i + 1..]
  }

  // §13.4.4.2 addNamespace.
  // Step 1 calls Namespace(namespace). A Namespace argument is returned
  // as itself (§13.2.1 step 1). A string argument is NamespaceFromUriString
  // before this function. Step 2 is [[AddInScopeNamespace]]. Step 3 returns x.
  function AddNamespace(x: XMLNode, ns: Namespace): XMLNode
    requires WellFormed(x)
    ensures AddNamespace(x, ns) == AddInScopeNamespace(x, ns)
    ensures WellFormed(AddNamespace(x, ns))
  {
    AddInScopeNamespace(x, ns)
  }

  function AddInScopeNamespace(x: XMLNode, n: Namespace): XMLNode
    requires WellFormed(x)
    ensures WellFormed(AddInScopeNamespace(x, n))
    ensures x.kind != Element || n.prefix.None? ==> AddInScopeNamespace(x, n) == x
    ensures AddInScopeNamespace(x, n).kind == x.kind
    ensures AddInScopeNamespace(x, n).name == x.name
    ensures AddInScopeNamespace(x, n).value == x.value
    ensures AddInScopeNamespace(x, n).children == x.children
    ensures AddInScopeNamespace(x, n).attributes == x.attributes
  {
    if x.kind != Element then x
    else if n.prefix.None? then x
    else
      assert x.name.Some?;
      if n.prefix.value == "" && x.name.value.uri == Some("") then x
      else
        var nss := x.inScopeNamespaces;
        var found := LastPrefixIndex(nss, n.prefix.value);
        var nss1 :=
          if found.Some? && nss[found.value].uri != n.uri then
            RemoveAt(nss, found.value)
          else
            nss;
        x.(inScopeNamespaces := nss1 + [n])
  }

  // -------------------------------------------------------------------------
  // §13.4.4.31 removeNamespace(namespace)
  //
  // The argument is the Namespace produced by §13.2.1. A string argument
  // must already have been passed through NamespaceFromUriString.
  // Step 4 and step 5 compare Namespace values with ==, which is
  // NamespacesEqual (§11.5.1 step 3.c): uri only.
  // [[GetNamespace]] of a QName always has that QName's uri, so the "in use"
  // test is uri equality. A match returns x before descendants are visited.
  // Step 6 removes one namespace when the prefix is undefined. Step 7 removes
  // one namespace whose uri and prefix both match. "If there exists" names
  // one namespace. The model removes the earliest.
  // Step 8 walks integer properties, which are children. Attributes were
  // handled in step 5.
  // The spec mutates x. The overview also says the method returns a copy.
  // The result is the updated tree.
  // -------------------------------------------------------------------------
  predicate NamesResolved(x: XMLNode)
    decreases x
  {
    match x.kind
    case Element =>
      && x.name.Some?
      && x.name.value.uri.Some?
      && (forall i | 0 <= i < |x.attributes| ::
           x.attributes[i].name.Some? && x.attributes[i].name.value.uri.Some?)
      && (forall i | 0 <= i < |x.children| :: NamesResolved(x.children[i]))
    case Attribute => true
    case Text => true
    case Comment => true
    case ProcessingInstruction => true
  }

  predicate AttributeUsesUri(attrs: seq<XMLNode>, uri: string)
    requires forall i | 0 <= i < |attrs| ::
      attrs[i].name.Some? && attrs[i].name.value.uri.Some?
    decreases attrs
  {
    |attrs| > 0 && (
      attrs[0].name.value.uri.value == uri ||
      AttributeUsesUri(attrs[1..], uri))
  }

  function DropFirstUri(nss: seq<Namespace>, uri: string): seq<Namespace>
    decreases |nss|
  {
    if |nss| == 0 then []
    else if nss[0].uri == uri then nss[1..]
    else [nss[0]] + DropFirstUri(nss[1..], uri)
  }

  function DropFirstUriPrefix(nss: seq<Namespace>, uri: string, prefix: string): seq<Namespace>
    decreases |nss|
  {
    if |nss| == 0 then []
    else if nss[0].uri == uri && nss[0].prefix == Some(prefix) then nss[1..]
    else [nss[0]] + DropFirstUriPrefix(nss[1..], uri, prefix)
  }

  function DropOneInScope(nss: seq<Namespace>, ns: Namespace): seq<Namespace> {
    if ns.prefix.None? then DropFirstUri(nss, ns.uri)
    else DropFirstUriPrefix(nss, ns.uri, ns.prefix.value)
  }

  function RemoveNamespace(x: XMLNode, ns: Namespace): XMLNode
    requires WellFormed(x) && NamesResolved(x)
    ensures WellFormed(RemoveNamespace(x, ns))
    ensures RemoveNamespace(x, ns).kind == x.kind
    decreases x
  {
    if x.kind != Element then x
    else if GetNamespace(x.name.value, x.inScopeNamespaces).uri == ns.uri then x
    else if AttributeUsesUri(x.attributes, ns.uri) then x
    else
      var kids := RemoveNamespaceSeq(x.children, ns);
      x.(inScopeNamespaces := DropOneInScope(x.inScopeNamespaces, ns),
         children := kids)
  }

  function RemoveNamespaceSeq(cs: seq<XMLNode>, ns: Namespace): seq<XMLNode>
    requires forall i | 0 <= i < |cs| ::
      WellFormed(cs[i]) && cs[i].kind != Attribute && NamesResolved(cs[i])
    ensures |RemoveNamespaceSeq(cs, ns)| == |cs|
    ensures forall i | 0 <= i < |RemoveNamespaceSeq(cs, ns)| ::
      WellFormed(RemoveNamespaceSeq(cs, ns)[i]) &&
      RemoveNamespaceSeq(cs, ns)[i].kind != Attribute
    decreases cs
  {
    if |cs| == 0 then []
    else if cs[0].kind == Element then
      [RemoveNamespace(cs[0], ns)] + RemoveNamespaceSeq(cs[1..], ns)
    else
      [cs[0]] + RemoveNamespaceSeq(cs[1..], ns)
  }

  // -------------------------------------------------------------------------
  // §13.4.4.34 setLocalName(name)
  //
  // LocalNameOfQName is step 2. LocalNameString is step 3 after ToString.
  // ToString of an arbitrary ECMA-262 value is the caller's job.
  // Text and comment return unchanged. Step 4 assigns [[Name]].localName.
  // A processing-instruction with no [[Name]] has nothing to assign. The
  // model leaves that node unchanged. WellFormed elements and attributes
  // have a name.
  // -------------------------------------------------------------------------
  datatype LocalNameSource =
    | LocalNameOfQName(q: QName)
    | LocalNameString(s: string)

  function SetLocalName(x: XMLNode, src: LocalNameSource): XMLNode
    requires WellFormed(x)
    ensures WellFormed(SetLocalName(x, src))
    ensures x.kind == Text || x.kind == Comment ==> SetLocalName(x, src) == x
  {
    if x.kind == Text || x.kind == Comment || x.name.None? then x
    else
      var ln := if src.LocalNameOfQName? then src.q.localName else src.s;
      x.(name := Some(QName(x.name.value.uri, ln)))
  }

  // -------------------------------------------------------------------------
  // §13.4.4.36 setNamespace(ns)
  //
  // Steps 2–3 replace [[Name]] with new QName(new Namespace(ns), old name).
  // The one-argument constructor copies a Namespace, which is NamespaceCopy.
  // localName is kept. uri becomes ns.uri.
  // An attribute has no [[Parent]] in this model, so step 4.a returns after
  // the name update.
  // An element continues to step 5, [[AddInScopeNamespace]](ns2).
  // Text, comment, and processing-instruction return at step 1.
  // -------------------------------------------------------------------------
  function SetNamespace(x: XMLNode, ns: Namespace): XMLNode
    requires WellFormed(x)
    ensures WellFormed(SetNamespace(x, ns))
    ensures x.kind == Text || x.kind == Comment || x.kind == ProcessingInstruction ==>
      SetNamespace(x, ns) == x
  {
    if x.kind == Text || x.kind == Comment || x.kind == ProcessingInstruction
       || x.name.None? then x
    else
      var ns2 := NamespaceCopy(ns);
      var renamed := x.(name := Some(QName(Some(ns2.uri), x.name.value.localName)));
      if renamed.kind == Attribute then renamed
      else AddInScopeNamespace(renamed, ns2)
  }

  // -------------------------------------------------------------------------
  // §13.4.4.35 setName(name)
  //
  // The printed step 3 is "Let n be a new QName created if by calling the
  // constructor new QName(name)".
  // Step 1 returns on text and comment.
  // Step 2.a replaces a null-uri QName with its localName, a string, before
  // that constructor. Some("") is a uri, so it is not this replacement.
  // Step 3 is the one-argument constructor. A QName whose uri is present is
  // QNameCopy (§13.3.2 step 1.a). A string is QNameConstruct with QnAbsent.
  // "*" stays a null uri. Every other string uses GetDefaultNamespace.
  // ToString of a Name that is not already a string is not accepted here.
  // Step 4 sets a processing-instruction uri to the empty string. That is
  // Some(""), not null.
  // Step 5 assigns [[Name]].
  // Step 6 is new Namespace(n.prefix, n.uri). [[Prefix]] is not a field.
  // QNamePrefix is None, the undefined prefix. A present uri is
  // NamespaceTwo(None, uri). A null uri is §13.2.2 step 3.c,
  // NamespaceFromNullUriQName: ToString of null is "null".
  // Step 7.a returns when an attribute has no [[Parent]]. This node has
  // none, so an attribute returns after the name update. Step 7.b is
  // HeapSetName.
  // Step 8 calls [[AddInScopeNamespace]] on an element. Steps 2.f and 2.g
  // of that call still do not rewrite names. QNamePrefix is None, so the
  // namespace prefix is undefined unless the uri is empty. An empty uri
  // builds prefix "", and step 2.a then returns because the name just
  // stored has that empty uri. The element's own list does not change.
  // A Boolean, Number, or Object name is not a SetNameSource.
  // -------------------------------------------------------------------------
  function QNamePrefix(q: QName): Option<string>
    ensures QNamePrefix(q) == None
  {
    None
  }

  datatype SetNameSource =
    | SetNameOfQName(q: QName)
    | SetNameOfString(s: string)

  predicate SetNameNeedsDefault(src: SetNameSource) {
    (src.SetNameOfString? && src.s != "*") ||
    (src.SetNameOfQName? && src.q.uri.None? && src.q.localName != "*")
  }

  // Steps 2 and 3. A null-uri QName is the localName string, then the
  // one-argument constructor. A QName with a uri is the copy.
  function SetNameConstructed(src: SetNameSource, chain: ScopeChain := []): QName
    requires SetNameNeedsDefault(src) ==> HasDefault(chain)
    ensures src.SetNameOfString? ==>
      SetNameConstructed(src, chain) == QNameConstruct(src.s, QnAbsent, chain)
    ensures src.SetNameOfQName? && src.q.uri.None? ==>
      SetNameConstructed(src, chain) ==
        QNameConstruct(src.q.localName, QnAbsent, chain)
    ensures src.SetNameOfQName? && src.q.uri.Some? ==>
      SetNameConstructed(src, chain) == QNameCopy(src.q)
    ensures SetNameConstructed(src, chain).localName ==
      if src.SetNameOfString? then src.s else src.q.localName
  {
    match src
    case SetNameOfString(s) => QNameConstruct(s, QnAbsent, chain)
    case SetNameOfQName(q) =>
      if q.uri.None? then QNameConstruct(q.localName, QnAbsent, chain)
      else QNameCopy(q)
  }

  // Step 4. Only a processing-instruction replaces uri with the empty string.
  function SetNameAdjusted(kind: NodeKind, src: SetNameSource, chain: ScopeChain := []): QName
    requires SetNameNeedsDefault(src) ==> HasDefault(chain)
    ensures kind == ProcessingInstruction ==>
      SetNameAdjusted(kind, src, chain) ==
        QName(Some(""), SetNameConstructed(src, chain).localName)
    ensures kind != ProcessingInstruction ==>
      SetNameAdjusted(kind, src, chain) == SetNameConstructed(src, chain)
  {
    var n := SetNameConstructed(src, chain);
    if kind == ProcessingInstruction then QName(Some(""), n.localName) else n
  }

  // Step 6. new Namespace(n.prefix, n.uri), with n.prefix undefined.
  function SetNameNamespace(n: QName): Namespace
    ensures n.uri.Some? ==>
      SetNameNamespace(n) == NamespaceTwo(None, n.uri.value)
    ensures n.uri.None? ==>
      SetNameNamespace(n) == NamespaceFromNullUriQName(n)
    ensures n.uri == Some("") ==>
      SetNameNamespace(n) == Namespace("", Some(""))
    ensures n.uri.Some? && n.uri.value != "" ==>
      SetNameNamespace(n).prefix.None?
    ensures n.uri.None? ==> SetNameNamespace(n).prefix.None?
    ensures n.uri == Some("") ==> SetNameNamespace(n).prefix == Some("")
  {
    var prefix := QNamePrefix(n);
    if n.uri.Some? then
      assert prefix == None;
      assert NamespaceTwoDefined(prefix, n.uri.value);
      NamespaceTwo(prefix, n.uri.value)
    else
      NamespaceFromNullUriQName(n)
  }

  lemma RenamedWellFormed(x: XMLNode, q: QName)
    requires WellFormed(x)
    requires x.kind == Element || x.kind == Attribute || x.kind == ProcessingInstruction
    ensures WellFormed(x.(name := Some(q)))
    ensures (x.(name := Some(q))).name == Some(q)
    ensures (x.(name := Some(q))).kind == x.kind
    ensures (x.(name := Some(q))).value == x.value
    ensures (x.(name := Some(q))).children == x.children
    ensures (x.(name := Some(q))).attributes == x.attributes
    ensures (x.(name := Some(q))).inScopeNamespaces == x.inScopeNamespaces
  {
    var y := x.(name := Some(q));
    match x.kind
    case Element =>
      assert y.name.Some? && y.value == "" &&
        y.children == x.children && y.attributes == x.attributes;
    case Attribute =>
      assert y.name.Some? && y.children == [] && y.attributes == [] &&
        y.inScopeNamespaces == [];
    case Text =>
    case Comment =>
    case ProcessingInstruction =>
      assert y.children == [] && y.attributes == [];
  }

  // Step 8 does not extend this element's list. An undefined prefix returns
  // at [[AddInScopeNamespace]] step 2. An empty uri builds prefix "" and
  // step 2.a returns, because step 5 stored that empty uri on this name.
  lemma SetNameNamespaceDoesNotExtend(x: XMLNode, n: QName)
    requires WellFormed(x) && x.kind == Element && x.name == Some(n)
    ensures AddInScopeNamespace(x, SetNameNamespace(n)) == x
  {
    var ns := SetNameNamespace(n);
    if n.uri.None? {
      assert ns.prefix.None?;
      assert AddInScopeNamespace(x, ns) == x;
    } else if n.uri.value == "" {
      assert ns == Namespace("", Some(""));
      assert ns.prefix == Some("");
      assert x.name.value.uri == Some("");
      assert AddInScopeNamespace(x, ns) == x;
    } else {
      assert ns.prefix.None?;
      assert AddInScopeNamespace(x, ns) == x;
    }
  }

  function SetName(x: XMLNode, src: SetNameSource, chain: ScopeChain := []): XMLNode
    requires WellFormed(x)
    requires x.kind != Text && x.kind != Comment && SetNameNeedsDefault(src) ==>
      HasDefault(chain)
    ensures WellFormed(SetName(x, src, chain))
    ensures SetName(x, src, chain).kind == x.kind
    ensures SetName(x, src, chain).value == x.value
    ensures SetName(x, src, chain).children == x.children
    ensures SetName(x, src, chain).attributes == x.attributes
    ensures SetName(x, src, chain).inScopeNamespaces == x.inScopeNamespaces
    ensures x.kind == Text || x.kind == Comment ==>
      SetName(x, src, chain) == x
    ensures x.kind != Text && x.kind != Comment ==>
      SetName(x, src, chain).name == Some(SetNameAdjusted(x.kind, src, chain))
  {
    if x.kind == Text || x.kind == Comment then x
    else
      assert SetNameNeedsDefault(src) ==> HasDefault(chain);
      var n := SetNameAdjusted(x.kind, src, chain);
      var ns := SetNameNamespace(n);
      var renamed := x.(name := Some(n));
      RenamedWellFormed(x, n);
      if x.kind == Element then
        SetNameNamespaceDoesNotExtend(renamed, n);
        var result := AddInScopeNamespace(renamed, ns);
        assert result == renamed;
        result
      else if x.kind == Attribute then
        assert ns == SetNameNamespace(n);
        renamed
      else
        assert x.kind == ProcessingInstruction;
        assert n.uri == Some("");
        renamed
  }

  lemma SetNameClause(x: XMLNode, inner: Namespace)
    requires WellFormed(x)
    ensures x.kind == Text ==>
      SetName(x, SetNameOfString("local"), []) == x
    ensures x.kind == Comment ==>
      SetName(x, SetNameOfQName(QName(None, "local")), []) == x
    ensures x.kind == Element ==>
      SetName(x, SetNameOfString("*"), []).name == Some(QName(None, "*"))
    ensures x.kind == Element ==>
      SetNameNamespace(QName(None, "*")) ==
        NamespaceFromNullUriQName(QName(None, "*"))
    ensures x.kind == Element ==>
      SetName(x, SetNameOfString("local"), [CarriesDefault(inner)]).name ==
        Some(QName(Some(inner.uri), "local"))
    ensures x.kind == Element ==>
      SetName(x, SetNameOfQName(QName(None, "local")), [CarriesDefault(inner)]).name ==
        Some(QName(Some(inner.uri), "local"))
    ensures x.kind == Element ==>
      SetName(x, SetNameOfQName(QName(Some(inner.uri), "kept")), []).name ==
        Some(QName(Some(inner.uri), "kept"))
    ensures x.kind == Element ==>
      SetName(x, SetNameOfString("local"), [CarriesDefault(inner)]).inScopeNamespaces ==
        x.inScopeNamespaces
    ensures x.kind == Attribute ==>
      SetName(x, SetNameOfString("*"), []).name == Some(QName(None, "*")) &&
      SetName(x, SetNameOfString("*"), []).inScopeNamespaces == x.inScopeNamespaces
    ensures x.kind == ProcessingInstruction ==>
      SetName(x, SetNameOfString("*"), []).name == Some(QName(Some(""), "*"))
    ensures x.kind == ProcessingInstruction ==>
      SetName(x, SetNameOfString("local"), [CarriesDefault(inner)]).name ==
        Some(QName(Some(""), "local"))
    ensures QNamePrefix(QName(Some(inner.uri), "local")) == None
    ensures SetNameNamespace(QName(Some(""), "local")) == NamespaceTwo(None, "")
    ensures inner.uri != "" ==>
      SetNameNamespace(QName(Some(inner.uri), "local")) ==
        NamespaceTwo(None, inner.uri)
    ensures SetNameNamespace(QName(None, "*")) == Namespace("null", None)
  {
    if x.kind == Element {
      var walked := [CarriesDefault(inner)];
      assert GetDefaultNamespace(walked) == GotDefault(inner);
      assert SetNameConstructed(SetNameOfString("local"), walked) ==
        QName(Some(inner.uri), "local");
      assert SetNameConstructed(SetNameOfQName(QName(None, "local")), walked) ==
        QName(Some(inner.uri), "local");
    }
  }

}
