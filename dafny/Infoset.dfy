// Infoset.dfy — ECMA-357 2nd Edition §10.3.2.1 MapInfoItemToXML.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
// Property names: references/XML Information Set (Second Edition).htm
//
// The information item is the input vocabulary of §10.3.2. The note under
// §10.3.1 says an implementation may use any mechanism with the same
// semantics. Text is one run per maximal contiguous character sequence.
// §10.3.2.1 step 2 stitches that run into one text node, and step 6.k.iii.3
// skips the rest of a per-character run. A text run is that stitch already
// done, so the mapping advances one child and does not also add
// |value| - 1.
//
// [parent] is the position of an item in this tree. XMLNode has no
// [[Parent]] field. The mapping note says Map-to may be treated as Let
// when the result is not a live wrapper of a foreign model. §10.3.1 step 6
// and §10.4.1 step 7.a set the returned parent to null.
//
// [base URI], [specified], [attribute type], and [references] are omitted.
// The mapping does not read them. Steps 5.c and 6.c say an implementation
// may also copy [prefix] onto the QName. QName has no [[Prefix]], so those
// notes are not applied. The same reading is used by [[AddInScopeNamespace]].

module E4XInfoset {

  import opened E4XTypes
  import opened E4XSettings

  datatype NsItem = NsItem(prefix: Option<string>, uri: string)

  datatype InfoItem =
    | ElementItem(
        localName: string,
        namespaceName: Option<string>,
        prefix: Option<string>,
        children: seq<InfoItem>,
        attributes: seq<InfoItem>,
        inScopeNamespaces: seq<NsItem>)
    | AttributeItem(
        localName: string,
        namespaceName: Option<string>,
        normalizedValue: string)
    | TextRun(value: string)
    | CommentItem(content: string)
    | PiItem(target: string, content: string)
    | DocumentItem(documentElement: InfoItem)
    | DocumentTypeItem
    | UnexpandedEntityItem

  datatype MapResult =
    | MapNode(node: XMLNode)
    | MapNull
    | MapTypeError

  datatype ChildMap =
    | ChildNodes(nodes: seq<XMLNode>)
    | ChildTypeError

  // §8 XMLWhitespaceCharacter: <SP>, <TAB>, <CR>, <LF>.
  predicate XmlWhitespaceChar(c: char) {
    c == ' ' || c == '\t' || c == '\n' || c == '\r'
  }

  predicate AllXmlWhitespace(s: string) {
    forall i | 0 <= i < |s| :: XmlWhitespaceChar(s[i])
  }

  predicate ChildItem(i: InfoItem) {
    !i.AttributeItem?
  }

  predicate InfoWellFormed(i: InfoItem)
    decreases i
  {
    match i
    case ElementItem(_, _, _, children, attributes, _) =>
      && (forall k | 0 <= k < |children| ::
            ChildItem(children[k]) && InfoWellFormed(children[k]))
      && (forall k | 0 <= k < |attributes| ::
            attributes[k].AttributeItem? && InfoWellFormed(attributes[k]))
    case AttributeItem(_, _, _) => true
    case TextRun(_) => true
    case CommentItem(_) => true
    case PiItem(_, _) => true
    case DocumentItem(documentElement) =>
      documentElement.ElementItem? && InfoWellFormed(documentElement)
    case DocumentTypeItem => true
    case UnexpandedEntityItem => true
  }

  // §10.3.2.1 step 6.f. Prefix "xml" is omitted. A prefix with no value
  // becomes the empty string.
  function MapNamespaces(nss: seq<NsItem>): seq<Namespace>
    decreases nss
  {
    if |nss| == 0 then []
    else if nss[0].prefix == Some("xml") then MapNamespaces(nss[1..])
    else
      var prefix := if nss[0].prefix.None? then Some("") else nss[0].prefix;
      [Namespace(nss[0].uri, prefix)] + MapNamespaces(nss[1..])
  }

  // §10.3.2.1 steps 5.b and 6.b: when an Attribute or Element information item's
  // [namespace name] has no value (None), the E4X QName stores the no-namespace
  // URI "" (Some("")), never the wildcard null (None).
  function MappedNamespaceUri(ns: Option<string>): Option<string>
    ensures MappedNamespaceUri(ns).Some?
  {
    match ns
    case None => Some("")
    case Some(u) => Some(u)
  }

  // Every Element and Attribute node in the subtree carries a concrete (non-null)
  // namespace URI, and every ProcessingInstruction carries a target name.
  predicate HasConcreteUris(x: XMLNode)
    decreases x
  {
    match x.kind
    case Element =>
      && x.name.Some?
      && x.name.value.uri.Some?
      && (forall i | 0 <= i < |x.attributes| ::
            x.attributes[i].name.Some? && x.attributes[i].name.value.uri.Some?)
      && (forall i | 0 <= i < |x.children| :: HasConcreteUris(x.children[i]))
    case Attribute => x.name.Some? && x.name.value.uri.Some?
    case ProcessingInstruction => x.name.Some?
    case Text => true
    case Comment => true
  }

  predicate HasConcreteUrisList(cs: seq<XMLNode>) {
    forall i | 0 <= i < |cs| :: HasConcreteUris(cs[i])
  }

  function MapAttrList(attrs: seq<InfoItem>, opts: XMLSettings): seq<XMLNode>
    requires forall k | 0 <= k < |attrs| ::
      attrs[k].AttributeItem? && InfoWellFormed(attrs[k])
    ensures forall k | 0 <= k < |MapAttrList(attrs, opts)| ::
      WellFormed(MapAttrList(attrs, opts)[k]) &&
      MapAttrList(attrs, opts)[k].kind == Attribute &&
      MapAttrList(attrs, opts)[k].name.Some? &&
      MapAttrList(attrs, opts)[k].name.value.uri.Some?
    decreases attrs
  {
    if |attrs| == 0 then []
    else
      var head := MapInfoItemToXML(attrs[0], opts);
      assert head.MapNode? && head.node.kind == Attribute;
      [head.node] + MapAttrList(attrs[1..], opts)
  }

  function MapChildList(cs: seq<InfoItem>, opts: XMLSettings): ChildMap
    requires forall k | 0 <= k < |cs| :: ChildItem(cs[k]) && InfoWellFormed(cs[k])
    ensures MapChildList(cs, opts).ChildNodes? ==>
      (forall k | 0 <= k < |MapChildList(cs, opts).nodes| ::
        WellFormed(MapChildList(cs, opts).nodes[k]) &&
        MapChildList(cs, opts).nodes[k].kind != Attribute &&
        HasConcreteUris(MapChildList(cs, opts).nodes[k]))
    decreases cs
  {
    if |cs| == 0 then ChildNodes([])
    else
      var head := MapInfoItemToXML(cs[0], opts);
      var tail := MapChildList(cs[1..], opts);
      if head.MapTypeError? || tail.ChildTypeError? then ChildTypeError
      else if head.MapNull? then tail
      else
        assert ChildItem(cs[0]);
        assert !cs[0].AttributeItem?;
        assert head.MapNode? && WellFormed(head.node) && head.node.kind != Attribute && HasConcreteUris(head.node);
        assert tail.ChildNodes?;
        ChildNodes([head.node] + tail.nodes)
  }

  // §10.3.2 and §10.3.2.1. Step 8 returns TypeError for an unexpanded
  // entity. Step 9 returns null for a document type declaration and for
  // any item the clause does not map. Step 7 maps a document item by
  // mapping its [document element]. Steps 5.b and 6.b map an absent
  // [namespace name] to the empty-string URI "".
  function MapInfoItemToXML(i: InfoItem, opts: XMLSettings): MapResult
    requires InfoWellFormed(i)
    ensures MapInfoItemToXML(i, opts).MapNode? ==>
      WellFormed(MapInfoItemToXML(i, opts).node) &&
      HasConcreteUris(MapInfoItemToXML(i, opts).node)
    ensures MapInfoItemToXML(i, opts).MapNode? && i.AttributeItem? ==>
      MapInfoItemToXML(i, opts).node.kind == Attribute
    ensures MapInfoItemToXML(i, opts).MapNode? && !i.AttributeItem? ==>
      MapInfoItemToXML(i, opts).node.kind != Attribute
    // §10.3.1 steps 5–7 read [[Length]] of the element ToXML returns.
    ensures i.ElementItem? && MapInfoItemToXML(i, opts).MapNode? ==>
      MapInfoItemToXML(i, opts).node.kind == Element
    decreases i
  {
    match i
    case TextRun(v) =>
      if opts.ignoreWhitespace && AllXmlWhitespace(v) then MapNull
      else MapNode(XMLNode(Text, None, v, [], [], []))
    case CommentItem(content) =>
      if opts.ignoreComments then MapNull
      else MapNode(XMLNode(Comment, None, content, [], [], []))
    case PiItem(target, content) =>
      if opts.ignoreProcessingInstructions then MapNull
      else MapNode(XMLNode(
        ProcessingInstruction, Some(QName(None, target)), content, [], [], []))
    case AttributeItem(localName, namespaceName, normalizedValue) =>
      MapNode(XMLNode(
        Attribute, Some(QName(MappedNamespaceUri(namespaceName), localName)), normalizedValue, [], [], []))
    case DocumentTypeItem => MapNull
    case UnexpandedEntityItem => MapTypeError
    case DocumentItem(documentElement) =>
      MapInfoItemToXML(documentElement, opts)
    case ElementItem(localName, namespaceName, _, children, attributes, nss) =>
      var kids := MapChildList(children, opts);
      match kids
      case ChildTypeError => MapTypeError
      case ChildNodes(nodes) =>
        MapNode(XMLNode(
          Element,
          Some(QName(MappedNamespaceUri(namespaceName), localName)),
          "",
          nodes,
          MapAttrList(attributes, opts),
          MapNamespaces(nss)))
  }

}
