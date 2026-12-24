// ToXml.dfy — ECMA-357 2nd Edition §10.3.1 and §10.4.1 on strings.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//   §10.3.1 pages 34–35, §10.4.1 page 38.
// The element is parsed by E4XXmlParse from XML 1.0 Fifth Edition and
// Namespaces in XML 1.0, then mapped by MapInfoItemToXML (§10.3.2.1).
//
// GetDefaultNamespace (§12.1.1) reads the scope chain, which this model
// does not have. The caller passes that string. Step 2 concatenates it
// between single quotes with no escape. A quote in the namespace makes
// the wrapper ill-formed, and the parse fails.
//
// §10.3.1 steps 5–7 read [[Length]] of the parent element after mapping.
// That length is the number of children MapInfoItemToXML kept. Zero
// children become an empty text node. One child is returned with parent
// null (XMLNode has no [[Parent]] field). Any other length is SyntaxError.
// §10.4.1 appends every kept child and does not check the length.
// [[TargetObject]] and [[TargetProperty]] are not fields of seq<XMLNode>.
//
// Boolean, Number, and Object rows call ECMA-262 ToString and are not
// in this module. The XML and XMLList rows need list headers this
// sequence does not have.

module E4XToXml {

  import opened E4XTypes
  import opened E4XSettings
  import opened E4XInfoset
  import opened E4XXmlParse

  datatype ToXmlResult =
    | ToXmlNode(node: XMLNode)
    | ToXmlSyntaxError
    | ToXmlTypeError

  datatype ToXmlListResult =
    | ToXmlList(nodes: seq<XMLNode>)
    | ToXmlListSyntaxError
    | ToXmlListTypeError

  // §10.3.1 step 2 and §10.4.1 step 2. The four pieces are concatenated
  // in the order the clause writes them.
  function ParentString(s: string, defaultNamespace: string): string {
    "<parent xmlns='" + defaultNamespace + "'>" + s + "</parent>"
  }

  // §10.3.1 step 5.a. Class "text", value "", parent null.
  function EmptyText(): XMLNode
    ensures WellFormed(EmptyText())
    ensures HasConcreteUris(EmptyText())
    ensures EmptyText().kind == Text
    ensures EmptyText().value == ""
  {
    XMLNode(Text, None, "", [], [], [])
  }

  // §10.3.2 steps 1–3 applied to the parent element, then §10.3.1
  // steps 5–7. A null map is the empty text of §10.3.2 step 2, and
  // that text has no children, so step 5 returns it again.
  function UnwrapToXml(elem: InfoItem, opts: XMLSettings): ToXmlResult
    requires InfoWellFormed(elem) && elem.ElementItem?
    ensures UnwrapToXml(elem, opts).ToXmlNode? ==>
      WellFormed(UnwrapToXml(elem, opts).node) &&
      HasConcreteUris(UnwrapToXml(elem, opts).node)
  {
    match MapInfoItemToXML(elem, opts)
    case MapTypeError => ToXmlTypeError
    case MapNull => ToXmlNode(EmptyText())
    case MapNode(node) =>
      assert node.kind == Element && WellFormed(node) && HasConcreteUris(node);
      if |node.children| == 0 then ToXmlNode(EmptyText())
      else if |node.children| == 1 then
        assert WellFormed(node.children[0]) && HasConcreteUris(node.children[0]);
        ToXmlNode(node.children[0])
      else ToXmlSyntaxError
  }

  // §10.4.1 steps 5–8. The loop is 0 to [[Length]]-1 (§7.1.3). Length 0
  // appends nothing. A null map is an empty text whose length is 0.
  function UnwrapToXmlList(elem: InfoItem, opts: XMLSettings): ToXmlListResult
    requires InfoWellFormed(elem) && elem.ElementItem?
    ensures UnwrapToXmlList(elem, opts).ToXmlList? ==>
      WellFormedList(UnwrapToXmlList(elem, opts).nodes) &&
      HasConcreteUrisList(UnwrapToXmlList(elem, opts).nodes)
  {
    match MapInfoItemToXML(elem, opts)
    case MapTypeError => ToXmlListTypeError
    case MapNull => ToXmlList([])
    case MapNode(node) =>
      assert node.kind == Element && WellFormed(node) && HasConcreteUris(node);
      ToXmlList(node.children)
  }

  // §10.3.1. Parse failure is SyntaxError. MapInfoItemToXML step 8 is
  // TypeError. This fragment grammar does not produce an unexpanded
  // entity, so a string does not take that path.
  function ToXMLFromString(s: string, defaultNamespace: string, opts: XMLSettings): ToXmlResult
    ensures ToXMLFromString(s, defaultNamespace, opts).ToXmlNode? ==>
      WellFormed(ToXMLFromString(s, defaultNamespace, opts).node) &&
      HasConcreteUris(ToXMLFromString(s, defaultNamespace, opts).node)
  {
    match ParseElementString(ParentString(s, defaultNamespace))
    case SyntaxError => ToXmlSyntaxError
    case Parsed(elem) => UnwrapToXml(elem, opts)
  }

  // §10.4.1. Same wrapper and the same parse. The result is every
  // child the mapping kept.
  function ToXMLListFromString(s: string, defaultNamespace: string, opts: XMLSettings): ToXmlListResult
    ensures ToXMLListFromString(s, defaultNamespace, opts).ToXmlList? ==>
      WellFormedList(ToXMLListFromString(s, defaultNamespace, opts).nodes) &&
      HasConcreteUrisList(ToXMLListFromString(s, defaultNamespace, opts).nodes)
  {
    match ParseElementString(ParentString(s, defaultNamespace))
    case SyntaxError => ToXmlListSyntaxError
    case Parsed(elem) => UnwrapToXmlList(elem, opts)
  }

}
