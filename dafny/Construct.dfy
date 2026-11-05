// Construct.dfy — builders for the Babel runtime entry points
//
// ECMA-357 §13.4.2 XML constructor, restricted to the shapes Make* already
// proves well-formed. No parser. Namespace URI on names is None, the same
// subset as ParsePropertyKey.
//
// Dafny target: --target js

module E4XConstruct {

  import opened E4XTypes

  function CreateText(s: string): XMLNode
    ensures WellFormed(CreateText(s))
    ensures CreateText(s) == MakeText(s)
  {
    MakeText(s)
  }

  function CreateComment(s: string): XMLNode
    ensures WellFormed(CreateComment(s))
    ensures CreateComment(s) == MakeComment(s)
  {
    MakeComment(s)
  }

  function CreatePI(target: string, data: string): XMLNode
    ensures WellFormed(CreatePI(target, data))
    ensures CreatePI(target, data) == MakePI(target, data)
  {
    MakePI(target, data)
  }

  function CreateAttribute(localName: string, val: string): XMLNode
    requires |localName| > 0
    ensures WellFormed(CreateAttribute(localName, val))
    ensures CreateAttribute(localName, val).kind == Attribute
    ensures CreateAttribute(localName, val) == MakeAttribute(localName, val)
  {
    MakeAttribute(localName, val)
  }

  // Argument order matches the JavaScript call createElement(name, attrs, children).
  // MakeElement takes (localName, children, attributes).
  function CreateElement(
    localName: string,
    attrs: seq<XMLNode>,
    children: seq<XMLNode>
  ): XMLNode
    requires |localName| > 0
    requires forall i | 0 <= i < |attrs| ::
               attrs[i].kind == Attribute && WellFormed(attrs[i])
    requires forall i | 0 <= i < |children| ::
               children[i].kind != Attribute && WellFormed(children[i])
    ensures WellFormed(CreateElement(localName, attrs, children))
    ensures CreateElement(localName, attrs, children) == MakeElement(localName, children, attrs)
  {
    MakeElement(localName, children, attrs)
  }

  function CreateList(items: seq<XMLNode>): XMLList
    requires WellFormedList(items)
    ensures CreateList(items) == items
    ensures WellFormedList(CreateList(items))
  {
    items
  }

}
