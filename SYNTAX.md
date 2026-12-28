# E5X syntax and XPath 3.1 equivalents

This page lists the E4X (ECMA-357, 2nd Edition) forms that E5X supports, each with the closest XPath 3.1 expression. Forms E5X does not run are not covered; see the [README](README.md#syntax-that-runs) for that list.

Conventions: `order` is the context element, `$order` its XPath variable. XPath results are sequences; E4X results are `XMLList` values. Names in the examples are in no namespace unless stated.

Equivalence is approximate in three places:

- E4X property access on an `XMLList` walks every member and concatenates results, as XPath's `/` does.
- E4X comments and processing instructions are dropped on parse by default (`ignoreComments`, `ignoreProcessingInstructions`, `ignoreWhitespace` are `true`). XPath sees whatever the parser kept.
- `toString()` of an element with simple content is its text. In XPath that is `string()`; for an element with complex content E4X returns XML text, which has no XPath equivalent.

## Literals

| E5X | XPath 3.1 |
|---|---|
| `<order id="1"><item>{name}</item></order>` | Constructs a tree. XPath has no literal, but the value is `parse-xml('<order id="1"><item>Tea</item></order>')/*` |
| `<>…</>` (an `XMLList` literal) | `parse-xml-fragment('…')/node()` |
| `{expr}` inside a literal | Value of `expr` spliced in. In XPath, supply it as a variable, `$name` |

## Child access (`.`)

| E5X | XPath 3.1 |
|---|---|
| `order.item` | `$order/item` |
| `order.ns::item` | `$order/ns:item` |
| `order.*::item` | `$order/*:item` |
| `order.*` or `order.children()` | `$order/node()` (elements and text; comments and PIs per settings) |
| `order.elements()` | `$order/*` |
| `order.elements("item")` | `$order/item` |
| `order.child("item")` | `$order/item` |
| `order.child(0)` | `$order/node()[1]` |
| `order.item[0]` | `($order/item)[1]` (E4X indexing is 0-based, XPath 1-based) |
| `order.item.length()` | `count($order/item)` |
| `order.text()` | `$order/text()` |
| `order.comments()` | `$order/comment()` |
| `order.processingInstructions()` | `$order/processing-instruction()` |
| `order.processingInstructions("target")` | `$order/processing-instruction(target)` |
| `order.parent()` | `$order/..` |
| `order.childIndex()` | `count($order/preceding-sibling::node())` (0-based) |

## Attributes (`.@`)

| E5X | XPath 3.1 |
|---|---|
| `order.@id` or `order.attribute("id")` | `$order/@id` |
| `order.@*` or `order.attributes()` | `$order/@*` |
| `order.@ns::id` | `$order/@ns:id` |
| `order.@*::id` | `$order/@*:id` |

## Descendants (`..`)

| E5X | XPath 3.1 |
|---|---|
| `order..item` or `order.descendants("item")` | `$order//item` |
| `order..*` or `order.descendants("*")` | `$order//*` (descendant elements and text: `$order/descendant::node()`) |
| `order..ns::item` | `$order//ns:item` |
| `order..*::item` | `$order//*:item` |

Descendant walks match by namespace uri and local name. With no default namespace set, `order..item` matches items in no namespace (`uri === ""`).

## Namespaces (`::`)

| E5X | XPath 3.1 |
|---|---|
| `ns::item` (with `Namespace` value `ns`) | `$order/ns:item`, with `ns` bound in the static context |
| `"urn:x"::item` | `$order/Q{urn:x}item` |
| `*::item` / `null::item` | `$order/*:item` (wildcard namespace; `uri === null`) |
| `ns::*` | `$order/ns:*` |
| `default xml namespace = "urn:x"` | `declare default element namespace "urn:x";` |
| `new QName("urn:x", "item")` | `Q{urn:x}item` |
| `new QName("item")::sku` / `new QName(qname, "sku")` | Derives a `QName` from another `QName`'s namespace URI |
| `qname.localName`, `qname.uri` | `local-name-from-QName($q)`, `namespace-uri-from-QName($q)` |
| `xml.name()` | `node-name($x)` |
| `xml.localName()` | `local-name($x)` |
| `xml.namespace()` | `namespace-uri($x)` (E4X returns a `Namespace` object) |
| `xml.inScopeNamespaces()` | `in-scope-prefixes($x)` and `namespace-uri-for-prefix(…, $x)` |
| `xml.namespaceDeclarations()` | No direct equivalent. Declarations on the element itself are the in-scope namespaces not in scope on `parent::*` |

Prefixes are not preserved: an E5X `QName` is a uri and a local name.

## Filters (`.( )`)

Verified compositional `FilterExpr` forms:

| E5X | XPath 3.1 |
|---|---|
| `order.children().(localName == "item")` | `$order/*[local-name() = 'item']` |
| `list.(nodeKind == "element")` | `$list[self::*]` |
| `list.(nodeKind == "text")` | `$list[self::text()]` |
| `list.(nodeKind == "attribute")` | `$list[self::attribute()]` |
| `list.(nodeKind == "comment")` | `$list[self::comment()]` |
| `list.(nodeKind == "processing-instruction")` | `$list[self::processing-instruction()]` |
| `order.(item == "Tea")` / `order.(@id == "1")` | `$order[item = 'Tea']` / `$order[@id = '1']` |
| `order.(meta.@code == "A" && price > 10)` | `$order[meta/@code = 'A' and xs:integer(price) > 10]` |
| `order.(tag.length() >= 2 \|\| !hasOwnProperty("@hidden"))` | `$order[count(tag) >= 2 or not(@hidden)]` |
| `list.(true)` | `$list` |
| `list.(false)` | `()` |

Arbitrary JS filter predicates outside this verified DSL (such as `order.(fn(x))`, `order.(a + b == 3)`, or non-integer floats `order.(price > 1.5)`) are a syntax error.

## Inspection

| E5X | XPath 3.1 |
|---|---|
| `xml.nodeKind()` | `if ($x instance of element()) then 'element' else if ($x instance of attribute()) then 'attribute' else if ($x instance of text()) then 'text' else if ($x instance of comment()) then 'comment' else 'processing-instruction'` |
| `xml.hasSimpleContent()` | `empty($x/*)` for elements |
| `xml.hasComplexContent()` | `exists($x/*)` for elements |
| `xml.contains(v)` | `some $n in $x satisfies deep-equal($n, $v)` |
| `xml.hasOwnProperty("item")` | `exists($x/item)` |
| `xml.length()` | `count($x)` |
| `xml.toString()` | `string($x)` for simple content |
| `xml.toXMLString()` | `serialize($x)` |
| `xml.copy()` | Implicit; XPath values are immutable |

## Iteration

| E5X | XPath 3.1 |
|---|---|
| `for each (x in order.item) { … }` | `for $x in $order/item return …` |
| `for each (x of expr) { … }` | `for $x in $expr return …` |

## Mutation

E4X edits the tree in place. XPath 3.1 is read-only; the closest equivalent is XQuery Update (outside XPath), shown here for orientation only.

| E5X | XQuery Update |
|---|---|
| `xml.appendChild(c)` | `insert node $c as last into $x` |
| `xml.prependChild(c)` | `insert node $c as first into $x` |
| `xml.insertChildBefore(a, c)` | `insert node $c before $a` |
| `xml.insertChildAfter(a, c)` | `insert node $c after $a` |
| `xml.insertChildAt(i, c)` | `insert node $c before $x/node()[i+1]` |
| `xml.replaceChildAt(i, c)` | `replace node $x/node()[i+1] with $c` |
| `xml.removeChildAt(i)` | `delete node $x/node()[i+1]` |
| `xml.replace("item", v)` | `replace node $x/item with $v` |
| `xml.setChildren(v)` | `replace value of node $x with $v`, or delete all children and insert |
| `xml.setName(n)`, `xml.setLocalName(n)`, `xml.setNamespace(ns)` | `rename node $x as $n` |
| `xml.addNamespace(ns)`, `xml.removeNamespace(ns)` | No equivalent |
| `delete order.item` | `delete node $order/item` |
| `order.@id = "2"` | `replace value of node $order/@id with '2'` |
| `+=` of an XML/XMLList literal (`@e5x/syntax` and `@e5x/babel-plugin`: `addXml`) | `insert node … as last into …` |

## Not supported

Not part of E5X, so no mapping is given: arbitrary JS filter expressions outside the verified `FilterExpr` DSL, `for each` bodies relying on `break`, `continue`, or labels, prefix preservation, canonical uint32 descendant walks, and `::` with `new QName(null)`.
