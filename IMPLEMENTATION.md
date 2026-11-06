# Implementation Status

Working project name: **E5X** (E4X with modern DX and XQuery annex).
Last updated: 2026-11-06

The overview is the current status. Older phase notes further down describe the original roadmap and are superseded where they disagree with this table.

---

## Overview

| Layer | What | Status |
|---|---|---|
| Reference policy | Normative reference versions + data model choice | ✅ Done |
| Dafny — read-only E4X | Immutable tree, `[[Get]]`, `[[HasProperty]]`, prototype methods, XMLList aggregation, `ToXMLString`, `ToString`, `QNameToString`, `CreateElement` / `CreateList` | ✅ Verified with the `dafny:verify` gate |
| Dafny — further internal methods | `[[DeepCopy]]`, `[[Descendants]]`, `[[Equals]]`, `[[DeleteByIndex]]`, `[[Append]]` item update, `[[ResolveValue]]` on XML, `[[DefaultValue]]`, `normalize` | ✅ `dafny/Internal.dfy`. See the clause table below |
| Dafny — names, namespaces, settings | Spec escapes, settings record, Namespace and QName constructors for the cases whose callees exist, `[[GetNamespace]]`, `[[AddInScopeNamespace]]`, `removeNamespace`, `setLocalName`, `setNamespace`, §10.2 `ToXMLString`, §10.3.1 / §10.4.1 string rows, in-scope rows of §10.3–§10.6 | ✅ `dafny/Serialise.dfy`, `dafny/Settings.dfy`, `dafny/Names.dfy`, `dafny/ToXml.dfy`, `dafny/Convert.dfy`. Boolean, Number, and Object `ToString` rows stay out |
| Dafny — Phase 2 lexical forms, expressions, and statements | §8.1–§8.3, §11.1.1–§11.1.5, §11.2.3, §11.2.4, §12.1, §12.2, §12.3 | ✅ `dafny/Phase2.dfy`. Scope chain, `with`, CallMethod, and Boolean/Number/Object `ToString` stay out |
| Dafny — Phase 3 parent and mutation | Id store, `[[Put]]`, `[[Delete]]`, `[[Insert]]`, `[[Replace]]`, list `[[ResolveValue]]`, and the parent walks | ✅ `dafny/Heap.dfy`, `dafny/HeapOps.dfy`, `dafny/HeapMut.dfy`. Boolean, Number, and Object values stay out. `[[Prefix]]` stays off `XMLNode` |
| Dafny — XDM reference model | Types, `WellFormed`, accessors, `DepthBound` | ✅ Proved, including `DepthBound` |
| Dafny — E4X mutations | `AddNamespaceBinding` and `DeleteChild` proved. `InsertChild` / `ReplaceChild` prove `WellFormed_NoDepth`. `Acyclic(store')` is still `assume {:axiom}` | ✅ Gate passes. Two axioms remain |
| Babel plugin | E4X literal → `createElement` / `createList` from `@e5x/runtime` | ✅ |
| Runtime | DOM refinement of the proved surface in `packages/runtime` | ✅ Read path, serialisation, namespace bindings, child-list mutations, constructors, read-only property trap |
| Query backend (FontoXPath) | XPath 3.1 / XQuery 3.1 integration | 🔲 Not started. No Dafny proof |
| E5X query syntax | `query from … where … return` / `xquery` tagged template | 🔲 Not started. No Dafny proof |

---

## ECMA-357 2nd Edition clause coverage

Source: `references/ECMA-357_2nd_edition_december_2005.pdf`. Clauses 1–7 are scope, conformance, references, definitions, motivation, principles, and notation. They have no algorithm to formalise.

`dafny/Internal.dfy` adds the internal methods the immutable `XMLNode` tree can express. `[[Parent]]` is not a field, so a clause that reads or writes `[[Parent]]` is not in that module.

| Clause | Algorithm | Where |
|---|---|---|
| §9.1.1.1 `[[Get]]`, §9.1.1.6 `[[HasProperty]]` | Read path | `Core.dfy` |
| §9.1.1.4 `[[DeleteByIndex]]` | Drop child `i` and shift | `Internal.dfy` |
| §9.1.1.5 `[[DefaultValue]]` | `ToString` | `Internal.dfy` |
| §9.2.1.4 `[[DefaultValue]]` | `ToString` of the list | `Internal.dfy` `DefaultValueList` |
| §9.2.1.7 `[[DeepCopy]]`, §13.5.4.9 `copy` | Copy each item. Target properties are not stored | `Internal.dfy` `DeepCopyList` and `CopyList` |
| §9.1.1.7 `[[DeepCopy]]`, §13.4.4.11 `copy` | Rebuild the tree | `Internal.dfy` |
| §9.1.1.8 `[[Descendants]]`, §9.2.1.8, §13.4.4.12 | Descendant query | `Internal.dfy` |
| §9.1.1.9 `[[Equals]]`, §11.5.1 step 3.a for two XML values | Content equality, with the simple-content string shortcut | `Internal.dfy` |
| §9.1.1.10 `[[ResolveValue]]` on XML | Return this object | `Internal.dfy` |
| §9.2.1.6 `[[Append]]` | Item-sequence update | `Internal.dfy` |
| §9.2.1.9 `[[Equals]]` | `undefined`, XMLList, or one XML | `Internal.dfy` |
| §13.4.4.14 `hasOwnProperty`, §13.4.4.30 `propertyIsEnumerable` | Instance cases | `Internal.dfy` |
| §13.4.4.26 `normalize` | Merge adjacent text and drop empty text | `Internal.dfy`. The spec mutates `x`. The result is the updated tree. |
| §9.1.1.13 `[[AddInScopeNamespace]]` | Prefix list update | `Names.dfy`. `QName` has no `[[Prefix]]`, so steps 2.f and 2.g do not rewrite names. |
| §10.2.1.1 `EscapeElementValue`, §10.2.1.2 `EscapeAttributeValue` | Character escapes | `Serialise.dfy`. The subset `ToXMLString` calls `EscapeText` and `EscapeAttr`. `ToXMLStringSpec` calls the two spec functions. |
| §9.4 AnyName | One value, `anyname`. It is an intermediate and is not stored on `XMLNode` | `Convert.dfy` `anyname`. The §10.5 and §10.6 AnyName rows call the operator on `"*"`. |
| §10.1 AttributeName `ToString` | `"@" +` §13.3.4.2 `toString` of `[[Name]]` | `Convert.dfy` `AttributeNameToString`. This is not the brace encoding `QNameToString`. |
| §13.2.2 Namespace constructor, §13.2.4.2 `toString`, §13.1.2.1 `isXMLName` | No-arg, copy, uri string, QName uri, and the two-argument constructor. `isXMLName` on a string or a QName | `Names.dfy`. Step 3.b is `NamespaceFromQName`: it assigns `uri` and leaves `prefix` undefined. A null uri is step 3.c and is not defined here. Steps 4.e–4.f call `IsXmlName`. A non-empty uri with an empty prefix fails `NCName` and stores an undefined prefix. |
| §13.3.2 QName constructor, §13.3.4.2 `toString` | Copy, `"*"`, null namespace, Namespace argument, and the `*::` / `uri::` spelling | `Names.dfy` and `QNamePrototypeToString`. An omitted namespace for any other local name needs `GetDefaultNamespace` (§12.1.1). `QNameToString` remains the brace encoding used by the runtime. |
| §13.3.5.4 `[[GetNamespace]]` | Earliest matching uri, otherwise `new Namespace(uri)` | `Names.dfy` |
| §11.5.1 step 3.b, step 3.c | QName equality is uri and localName. Namespace equality is uri equality | `Names.dfy` |
| §11.5.1 step 4 for a string, §13.4.4.10 `contains`, §13.5.4.8 | `x == value` for an XML value, an XMLList, or a string | `Internal.dfy` `Contains` and `ListContains`. ToString of a string is that string. Boolean, Number, Null, Undefined, and Object stay out. |
| §13.4.4.17 `inScopeNamespaces`, §13.4.4.23 `namespace`, §13.4.4.24 `namespaceDeclarations` | Namespace lookup when `[[Parent]]` is null | `Names.dfy`. The ancestor loop runs once for this node and keeps the first namespace of each prefix. `namespace` with no prefix calls `[[GetNamespace]]` and returns TypeError when the name uri is null. A prefix argument is already a string. Declarations are the element's own namespaces because the ancestor set is empty. |
| §13.4.3.2–§13.4.3.9 settings | The five constructor properties | `Settings.dfy`. `prettyIndent` is an `int`. Non-integer ECMA-262 Numbers are outside the record. |
| §13.4.4.31 `removeNamespace`, §13.4.4.34 `setLocalName`, §13.4.4.36 `setNamespace` | In-scope edit and name update | `Names.dfy`. Step 8.a is printed with `=` in both editions and is read as a comparison. An attribute `setNamespace` stops after the name update because `[[Parent]]` is absent. |
| §9.1.1.2 `[[Put]]`, §9.1.1.3 `[[Delete]]`, §9.1.1.11 `[[Insert]]`, §9.1.1.12 `[[Replace]]` | Mutation on the id store, including the ancestor check | `HeapMut.dfy` `XmlPut`, `XmlDelete`, `XmlInsert`, `XmlReplace`. Identity is `Id`. A string becomes text or an attribute value. `defaultNs` is the already-resolved uri at step 12.b.i. A numeric `[[Put]]` is `PutTypeError`. |
| §9.1.1.1 `[[Get]]`, §9.1.1.4 `[[DeleteByIndex]]`, §9.1.1.7 `[[DeepCopy]]`, §9.1.1.10 `[[ResolveValue]]`, §9.1.1.13 `[[AddInScopeNamespace]]`, §9.2.1.1 `[[Get]]`, §9.2.1.6 `[[Append]]` | Helpers the mutators call | `Heap.dfy` `HeapGet` and `ListGet`. `HeapOps.dfy` `HeapDeepCopy`. `HeapMut.dfy` `XmlDeleteByIndex`, `XmlResolve`, `HeapAddInScope`, `ListAppend`. |
| §9.2.1.2 `[[Put]]`, §9.2.1.3 `[[Delete]]`, §9.2.1.10 `[[ResolveValue]]` on an empty list | `[[TargetObject]]` and `[[TargetProperty]]` on the list | `HeapMut.dfy` `ListPut`, `ListDelete`, `ListResolve`. No target, an attribute name, or localName `"*"` is `ResolveNull`. A non-empty list returns itself. |
| §10.2 `ToXMLString` | XML and XMLList encoding, ancestor namespaces, indent, `prettyPrinting`, `prettyIndent` | `Serialise.dfy` `ToXMLStringSpec` and `ToXMLStringList`. §10.2.2 passes `AncestorNamespaces` and leaves indent at 0. The subset `ToXMLString` is unchanged. |
| §10.3 `ToXML`, §10.4 `ToXMLList` | String rows, XML and XMLList rows, and throws that happen before `ToString` | `ToXml.dfy` `ToXMLFromString` and `ToXMLListFromString`. `Infoset.dfy` `MapInfoItemToXML`. `Convert.dfy` `ToXMLDispatch` and `ToXMLListDispatch`. An XMLList of length 1 returns its item. XML becomes a one-item list; `[[TargetObject]]` and `[[TargetProperty]]` are not stored. Boolean, Number, and the String/Number/Boolean `[[Class]]` subrows stay out. |
| §10.1.2 `ToString` on XMLList, §13.5.4.21 `toString`, §13.5.4.23 `valueOf` | Simple content concatenates `ToString` of each item that is not a comment or a processing instruction. Other lists concatenate the subset `ToXMLString` of each item. `valueOf` returns the list. | `Internal.dfy` `ToStringList`. `E4XListPrototype.dfy` `valueOf`. Step 2 names `ToXMLString(list)` (§10.2.2). This `ToString` uses the subset serialiser, as `ToString` on XML does. The printed steps write `x` where the parameter is `list`. |
| §13.5.4.13 `hasComplexContent`, §13.5.4.14 `hasSimpleContent` | A longer list is complex when it contains an element, and simple when it contains none. Length 0 and length 1 follow the XML predicates. | `E4XListPrototype.dfy` |
| §10.5 `ToAttributeName`, §10.6 `ToXMLName` | Name conversion. §10.6.1 step 1 uses `IsNonNegativeIntString` for `ToUint32` | `Names.dfy` `ToAttributeName` is the string row. `Convert.dfy` dispatches the other in-scope rows. A QName used as an AttributeName keeps its uri. `"*"` is `QName(None, "*")`. A string that starts with `@` uses §10.5.1 on the remainder, after the numeric test. `"@1"` is that attribute. Any other string, including `"foo"`, `""`, and `"00"`, is `XmlNameResidue` and does not call `GetDefaultNamespace`. `attributes()` still returns every attribute (`AttrQuery("*", None)`). `ParsePropertyKey` remains the unqualified string subset. |
| §12.1.1 `GetDefaultNamespace`, §13.4.4.35 `setName` | Scope chain, and `setName`'s call to `new QName(name)` | Not started |
| §11.3.2 `typeof` | XML and XMLList both yield `"xml"` | `Internal.dfy` `TypeofE4X`. The other rows are the ECMA-262 table. |
| §11.4.1 addition, step 5 | Both operands are XML or XMLList. Append the left operand, then the right | `Internal.dfy` `XmlAddition`. Steps 5.b and 5.c write `x` and `y`. Steps 2 and 4 bind `left` and `right`. Steps 6–9 stay out. |
| §13.4.3.10 `[[HasInstance]]` | True for an XML value and for an XMLList. False for any other argument | `Internal.dfy` `HasInstance`. Steps 5–6 walk `[[Prototype]]` (ECMA-262 §13.1.2). Those steps are not re-encoded. |
| §13.5.4.2 `attribute`, §13.5.4.12 `hasOwnProperty`, §13.5.4.19 `propertyIsEnumerable` | `ToAttributeName` then list `[[Get]]`. `hasOwnProperty` is `[[HasProperty]]`. A numeric key is enumerable when its index is in range | `Internal.dfy`. The attribute argument is already a string. Step 2 of `hasOwnProperty` finds no expando property. |
| §13.4.4.6 `child`, §13.5.4.4 `child` | A canonical digit string indexes `[[Get]](x, "*")` | `Internal.dfy` `ChildIndex` and `ChildIndexList`. `NumericKey` on the XML value is not this step. An empty indexed get is the empty list from step 1.c. Other spellings of `propertyName` stay out. |
| §13.5.4.16 `normalize` | Merge adjacent text in the list, drop empty text, and normalize element items | `Internal.dfy` `NormalizeList`. The spec mutates the list. The result is a new list. |
| §8.1 context keywords, §8.2 punctuators | `each`, `xml`, and `namespace` remain identifiers. `..`, `@`, and `::` use longest match | `Phase2.dfy`. The ECMA-262 IdentifierName, ReservedWord, and punctuator tables are not rebuilt |
| §8.3 XML initialiser input elements | Tag and content goal symbols, markup, text, holes, and `XMLName` | `Phase2.dfy`. `XMLName` is the Fifth Edition `Name` in `XmlNames.dfy`. A backslash is not an escape. Brace matching does not treat quotes as string delimiters. `ParsePI` rejects an `xml` target |
| §11.1.1 attribute identifier, §11.1.2 qualified identifier, §11.1.3 wildcard | `@` names, `ns::local`, and `anyname` | `Phase2.dfy`. `@*` is `ToAttributeName("*")`. A qualified QName keeps its uri. `anyname` as a namespace is null. A raw string namespace and a null-uri QName namespace stay residue |
| §11.1.4 XML initialiser, §11.1.5 XMLList initialiser | Concatenate, then `ToXMLFromString` or `ToXMLListFromString` | `Phase2.dfy`. The default namespace is the context string. Content holes use the subset `ToXMLString`. An attribute-value hole is wrapped in double quotes. The end tag is `XMLTagName`. `{name}={value}` is not a production |
| §11.2.3 descendant accessor, §11.2.4 filter | `[[Descendants]]` after `ToXMLName`, and `[[Append]]` of matches | `Phase2.dfy`. A residue string does not become a `ChildQuery`. `@*` is `AttrQuery("*", Some(""))`. The filter predicate is a closed set of tests. `with` is not modeled |
| §12.1 `default xml namespace` | `new Namespace("", s)` on the context record | `Phase2.dfy` `DefaultXmlNamespace`. An empty prefix is `NamespaceTwo(Some(""), s)`. The scope chain is not walked |
| §12.2 `for-in`, §12.3 `for-each-in` | Numeric names or values of an XML or XMLList | `Phase2.dfy`. XML becomes a one-item list, so the name is `"0"` and the value is the node. Children are not enumerated. Completion records stay out |
| §13.4.4.7 `childIndex`, §13.4.4.27 `parent`, §13.5.4.17 `parent` | Index in the parent, or the common parent | `Heap.dfy` `ChildIndex`, `ParentOf`, `ListParent`. An empty list and a disagreement are `ParentMissing`. Agreement on a null parent is `ParentIsNull`. |
| §13.4.4.17 `inScopeNamespaces`, §13.4.4.23 `namespace`, §13.4.4.24 `namespaceDeclarations` | The parent loop follows parent ids | `Heap.dfy` `InScopeNamespacesOf`, `NamespaceOfOmitted`, `NamespaceOfPrefix`, `NamespaceDeclarationsOf`. `Names.dfy` remains the parent-null case. |
| §13.4.4.3 `appendChild`, §13.4.4.29 `prependChild`, §13.4.4.18 `insertChildAfter`, §13.4.4.19 `insertChildBefore`, §13.4.4.32 `replace`, §13.4.4.33 `setChildren` | Methods that call `[[Insert]]`, `[[Replace]]`, or `[[Put]]` | `HeapMut.dfy`. `replace` of a raw string other than `"*"` or a canonical index stays residue. No match returns `x`. |
| §11.3.1 `delete`, §11.6.1 XML assignment, §11.6.2 XMLList assignment | `[[Delete]]` and `[[Put]]` when the base is an id or a list and the name is a key | `HeapMut.dfy` `DeleteXmlRef`, `AssignXml`, `DeleteListRef`, `AssignList`. A bare XMLList value is not this reference. |
| §11.2.1 property access, §11.2.2 `CallMethod`, §11.6.3 compound assignment | Scope chain, `ToObject`, and compound assignment | Not started |

Printed defects recorded in `Internal.dfy`:

- §9.1.1.9 step 7 writes `y[[Value]]`. The parameter is `V`. The model reads `V.[[Value]]`.
- §9.1.1.8 step 4.a reads `n.localName`. §9.3.1 gives `AttributeName` only `[[Name]]`. Step 4.a runs for a QName.
- §9.2.1.6 step 3.f is blank. The 1st edition (`references/ECMA-357.pdf`, June 2004) §9.2.1.6 step 4 stores an XML value. `AppendXml` follows that item update. The 2nd edition remains the normative edition for every step it actually states.
- §9.2.1.9 step 2.b says `for i = 0 to [[Length]]`. §7.1.3 includes the end index. That property is missing, `[[Get]]` yields `undefined`, and §11.5.1 step 3.d makes `undefined == undefined`. The model compares `0 .. Length-1`.
- §10.1.2 step 1.b.i writes `x[i]`, and step 2 writes `ToXMLString(x)`. The parameter is `list`. `ToStringList` reads `list`.
- §11.4.1 steps 5.b and 5.c write `x` and `y`. Steps 2 and 4 bind `left` and `right`. `XmlAddition` appends `left`, then `right`.
- §11.1.4’s element semantics name the end tag `XMLTagContent`. The syntax production is `XMLTagName`. `AssembleElementAt` follows the syntax.
- §11.1.4’s attribute-value steps omit quotes around `EscapeAttributeValue`. The overview assigns `id="5"`. `HoleAttr` writes one pair of double quotes. A literal attribute value already includes its quotes.
- §11.1.4 prints `XMLAttributes : XMLAttributeopt XMLAttributes`, which does not terminate when the attribute is absent. `AssembleAttributes` reads a sequence of attributes. A spread hole does not continue into another attribute.
- §8.3 `XMLPI` allows the characters of an `xml` target. `MarkupRaw` uses `ParsePI`, which rejects that target, so the failure is lexical.

Printed defects recorded in `Serialise.dfy` for §10.2.1. Both editions print the indent loops the same way (`references/ECMA-357.pdf`, June 2004, the closing-indent loop).

- Step 11 stores every name's namespace in one variable. Steps 13 and 25 read it beside `x.[[Name]].localName`. The model writes `[[GetNamespace]]` of `x.[[Name]]`.
- Step 15.b names the attribute `an` and then reads `a.[[Name]]`. The model reads `an.[[Name]]`. Step 15.b.iii.1 writes `namespace.prefix` after step 15.b.ii has set `ans.prefix`. The model writes `ans.prefix`.
- Step 15.b.i passes `AncestorNamespaces`. A prefix invented while iterating `attrAndNamespaces` stays out of that collection. Step 15 computed the collection before the loop (§7.1.3).
- Step 20 writes `XML.PrettyIndent`. §13.4.3.6 names the property `prettyIndent`.
- Step 3 indents with `for i = 0 to IndentLevel-1`. Step 23.b indents with `for i = 0 to IndentLevel`. §7.1.3 includes the end index, so the end tag receives `IndentLevel + 1` spaces.
- §7.1.3 leaves set order implementation-dependent. Attributes are emitted in list order, then the namespace declarations from steps 10 and 11, in list order.
- Step 11.b.i leaves the fresh prefix implementation-defined and prefers the empty string. The model uses `""` when it is free, then the first of `"n0"`, `"n1"`, … that is free.
- "A LineTerminator" has no production in ECMA-357. The model uses U+000A, the `<LF>` character named in §8. XML whitespace is `<SP>`, `<TAB>`, `<CR>`, and `<LF>` (§8).

Readings recorded for §10.3.1, §10.3.2.1, and §10.4.1:

- The §10.3.1 note allows any mechanism with the same semantics. Text is one run per contiguous character sequence. `ignoreWhitespace` sees that whole run. Step 6.k.iii.3's per-character skip is not also applied.
- `[[Parent]]` is not a field. Returned nodes are already parentless. `[[TargetObject]]` and `[[TargetProperty]]` are not fields of `seq<XMLNode>`.
- Steps 5.c and 6.c may copy `[prefix]` onto the QName. `QName` has no `[[Prefix]]`, so those notes are not applied.
- The Map-to note allows Let when the result is not a live foreign wrapper. The mapping builds a new `XMLNode`.
- `[attributes]` and `[in-scope namespaces]` are sets. §7.1.3 leaves set order implementation-dependent. The parser stores source order, with the implicit `xml` binding first. Step 6.f omits prefix `xml`.
- The fragment has no DTD. Only the five predefined entities are declared. A document type declaration fails the parse. Attribute values use the CDATA normalization in XML 1.0 §3.3.3. Line breaks are normalized by XML 1.0 §2.11 before parsing.
- §10.4's Object row says to convert the string with §10.3.1 (it names XML, not XMLList). That row still calls ECMA-262 `ToString` and is not modeled.

Printed defects recorded in `HeapMut.dfy`:

- §9.1.1.2 step 6.e.ii removes that attribute and keeps the first match. The printed `[[Delete]](j.[[Name]])` would take the element path.
- §9.1.1.11 with `i` greater than `[[Length]]` leaves the store unchanged.
- §9.1.1.12 with `i` past `[[Length]]` appends one value, or the list, and does not keep a gap.
- §9.2.1.2 step 2.c.viii.2 does not copy a name onto a text node.
- A text node created where the list is not an XML parent has parent null.
- §13.4.4.32 with no matching child returns `x`.
- `setChildren` of a string uses `[[Put]]("*")`, so it is not the primitive-assign path.
- `@*` fails `IsXmlName`, so `[[Put]]` does not allocate an attribute.
- When the host has no children, the predecessor loop in §9.2.1.2 step 2.c.viii would call `[[Insert]]("1")`. `ChildPos` appends.
- `AttributeForIndex` does not allocate a local name that is not an NCName.

---

## Phase 0 — Compat Policy  `phase1/compat-policy`

### Normative reference decisions (`DESIGN.md`)

All decisions are recorded in `DESIGN.md`. Summary:

| Reference | Cited in ECMA-357 | This implementation targets |
|---|---|---|
| ECMAScript | 3rd Ed. (1999) | ES2025 |
| XML | 1.0 2nd Ed. (2000) | 1.0 5th Ed. (2008) |
| Namespaces in XML | 1.0 (1999) | 1.0 3rd Ed. (2009) |
| XML Information Set | 1st Ed. (2001) | 2nd Ed. (2004) |
| XPath | 1.0 (1999) | 3.1 (2017) |
| XML Schema | 1.0 (2001) | 1.1 (2012) |
| DOM | Level 2 (2000) | Living Standard |
| Unicode / ISO 10646 | 2.0–2.1 / 2003 | 16.0 / 2020 |

`specs/ecma357-structured.xml` and `specs/ecma357.reqif` are generated from `references/ECMA-357_2nd_edition_december_2005.pdf` (ECMA-357 2nd Edition, December 2005).

### Data model decisions (`DESIGN.md`)

- **Normative reference**: XDM 3.1 (replaces XML Infoset as primary model reference)
- **Concrete backing store**: DOM Living Standard nodes
- **E4X `XML` type**: thin mutable wrapper over a DOM `Node`
- **E4X `XMLList` type**: mutable sequence facade over `Node[]` + `TargetObject`/`TargetProperty`
- **Schema typed values**: deferred; side table keyed on DOM node identity when needed
- **`LocalNsBindings` vs `ComputedNsBindings`**: E4X §9.1.1.13 explicitly does not require namespace inheritance; `LocalNsBindings` (per-node stored) is E4X semantics, `ComputedNsBindings` (ancestor walk) is XDM/XPath semantics. **Precedence:** for `[[InScopeNamespaces]]`, ECMA-357 §9.1.1.13 and `LocalNsBindings` win over XDM `dm:namespace-bindings`. The runtime stores the set in a `WeakMap` keyed by the element. It does not write `xmlns` attributes, because `AddNamespaceBinding` does not change `attrIds` or `ToXMLString`. `ComputedNsBindings` stays oracle-only.

---

## Phase 1 — Formal Specification (Dafny)

### Read-only E4X prototype (`dafny/Types.dfy`, `Core.dfy`, `Prototype.dfy`, `Lemmas.dfy`)

**71 checks, 0 errors.** Verify with:
```
dafny verify dafny/Types.dfy dafny/Core.dfy dafny/Prototype.dfy dafny/Lemmas.dfy
```

| File | ECMA-357 sections | Content |
|---|---|---|
| `Types.dfy` | §9.1, §9.2, §13.2, §13.3 | `XMLNode` datatype, `XMLList`, `Namespace`, `QName`, `WellFormed` |
| `Core.dfy` | §9.1.1.1, §9.1.1.6 | `[[Get]](P)` (read path), `[[HasProperty]](P)` |
| `Prototype.dfy` | §13.4.4 | `attributes()`, `children()`, `comments()`, `elements()`, `hasComplexContent()`, `hasSimpleContent()`, `length()`, `localName()`, `name()`, `nodeKind()`, `processingInstructions()`, `text()` |
| `Lemmas.dfy` | — | 15 machine-checked invariants (L1–L15) |

**Key design notes:**
- Immutable `datatype` tree (no parent pointer; read-only subset does not require it)
- `WellFormed` as a `requires` precondition; constructors carry `ensures WellFormed`
- `XMLPropertyKey` discriminated union separates §10.6 `ToXMLName` parsing from `[[Get]]` logic
- Correctly captures `children()` vs `elements("*")` distinction (L14/L15)

**Out of scope** (left for Phase 2):
- `[[Put]]`, `[[Delete]]`, `[[DeepCopy]]`, `[[Append]]`
- `toString()` / `toXMLString()` serialisation
- `XMLList.[[Get]]` / `[[Put]]`
- XML constructor / parser
- `for-each-in` (intentionally removed in E5X)

### XDM reference model (`dafny/Xdm.dfy`)

**32 checks, 0 errors.** Verify with:
```
dafny verify dafny/Xdm.dfy
```

This is the **XDM conceptual union layer** — the shared E4X/XDM node model
that will underpin the mutable Phase 2 work. Separate from the existing
prototype (different module, different design approach: map-based `NodeStore`
instead of immutable `datatype`).

| Element | Status |
|---|---|
| Types: `NodeId`, `QName`, `NamespaceBinding`, `XdmNodeData`, `NodeStore` | ✅ Proved |
| `WellFormed` predicate: `RefsExist`, `ParentConsistency`, `ChildrenHaveCorrectParent`, `AttrsHaveCorrectParent`, `AttrsAreAttributes`, `ChildrenAreNonAttributes`, `UniqueAttrNames`, `UniqueChildIds`, `Acyclic` | ✅ Proved |
| Helper lemmas: `AncestorCountStabilize`, `AncestorCountMonotone`, `DepthDecreases`, `NotOwnAncestor`, `SelfParentCycles`, `NoMutualAncestry`, `EmptyStoreIsWellFormed` | ✅ Proved |
| Ghost accessors: `StringValue`, `NodeName`, `ComputedNsBindings`, `TypedValue` | ✅ Proved |
| `DepthBound` lemma | ⏳ `assume {:axiom} false` — ancestor-set distinctness / pigeonhole proof pending |

### E4X mutation layer (`dafny/E4xMutations.dfy`)

**29 checks, 0 errors.** Verify with:
```
dafny verify dafny/E4xMutations.dfy
```

| Method | E4X internal method | Proof status |
|---|---|---|
| `AddNamespaceBinding` | `[[AddInScopeNamespace]]` | ✅ Fully proved |
| `DeleteChild` | `[[DeleteByIndex]]` | ✅ Fully proved (WellFormed + Acyclic) |
| `InsertChild` | `[[Insert]]` | ✅ `WellFormed_NoDepth` fully proved; `Acyclic` assumes `DepthBound` |
| `ReplaceChild` | `[[Replace]]` | ✅ `WellFormed_NoDepth` fully proved; `Acyclic` assumes `DepthBound` |

**Remaining proof gap — `DepthBound`:**
The only open assumption is in `Xdm.dfy`'s `DepthBound` lemma (`assume {:axiom} false`).
It states: `AncestorCount(store, id, |store|) < |store|` for any well-formed store and `id ∈ store`.
Proof strategy: define `AncestorSeq`, show ancestor nodes are distinct and disjoint from `id`,
then use pigeonhole over `store.Keys`. All supporting lemmas (`ChildrenHaveCorrectParent`,
`UniqueChildIds`, `NotOwnAncestor`, `NoMutualAncestry`, etc.) are already in place.

### Compiled output (`lib/node-model.js`)

54 KB. Compiled from `E4xMutations.dfy` (which includes `Xdm.dfy`). **Sidecar test oracle — not the production runtime.** Conformance tests for the DOM adapter will be run against this file.

Requires `bignumber.js` (now in `devDependencies`) for Dafny's arbitrary-precision integer runtime.

```powershell
dafny build --target js dafny/E4xMutations.dfy --output lib/node-model.js
```

---

## Phase 1 — Babel Plugin (existing, `lib/`)

| File | Purpose | Status |
|---|---|---|
| `lib/index.js` | Babel plugin: transforms E4X XML literals → `simple4x` runtime calls | ✅ v1.2.2 |
| `lib/jsxToE4xHelper.js` | JSX-to-E4X helper utilities | ✅ Existing |

The plugin currently delegates all runtime semantics to the `simple4x` npm package.
The E5X work will eventually replace this dependency with a new runtime backed by the
DOM node model and FontoXPath.

---

## Phase 2 — Roadmap (not started)

### Dafny proofs to close

1. **`DepthBound`** in `Xdm.dfy` — ancestor-set-distinctness + pigeonhole argument (see above)
2. **`InsertChildWellFormed` `Acyclic`** — blocked on `DepthBound`
3. **`ReplaceChildWellFormed` `Acyclic`** — blocked on `DepthBound`

### E4X spec coverage to add (per `dafny/README.md` Phase 2 roadmap)

1. `XMLList.[[Get]]` / `[[Put]]` (§9.2.1)
2. `[[Put]]` / `[[Delete]]` — mutation operators (§9.1.1.2–5)
3. `[[DeepCopy]]`, `[[Resolve]]`, `[[Append]]` (§9.1.1.7–8)
4. `toXMLString()` / `toString()` serialisation (§10.1–10.2)
5. `descendants()` deep traversal (§13.4.4.12)

### Runtime layer

6. DOM adapter: map DOM `Node` properties to E4X `[[Class]]`, `[[Name]]`, `[[Value]]`, `[[Attributes]]`, `[[InScopeNamespaces]]`
7. `XML` JS class as thin mutable wrapper over DOM node
8. `XMLList` JS class with `[[TargetObject]]` / `[[TargetProperty]]` write-through

### Query backend

9. FontoXPath integration: `xquery\`…\`` tagged template → FontoXPath evaluation
10. `query from … where … return` syntactic sugar → XQuery 3.1 translation (Babel plugin extension)
11. Optional XPath `xpath()` method (Annex A) delegating to FontoXPath

---

## How to verify everything

```powershell
# Read-only E4X prototype (71 checks)
& "C:\Users\John\dafny\Dafny.exe" verify dafny/Types.dfy dafny/Core.dfy dafny/Prototype.dfy dafny/Lemmas.dfy

# XDM reference model (32 checks)
& "C:\Users\John\dafny\Dafny.exe" verify dafny/Xdm.dfy

# E4X mutation layer (29 checks)
& "C:\Users\John\dafny\Dafny.exe" verify dafny/E4xMutations.dfy

# Babel plugin tests
npm test
```

Total Dafny verification: **132 checks, 0 errors** (excluding 1 `assume {:axiom} false` in `DepthBound` and 2 `assume {:axiom} Acyclic(store')` in `InsertChild`/`ReplaceChild` that depend on it).
