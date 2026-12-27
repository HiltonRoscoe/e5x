# Implementation Status

Working project name: **E5X** (E4X with modern DX). The XQuery annex is deferred.
Last updated: 2026-12-27

The Dafny checkpoint and the Phase 4 scoreboard are the current Dafny record. The overview is the current project status. Phase 6, the query annex, is deferred.

---

## Overview

| Layer | What | Status |
|---|---|---|
| Reference policy | Normative reference versions + data model choice | ✅ Done |
| Dafny — read-only E4X | Immutable tree, `[[Get]]`, `[[HasProperty]]`, prototype methods, XMLList aggregation, `ToXMLString`, `ToString`, `QNameToString`, `CreateElement` / `CreateList` | ✅ Verified with the `dafny:verify` gate |
| Dafny — further internal methods | `[[DeepCopy]]`, `[[Descendants]]`, `[[Equals]]`, `[[DeleteByIndex]]`, `[[Append]]` item update, `[[ResolveValue]]` on XML, `[[DefaultValue]]`, `normalize` (with `NormalizedSeq` invariant) | ✅ `dafny/Internal.dfy`. See the clause table below |
| Dafny — names, namespaces, settings | Spec escapes, settings record, Namespace and QName constructors for the cases whose callees exist, `Namespace.prototype.toString`, `[[GetNamespace]]`, `[[AddInScopeNamespace]]`, `removeNamespace`, `setLocalName`, `setNamespace`, `setName`, §10.2 `ToXMLString`, §10.1 `ToStringFull` / `ToStringListFull`, §10.3.1 / §10.4.1 string rows, in-scope rows of §10.3–§10.6 | ✅ `dafny/Serialise.dfy`, `dafny/Settings.dfy`, `dafny/Names.dfy`, `dafny/ToXml.dfy`, `dafny/Convert.dfy`. Boolean, Number, and Object `ToString` rows stay out |
| Dafny — lexical forms, initialisers, identifiers, accessors, and statements | §8.1–§8.3, §11.1.1–§11.1.5, §11.2.3, §11.2.4, §12.1, §12.1.1, §12.2, §12.3, plus full `ToXMLName`/`QName` `child`, `attribute`, `elements`, `processingInstructions`, `hasOwnProperty`, and length-1 `XMLList` forwarding | ✅ `dafny/Lexical.dfy`, `dafny/Initialiser.dfy`, `dafny/Identifiers.dfy`, `dafny/Accessors.dfy`, `dafny/Statements.dfy`, `dafny/Scope.dfy`. `GetDefaultNamespace` walks the scope chain. The filter frame is pushed and popped. CallMethod, identifier resolution, and Boolean/Number/Object `ToString` stay out |
| Dafny — Phase 3 parent and mutation | Id store, `[[Put]]`, `[[Delete]]`, `[[Insert]]`, `[[Replace]]`, list `[[ResolveValue]]`, parent-aware `setName` / `setNamespace`, and the parent walks | ✅ `dafny/Heap.dfy`, `dafny/HeapOps.dfy`, `dafny/HeapMut.dfy`, `dafny/HeapSetName.dfy`. Zero `assume {:axiom}` (replaces retired `Xdm.dfy` / `E4xMutations.dfy`). Boolean, Number, and Object values stay out. `[[Prefix]]` stays off `XMLNode` |
| Babel plugin | E4X literal → `createElement` / `createList` from `@e5x/runtime` | ✅ |
| `@e5x/syntax` | `*.e5x.js` Node loader and Vite plugin, one shared transform | ✅ Literals become `xml` / `xmlList` templates. `.@`, `..`, `.()`, `::`, `+=` of an XML/XMLList literal, `default xml namespace`, and `for each` lower to the proved calls. A plain `..name` is `descendants("name")`, and the runtime resolves it through the walked uri. A filter outside the closed tests and the child-key comparison is a syntax error that points at `filter` and `for...of`. `break`, `continue`, and completion records inside `for each` stay the host loop. `setName` is left as written and runs as `XML.prototype.setName` |
| Runtime | DOM refinement of the proved surface in `packages/runtime` | ✅ Read path, serialisation, namespace bindings, child-list mutations, constructors, read-only property trap. XML and XMLList literals via `xml` / `xmlList` tagged templates and string constructors. Navigation: `descendants`, `attribute`, `child`, `elements`, `processingInstructions`, `childIndex`, `parent`, `contains`, `copy`, `normalize`, `hasOwnProperty`, `propertyIsEnumerable`, `filter`, `propertyNames`, `forEachValues`, and length-1 `XMLList` forwarding to XML-only methods. Settings, the default-namespace scope chain, `Namespace.prototype.toString()`, `new QName()` and `new QName("local")`, spec `toXMLString` and `toString`, `valueOf`, `namespace`, `namespaceDeclarations`, `addNamespace`, `removeNamespace`, `setLocalName`, `setNamespace`, `setName`. Assignment and deletion, `appendChild`, `prependChild`, `insertChildBefore`, `insertChildAfter`, `setChildren`, `replace`, and `addXml` |
| Query backend (FontoXPath) | XPath 3.1 / XQuery 3.1 integration | 🔲 Deferred. Phase 6 is not in this tree. No Dafny proof. No FontoXPath dependency |
| E5X query syntax | `query from … where … return` / `xquery` tagged template | 🔲 Deferred. Phase 6 is not in this tree. No Dafny proof |

---

## Syntax host

ECMA-357 2nd Edition, December 2005 (`references/ECMA-357_2nd_edition_december_2005.pdf`). `@e5x/syntax` (`packages/syntax`) lowers punctuators in `*.e5x.js` onto the proved runtime. The Node loader and the Vite plugin share one transform. Ordinary `.js` stays on `@e5x/babel-plugin`: JSX literals become `createElement` / `createList`, and `+=` of a literal becomes `addXml`.

| Source | Emitted call | Clause |
|---|---|---|
| `<order>…</order>` and `<>…</>` | `xml` / `xmlList` tagged templates. Holes stay holes | §11.1.4, §11.1.5 |
| `base.@name`, `base.@*` | `base.attribute("name")`, `base.attributes()` | §11.1.1 |
| `base..name`, `base..*` | `base.descendants("name")`, `base.descendants("*")` | §11.2.3. A plain name is `ToXMLNameString`: `ChildQuery(localName, walked uri)`. `Some("")` is not a null uri. `"*"` is the proved wildcard. A canonical integer throws. `1.0`, `0x10`, and `1e2` stay residue and throw |
| `ns::local` | `new QName(...)` | §11.1.2. A Namespace, a QName with a uri, a string, a null-uri QName (`new QName(null, "x")` and `new QName("*")`), and `*::local` are rewritten. `null`, `new QName()`, and `new QName(name)` other than `"*"` stay a syntax error. A bracket operand that is not a string stays `QualResidue` |
| `base.(localName == "item")`, `base.(nodeKind == "element")`, `base.(true)`, `base.(false)`, `base.(item == "Tea")` | `base.filter(...)` | §11.2.4. The child comparison is `[[Get]]` of that key equal to the string. Any other predicate is a syntax error. The message points at `filter`’s closed tests and at `for...of` |
| `lhs += <item/>`, `lhs += <>…</>` | `lhs = addXml(lhs, xml\`…\` / xmlList\`…\`)` | §11.6.3, §11.4.1 step 5. Standalone XML/XMLList literals (including parenthesized literals) lower to `addXml`, matching `@e5x/babel-plugin`. Non-XML right-hand sides, compound expressions (`x += <a/> + <b/>`), and other compound operators stay ordinary JS. The syntactic `lhs` appears on both sides of `=`, so side-effecting base expressions should be bound first |
| `default xml namespace = "…"` | `XML.setDefaultNamespace("…")` | §12.1. The write lands on the innermost frame that carries `[[DefaultNamespace]]`. A nested function that contains the statement pushes a frame and pops it, so the outer uri returns |
| `for each (lhs in expr)`, `for each (lhs of expr)` | `for (lhs of forEachValues(expr))` | §12.3. An XML value is that one node. An XMLList is its items. Any other base throws. Children are not enumerated. `break`, `continue`, labels, and completion records stay the host loop |

`new QName()` and `new QName("local")` stay as written. The constructor walks `GetDefaultNamespace`. `setName` (§13.4.4.35) stays as written and runs as `XML.prototype.setName`. A free `setName()` call is a `ReferenceError`. A prefix is not stored.

From the repository root:

```sh
node --import @e5x/syntax/register ./examples/node/order.e5x.js
```

That program prints the item text `Tea`, the indented order, and the edited employees document. `order..item` on the first order is `Tea` and `order.@id` is `1`, because §10.3.2.1 maps an absent Infoset `[namespace name]` to the empty-string URI `""` (`Some("")`). After `default xml namespace = 'urn:order'`, `inNamespace..item` is `Tea`. `order..*` filtered by `localName == 'item'` is `Tea`. `order.(item == 'Tea')` keeps the order. `order.@*` stringifies to `1`.

The Vite page is `examples/browser/order.html` with `examples/browser/main.e5x.js`. Build it with:

```sh
npm run example:browser:build
```

Output is `examples/browser/dist/` (`dist/` is gitignored). `#out` is `Tea`. `examples/browser/index.html` remains the IIFE page; `examples/browser/e5x.js` is gitignored and built on demand by `npm run example:browser:bundle`.

Phase 6 is deferred. There is no `xpath` method and no `xquery` template. Annex A and the E5X query syntax stay outside the 135/135 ratio.

## Paired testing

A paired test in `oracle/test/` runs one compiled Dafny declaration and the runtime function on the same inputs. The observable is a string, a boolean, a number, or a sequence of `{ kind, localName, uri, text }`. A mutation also compares the parent link. `null` and `""` stay distinct. `npm run traceability:check` prints each `proven` declaration whose `@oracle-test` does not point at an `oracle/test/` file that loads both the compiled oracle and `packages/runtime`. That list is the backlog. It does not fail the check. `axiomatized` and `out-of-scope` are counted and are not paired. The CI `dafny` job runs `oracle:conformance` and `traceability:check` after the smoke load.

---

## Dafny checkpoint

Recorded 2026-12-27, from `npm run build:dafny` (Dafny `4.11.0`, Z3 `4.12.1` pinned in CI). The in-scope ECMA-357 model is closed. Runtime work in `packages/runtime` refines this surface. It leaves the outside residue unmodeled.

- **Ratio.** 138 units from §8 through §14, 135 covered. In-scope ratio 135/135. In-scope residue is empty. Clauses 1–7 are covered and are not rows. A unit is one numbered clause in that range with its own Syntax or Semantics.
- **Outside residue units.** §11.1, §11.2.2, §11.2.2.1. The scoreboard quotes each one. Leftover steps inside covered units are in the scoreboard’s outside-residue table. Identifier resolution, an arbitrary `with` expression, `CallMethod`, `[[Prefix]]`, `ToString` and `ToPrimitive` of Boolean, Number, and ordinary Object, and non-integer `prettyIndent` stay in that table. `XmlPut`, `ToXml`, and the initialiser take the uri the walk already returned.
- **Axioms.** **0.** The earlier Phase 1 `Xdm.dfy` / `E4xMutations.dfy` store (and its two `Acyclic` axioms) was retired; `Heap.dfy` / `HeapOps.dfy` / `HeapMut.dfy` / `HeapSetName.dfy` prove every mutation axiom-free.
- **Gate.** `npm run build:dafny` verifies all 26 `.dfy` files with 0 errors and 0 warnings, builds the single gitignored oracle `oracle/e4x-core.js`, and passes smoke checks.
- **Layout.** `Scope.dfy` (`E4XScope`, §12.1.1) is listed before `Names.dfy`. `Lexical.dfy` (`E4XLexical`, §8–§8.3), `Initialiser.dfy` (`E4XInitialiser`, §11.1.4–§11.1.5), `Identifiers.dfy` (`E4XIdentifiers`, §11.1.1–§11.1.3), `Accessors.dfy` (`E4XAccessors`, §11.2.3–§11.2.4 and `ToXMLName` prototype accessors), `Statements.dfy` (`E4XStatements`, §12.1–§12.3), `HeapSetName.dfy` (`E4XHeapSetName`, §13.4.4.35–§13.4.4.36). `Initialiser` imports `Lexical`. `NatToDigits` is in `Statements`. `scripts/dafny-utils.mjs` lists all 26 verification modules in dependency order.
- **Runtime refinement.** A runtime function may implement a scoreboard row marked covered. `insertChildAt` (`HeapOps.dfy#Attach`) and `replaceChildAt` (`HeapMut.dfy#XmlReplace`) are `proven` and enforce acyclicity directly on DOM nodes. `Statements.dfy` `ForEach` verifies the ECMA-357 §12.3 value sequence. `@e5x/syntax` lowers `for each` onto that sequence. Break, continue, labels, and completion records stay residue. `Scope.dfy` `GetDefaultNamespace` is the §12.1.1 walk. `Names.dfy` `SetName` / `SetNamespace` and `HeapSetName.dfy` `HeapSetName` / `HeapSetNamespace` cover §13.4.4.35–§13.4.4.36. Annex A, FontoXPath, and the E5X query syntax stay outside ECMA-357.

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
| §13.2.2 Namespace constructor, §13.2.4.2 `toString`, §13.1.2.1 `isXMLName` | No-arg, copy, uri string, QName uri, and the two-argument constructor. `isXMLName` on a string or a QName | `Names.dfy`. Step 3.b is `NamespaceFromQName`: it assigns `uri` and leaves `prefix` undefined. Step 3.c for a null-uri QName is `NamespaceFromNullUriQName`: `ToString` of null is `"null"`, and the prefix stays undefined. Other `ToString` stays out. Steps 4.e–4.f call `IsXmlName`. A non-empty uri with an empty prefix fails `NCName` and stores an undefined prefix. |
| §13.3.2 QName constructor, §13.3.4.2 `toString` | Copy, `"*"`, null namespace, Namespace argument, a string namespace via `NamespaceFromUriString`, the omitted-namespace walk, and the `*::` / `uri::` spelling | `Names.dfy` and `QNamePrototypeToString`. An omitted namespace other than `"*"` is `GetDefaultNamespace` (§12.1.1), then `QnNamespace`. `ToString` of a Name that is not already a string stays out. `[[Prefix]]` is not stored. `QNameToString` remains the brace encoding used by the runtime. |
| §13.3.5.4 `[[GetNamespace]]` | Earliest matching uri, otherwise `new Namespace(uri)` | `Names.dfy` |
| §11.5.1 step 3.b, step 3.c | QName equality is uri and localName. Namespace equality is uri equality | `Names.dfy` |
| §11.5.1 step 4 for a string, §13.4.4.10 `contains`, §13.5.4.8 | `x == value` for an XML value, an XMLList, or a string | `Internal.dfy` `Contains` and `ListContains`. ToString of a string is that string. Boolean, Number, Null, Undefined, and Object stay out. |
| §13.4.4.17 `inScopeNamespaces`, §13.4.4.23 `namespace`, §13.4.4.24 `namespaceDeclarations` | Namespace lookup when `[[Parent]]` is null | `Names.dfy`. The ancestor loop runs once for this node and keeps the first namespace of each prefix. `namespace` with no prefix calls `[[GetNamespace]]` and returns TypeError when the name uri is null. A prefix argument is already a string. Declarations are the element's own namespaces because the ancestor set is empty. |
| §13.4.3.2–§13.4.3.9 settings | The five constructor properties | `Settings.dfy`. `prettyIndent` is an `int`. Non-integer ECMA-262 Numbers are outside the record. |
| §13.4.4.31 `removeNamespace`, §13.4.4.34 `setLocalName`, §13.4.4.36 `setNamespace` | In-scope edit and name update | `Names.dfy` (parentless) and `HeapSetName.dfy` `HeapSetNamespace` (step 4.b calls `[[AddInScopeNamespace]]` on an attribute's parent). Step 8.a of `removeNamespace` is printed with `=` in both editions and is read as a comparison. |
| §9.1.1.2 `[[Put]]`, §9.1.1.3 `[[Delete]]`, §9.1.1.11 `[[Insert]]`, §9.1.1.12 `[[Replace]]` | Mutation on the id store, including the ancestor check | `HeapMut.dfy` `XmlPut`, `XmlDelete`, `XmlInsert`, `XmlReplace`. Identity is `Id`. A string becomes text or an attribute value. `defaultNs` is the already-resolved uri at step 12.b.i. A numeric `[[Put]]` is `PutTypeError`. |
| §9.1.1.1 `[[Get]]`, §9.1.1.4 `[[DeleteByIndex]]`, §9.1.1.7 `[[DeepCopy]]`, §9.1.1.10 `[[ResolveValue]]`, §9.1.1.13 `[[AddInScopeNamespace]]`, §9.2.1.1 `[[Get]]`, §9.2.1.6 `[[Append]]` | Helpers the mutators call | `Heap.dfy` `HeapGet` and `ListGet`. `HeapOps.dfy` `HeapDeepCopy`. `HeapMut.dfy` `XmlDeleteByIndex`, `XmlResolve`, `HeapAddInScope`, `ListAppend`. |
| §9.2.1.2 `[[Put]]`, §9.2.1.3 `[[Delete]]`, §9.2.1.10 `[[ResolveValue]]` on an empty list | `[[TargetObject]]` and `[[TargetProperty]]` on the list | `HeapMut.dfy` `ListPut`, `ListDelete`, `ListResolve`. No target, an attribute name, or localName `"*"` is `ResolveNull`. A non-empty list returns itself. |
| §10.2 `ToXMLString` | XML and XMLList encoding, ancestor namespaces, `xmlns=""` undeclaration under active default namespaces (Namespaces in XML 1.0 §6.2), indent, `prettyPrinting`, `prettyIndent` | `Serialise.dfy` `ToXMLStringSpec`, `EnsureElementDeclared`, `ToXMLStringList`, `ToXMLFromStringSerializable`, and `ToXMLListFromStringSerializable`. §10.2.2 passes `AncestorNamespaces` and leaves indent at 0. The subset `ToXMLString` is unchanged. |
| §10.3 `ToXML`, §10.4 `ToXMLList` | String rows, XML and XMLList rows, and throws that happen before `ToString` | `ToXml.dfy` `ToXMLFromString` and `ToXMLListFromString`. `Infoset.dfy` `MapInfoItemToXML` (`MappedNamespaceUri` maps absent Infoset `[namespace name]` to `Some("")` per §10.3.2.1 steps 5.b and 6.b, proving `HasConcreteUris`). `Convert.dfy` `ToXMLDispatch` and `ToXMLListDispatch`. An XMLList of length 1 returns its item. XML becomes a one-item list; `[[TargetObject]]` and `[[TargetProperty]]` are not stored. Boolean, Number, and the String/Number/Boolean `[[Class]]` subrows stay out. |
| §10.1.2 `ToString` on XMLList, §13.5.4.21 `toString`, §13.5.4.23 `valueOf` | Simple content concatenates `ToString` of each item that is not a comment or a processing instruction. Other lists delegate to `ToXMLStringList` (§10.2.2). `valueOf` returns the list. | `Internal.dfy` `ToStringListFull` (with legacy `ToStringList` fallback for non-serializable prototype nodes). `E4XListPrototype.dfy` `valueOf`. The printed steps write `x` where the parameter is `list`. |
| §13.5.4.13 `hasComplexContent`, §13.5.4.14 `hasSimpleContent` | A longer list is complex when it contains an element, and simple when it contains none. Length 0 and length 1 follow the XML predicates. | `E4XListPrototype.dfy` |
| §10.5 `ToAttributeName`, §10.6 `ToXMLName` | Name conversion. §10.6.1 step 1 uses `IsNonNegativeIntString` for `ToUint32` | `Names.dfy` `ToAttributeName` is the string row. `Convert.dfy` dispatches the other in-scope rows. A QName used as an AttributeName keeps its uri. `"*"` is `QName(None, "*")`. A string that starts with `@` uses §10.5.1 on the remainder, after the numeric test. `"@1"` is that attribute. A plain name, including `"foo"`, `""`, and `"00"`, is `new QName(s)` through `GetDefaultNamespace`. `Some("")` stays distinct from `None`. `1.0`, `0x10`, and `1e2` are `XmlNameResidue`. `attributes()` still returns every attribute (`AttrQuery("*", None)`). `ParsePropertyKey` remains the unqualified string subset. |
| §12.1.1 `GetDefaultNamespace` | Walk from the innermost frame | `Scope.dfy` `GetDefaultNamespace`. A carrying frame returns that Namespace. A frame without the property is skipped. An empty chain is TypeError. The initial chain is one frame holding `NamespaceZero()` |
| §13.4.4.35 `setName` | One-argument constructor, then `n.prefix` as `None` | `Names.dfy` `SetName` and `HeapSetName.dfy` `HeapSetName`. `XML.prototype.setName` calls that update. An attribute with a parent calls `[[AddInScopeNamespace]]` on that parent. `[[Prefix]]` is not stored. A free `setName()` call is a `ReferenceError` |
| §11.3.2 `typeof` | XML and XMLList both yield `"xml"` | `Internal.dfy` `TypeofE4X`. The other rows are the ECMA-262 table. |
| §11.4.1 addition, step 5 | Both operands are XML or XMLList. Append the left operand, then the right | `Internal.dfy` `XmlAddition`. Steps 5.b and 5.c write `x` and `y`. Steps 2 and 4 bind `left` and `right`. Steps 6–9 stay out. |
| §13.4.3.10 `[[HasInstance]]` | True for an XML value and for an XMLList. False for any other argument | `Internal.dfy` `HasInstance`. Steps 5–6 walk `[[Prototype]]` (ECMA-262 §13.1.2). Those steps are not re-encoded. |
| §13.5.4.2 `attribute`, §13.5.4.12 `hasOwnProperty`, §13.5.4.19 `propertyIsEnumerable` | `ToAttributeName` (string or `QName`) then list `[[Get]]`. `hasOwnProperty` resolves uint32 indices, `QName`, `"@attr"`, `"*"`, and default-namespace strings. A numeric key is enumerable when its index is in range | `Accessors.dfy` `ListAttributeByName`, `HasOwnPropertyListByName`; `Internal.dfy` `PropertyIsEnumerableList`. Step 2 of `hasOwnProperty` finds no expando property. |
| §13.4.4.6 `child`, §13.5.4.4 `child` | Canonical uint32 index indexes `[[Get]](x, "*")`; other names resolve via `ToXMLName` (`"*"`, `"@attr"`, plain string via `GetDefaultNamespace`, or `QName`) | `Internal.dfy` `ChildIndex` / `ChildIndexList` and `Accessors.dfy` `ChildByName` / `ChildListByName`. |
| §13.5.4.16 `normalize` | Merge adjacent text in the list, drop empty text, and normalize element items | `Internal.dfy` `NormalizeList` (with `NormalizedSeq` invariant); runtime mutates in place via `edit.js#normalizeList`. |
| §8.1 context keywords, §8.2 punctuators | `each`, `xml`, and `namespace` remain identifiers. `..`, `@`, and `::` use longest match | `Lexical.dfy`. The ECMA-262 IdentifierName, ReservedWord, and punctuator tables are not rebuilt |
| §8.3 XML initialiser input elements | Tag and content goal symbols, markup, text, holes, and `XMLName` | `Lexical.dfy`. `XMLName` is the Fifth Edition `Name` in `XmlNames.dfy`. A backslash is not an escape. Brace matching does not treat quotes as string delimiters. `ParsePI` rejects an `xml` target |
| §11.1.1 attribute identifier, §11.1.2 qualified identifier, §11.1.3 wildcard | `@` names, `ns::local`, and `anyname` | `Identifiers.dfy`. `@*` is `ToAttributeName("*")`. A qualified QName keeps its uri. `anyname` as a namespace is null. A raw string is `NamespaceFromUriString`. A null-uri QName is `ToString` of null, the string `"null"`. A non-string bracket value stays `QualResidue` |
| §11.1.4 XML initialiser, §11.1.5 XMLList initialiser | Concatenate, then `ToXMLFromString` or `ToXMLListFromString` | `Initialiser.dfy`. The default namespace is the context string. Content holes use `SerialiseHoleNode` (`ToXMLStringSpec` under compact `CompactHoleSettings` for serializable nodes). An attribute-value hole is wrapped in double quotes. The end tag is `XMLTagName`. `{name}={value}` is not a production |
| §11.2.3 descendant accessor, §11.2.4 filter | `[[Descendants]]` after `ToXMLName`, and `[[Append]]` of matches | `Accessors.dfy`. A plain name becomes `ChildQuery(localName, walked uri)`. `1.0`, `0x10`, and `1e2` do not. `@*` is `AttrQuery("*", Some(""))`. The filter predicate is `FilterTrue`, `FilterFalse`, `FilterKind`, `FilterLocalName`, or `FramedChildEquals`. Steps 6.a and 6.d push and pop a frame that does not carry `[[DefaultNamespace]]`. Steps 6.b and 6.c stay residue |
| §12.1 `default xml namespace` | `new Namespace("", s)` on the innermost carrying frame | `Statements.dfy` `DefaultXmlNamespace`. An empty prefix is `NamespaceTwo(Some(""), s)`. `EnterFunctionContainingDefault` pushes a frame of `NamespaceZero()`. Popping it restores the outer uri |
| §12.2 `for-in`, §12.3 `for-each-in` | Numeric names or values of an XML or XMLList | `Statements.dfy`. XML becomes a one-item list, so the name is `"0"` and the value is the node. Children are not enumerated. The host lowers `for each` onto that value sequence. The host loop is not a proof of step 6.b.vi. Completion records stay out |
| §13.4.4.7 `childIndex`, §13.4.4.27 `parent`, §13.5.4.17 `parent` | Index in the parent, or the common parent | `Heap.dfy` `ChildIndex`, `ParentOf`, `ListParent`. An empty list and a disagreement are `ParentMissing`. Agreement on a null parent is `ParentIsNull`. |
| §13.4.4.17 `inScopeNamespaces`, §13.4.4.23 `namespace`, §13.4.4.24 `namespaceDeclarations` | The parent loop follows parent ids | `Heap.dfy` `InScopeNamespacesOf`, `NamespaceOfOmitted`, `NamespaceOfPrefix`, `NamespaceDeclarationsOf`. `Names.dfy` remains the parent-null case. |
| §13.4.4.3 `appendChild`, §13.4.4.29 `prependChild`, §13.4.4.18 `insertChildAfter`, §13.4.4.19 `insertChildBefore`, §13.4.4.32 `replace`, §13.4.4.33 `setChildren` | Methods that call `[[Insert]]`, `[[Replace]]`, or `[[Put]]` | `HeapMut.dfy` (including `ReplaceByString` for §13.4.4.32 step 5 plain-string default-namespace resolution). No match returns `x`. |
| §11.3.1 `delete`, §11.6.1 XML assignment, §11.6.2 XMLList assignment | `[[Delete]]` and `[[Put]]` when the base is an id or a list and the name is a key | `HeapMut.dfy` `DeleteXmlRef`, `AssignXml`, `DeleteListRef`, `AssignList`. A bare XMLList value is not this reference. |
| §11.2.1 property access | `[[Get]]`, `[[Put]]`, and `[[Delete]]` when the base is already XML or XMLList and the name is already a key | `Heap.dfy` and `HeapMut.dfy`. `ToObject` and `ToString` of a general name are outside residue |
| §11.2.2 `CallMethod`, §11.2.2.1 | ECMAScript function call | Residue. Quoted in the Phase 4 scoreboard. Not in the in-scope ratio |
| §11.6.3 compound assignment | XML `+=` expands to addition and `[[Put]]` | §11.4.1 step 5 and §11.6.1 / §11.6.2. Other compound operators are outside residue |

## Phase 4 scoreboard

Source: ECMA-357 2nd Edition, December 2005, `references/ECMA-357_2nd_edition_december_2005.pdf`. Quotes below are that text. Justification spaces from the PDF extract are closed. The printed wording is kept, including "created if by" in §13.4.4.35 step 3.

A unit is one numbered clause from §8 through §14 that has its own Syntax or Semantics. A heading that only introduces child clauses is not a unit. §9.4 AnyName, §13.1.1.1 `[[DefaultNamespace]]`, §13.3.5.3 `[[Prefix]]`, §13.4.3.2–§13.4.3.6, and the constructor-property pointers are not units. §14 Errors has no Semantics label. Annex A is not a unit. §13.1.2 is a container; §13.1.2.1 `isXMLName` is the unit. Clauses 1–7 are scope, conformance, references, definitions, motivation, principles, and notation. They count as covered and they are not rows.

A unit is `covered` when its ECMA-357 steps are verified Dafny and each outside call is one of three readings. The step throws for Undefined, Null, Boolean, or Number before conversion. The operand is already a string, an XML value, an XMLList, a QName, a Namespace, an AttributeName, or a bool predicate. `ToUint32` is `IsNonNegativeIntString` and `ParseNat` from `dafny/Types.dfy`. A unit is `residue` when its own algorithm is an outside call and no verified function implements that algorithm.

**In-scope ratio: 135 / 135.** That count is covered units over covered plus in-scope residue. In-scope residue is empty. The three `residue` rows are outside residue and are not in this ratio. The outside residue below is listed separately.

| Clause | Status | Reading |
|---|---|---|
| §8 Lexical Conventions | covered | `Lexical.dfy`. The E4X goal symbols are `InputElementRegExp :: XMLMarkup`, `InputElementXMLTag`, and `InputElementXMLContent`. |
| §8.1 Context Keywords | covered | `Lexical.dfy`. `each`, `xml`, and `namespace` are context keywords and identifiers. |
| §8.2 Punctuators | covered | `Lexical.dfy`. `..`, `@`, and `::` use longest match. |
| §8.3 XML Initialiser Input Elements | covered | `Lexical.dfy` and `XmlNames.dfy`. `XMLName` is the Fifth Edition `Name`. A backslash is not an escape. `ParsePI` rejects an `xml` target. |
| §9.1.1.1 [[Get]] (P) | covered | `Core.dfy` `Get` and `Heap.dfy` `HeapGet`. |
| §9.1.1.2 [[Put]] (P, V) | covered | `HeapMut.dfy` `XmlPut`. A string becomes text or an attribute value. `defaultNs` is the uri already resolved for step 12.b.i. |
| §9.1.1.3 [[Delete]] (P) | covered | `HeapMut.dfy` `XmlDelete`. |
| §9.1.1.4 [[DeleteByIndex]] (P) | covered | `Internal.dfy` and `HeapMut.dfy` `XmlDeleteByIndex`. |
| §9.1.1.5 [[DefaultValue]] (hint) | covered | `Internal.dfy` `DefaultValue`. |
| §9.1.1.6 [[HasProperty]] (P) | covered | `Core.dfy` `HasProperty`. |
| §9.1.1.7 [[DeepCopy]] () | covered | `Internal.dfy` `DeepCopy` and `HeapOps.dfy` `HeapDeepCopy`. |
| §9.1.1.8 [[Descendants]] (P) | covered | `Internal.dfy` `Descendants`. |
| §9.1.1.9 [[Equals]] (V) | covered | `Internal.dfy`. |
| §9.1.1.10 [[ResolveValue]] () | covered | `Internal.dfy` and `HeapMut.dfy` `XmlResolve`. |
| §9.1.1.11 [[Insert]] (P, V) | covered | `HeapMut.dfy` `XmlInsert`. |
| §9.1.1.12 [[Replace]] (P, V) | covered | `HeapMut.dfy` `XmlReplace`. |
| §9.1.1.13 [[AddInScopeNamespace]] (N) | covered | `Names.dfy` and `HeapMut.dfy` `HeapAddInScope`. Steps 2.f and 2.g are the `[[Prefix]]` note in the outside list. |
| §9.2.1.1 [[Get]] (P) | covered | `E4XListPrototype.dfy` `Get` and `Heap.dfy` `ListGet`. |
| §9.2.1.2 [[Put]] (P, V) | covered | `HeapMut.dfy` `ListPut`. |
| §9.2.1.3 [[Delete]] (P) | covered | `HeapMut.dfy` `ListDelete`. |
| §9.2.1.4 [[DefaultValue]] (hint) | covered | `Internal.dfy` `DefaultValueList`. |
| §9.2.1.5 [[HasProperty]] (P) | covered | `E4XListPrototype.dfy` `HasProperty`. |
| §9.2.1.6 [[Append]] (V) | covered | `Internal.dfy` and `HeapMut.dfy` `ListAppend`. |
| §9.2.1.7 [[DeepCopy]] () | covered | `Internal.dfy` `DeepCopyList`. |
| §9.2.1.8 [[Descendants]] (P) | covered | `Internal.dfy` `ListDescendants`. |
| §9.2.1.9 [[Equals]] (V) | covered | `Internal.dfy`. |
| §9.2.1.10 [[ResolveValue]] () | covered | `HeapMut.dfy` `ListResolve`. No target, an attribute name, or localName `"*"` is `ResolveNull`. |
| §10.1.1 ToString Applied to the XML Type | covered | `Serialise.dfy` `ToStringFull` (delegates complex `Serializable` XML to `ToXMLStringSpec`; legacy `ToString` kept for non-serializable prototype nodes). |
| §10.1.2 ToString Applied to the XMLList Type | covered | `Internal.dfy` `ToStringListFull` (delegates non-simple `SerializableList` to `ToXMLStringList`; legacy `ToStringList` kept for non-serializable prototype nodes). |
| §10.2.1 ToXMLString Applied to the XML Type | covered | `Serialise.dfy` `ToXMLStringSpec`. |
| §10.2.1.1 EscapeElementValue (s) | covered | `Serialise.dfy` `EscapeElementValue`. |
| §10.2.1.2 EscapeAttributeValue (s) | covered | `Serialise.dfy` `EscapeAttributeValue`. |
| §10.2.2 ToXMLString Applied to the XMLList Type | covered | `Serialise.dfy` `ToXMLStringList`. |
| §10.3.1 ToXML Applied to the String Type | covered | `ToXml.dfy` `ToXMLFromString`. |
| §10.3.2 ToXML Applied to a W3C XML Information Item | covered | `Infoset.dfy`. The caller passes the information item. |
| §10.3.2.1 MapInfoItemToXML (i) | covered | `Infoset.dfy` `MapInfoItemToXML`. |
| §10.4.1 ToXMLList Applied to the String Type | covered | `ToXml.dfy` `ToXMLListFromString`. |
| §10.5.1 ToAttributeName Applied to the String Type | covered | `Names.dfy` `ToAttributeName`. |
| §10.6.1 ToXMLName Applied to the String Type | covered | `Convert.dfy` `ToXMLNameString`. Steps 1 and 2 and `"*"` are this function. A plain name is step 3: `QNameConstruct` with the walked uri. `1.0`, `0x10`, and `1e2` stay `XmlNameResidue`. |
| §11.1 Primary Expressions | residue | Outside residue, not in the ratio. "While (true) a. If there are no more objects on the scope chain, i. Throw a ReferenceException b. Let o be the next object on the scope chain." The Syntax productions are evaluated by §11.1.1–§11.1.5. |
| §11.1.1 Attribute Identifiers | covered | `Identifiers.dfy` `AttributeFromSelector`, `AttributeFromQualified`, and `AttributeFromExpression`. The operands are already evaluated. |
| §11.1.2 Qualified Identifiers | covered | `Identifiers.dfy` `QualifiedIdentifier`. `anyname`, a Namespace, a QName with a uri, a raw string, and a null-uri QName. A bracket operand that is not a string is `QualResidue`. |
| §11.1.3 Wildcard Identifiers | covered | `Identifiers.dfy` `WildcardIdentifier`. Step 1 returns `anyname`. |
| §11.1.4 XML Initialiser | covered | `Initialiser.dfy`. A hole is already a string or an XML value. The end tag is `XMLTagName`. |
| §11.1.5 XMLList Initialiser | covered | `Initialiser.dfy`. The result is `ToXMLListFromString` of the concatenated content. |
| §11.2.1 Property Accessors | covered | `Heap.dfy` `HeapGet` and `ListGet`, and `HeapMut.dfy` `AssignXml` and `DeleteXmlRef`, when the base is already XML or XMLList and the name is already a key. `ToObject` and `ToString` of a general name are outside residue. |
| §11.2.2 Function Calls | residue | Outside residue, not in the ratio. "Return the result of calling the operation CallMethod(r, args)" |
| §11.2.2.1 CallMethod (r, args) | residue | Outside residue, not in the ratio. "Let r0 be a new Reference with base object = ToObject(ToString(base)) and property name = P" and "Return the result of calling the [[Call]] method of f providing base as the this value and the list args as the argument values" |
| §11.2.3 XML Descendant Accessor | covered | `Accessors.dfy` `DescendantsByIdent`. The base is already XML or XMLList. A plain name is `ChildQuery(localName, walked uri)`. A residue spelling does not become a `ChildQuery`. |
| §11.2.4 XML Filtering Predicate Operator | covered | `Accessors.dfy` `FilterAccessor` and `FramedChildEquals`. The predicate is `FilterTrue`, `FilterFalse`, `FilterKind`, `FilterLocalName`, or a child key compared with a string. Steps 6.a and 6.d push and pop the frame. Steps 6.b and 6.c stay residue. |
| §11.3.1 The delete Operator | covered | `HeapMut.dfy` `DeleteXmlRef` and `DeleteListRef`. The section adds no steps beyond `[[Delete]]`. |
| §11.3.2 The typeof Operator | covered | `Internal.dfy` `TypeofE4X`. XML and XMLList return `"xml"`. The other rows of the table are ECMA-262. |
| §11.4 Additive Operators | covered | The production is the one §11.4.1 evaluates. This section adds no other additive production. |
| §11.4.1 The Addition Operator (+) | covered | `Internal.dfy` `XmlAddition`, step 5, when both operands are XML or XMLList. Steps 6–9 are outside residue. |
| §11.5.1 The Abstract Equality Comparison Algorithm | covered | `Internal.dfy` and `Names.dfy`. Steps 3.a, 3.b, and 3.c, and step 4 when the other operand is already a string. Steps 3.d–3.i and 5–13 are outside residue. |
| §11.6.1 XML Assignment Operator | covered | `HeapMut.dfy` `AssignXml`. The section adds no steps beyond `[[Put]]`. |
| §11.6.2 XMLList Assignment Operator | covered | `HeapMut.dfy` `AssignList`. The section adds no steps beyond `[[Put]]`. |
| §11.6.3 Compound Assignment (op=) | covered | XML `+=` is `LeftHandSide = LeftHandSide + AssignmentExpression`: §11.4.1 step 5, then §11.6.1 or §11.6.2. The Semantics name `[[Get]]` and `[[Put]]`. Other compound operators are not this production. |
| §12.1 The default xml namespace Statement | covered | `Statements.dfy` `DefaultXmlNamespace`. `new Namespace("", s)` is written on the innermost carrying frame. A function that contains the statement pushes a frame and pops it on return. |
| §12.1.1 GetDefaultNamespace () | covered | `Scope.dfy` `GetDefaultNamespace`. The walk returns the first `[[DefaultNamespace]]`, or TypeError when none carries it. The initial chain is one frame holding `NamespaceZero()`. |
| §12.2 The for-in Statement | covered | `Statements.dfy` `ForIn`. An XML value becomes a one-item list, so the name is `"0"` and the value is the node. Break, continue, labels, and completion records are outside residue. |
| §12.3 The for-each-in Statement | covered | `Statements.dfy` `ForEach`. The loop binds values. Break, continue, labels, and completion records are outside residue. |
| §13.1.2.1 isXMLName (value) | covered | `Names.dfy` `IsXmlName` and `IsXmlNameQName`. The argument is already a string or a QName. The namespace uri does not change the `NCName` result. |
| §13.2.1 The Namespace Constructor Called as a Function | covered | `Names.dfy`. A Namespace argument is returned. Any other argument is §13.2.2. These values have no identity, so the copy and the returned value are the same Namespace. |
| §13.2.2 The Namespace Constructor | covered | `Names.dfy` `NamespaceZero`, `NamespaceCopy`, `NamespaceFromUriString`, `NamespaceFromQName`, `NamespaceFromNullUriQName`, and `NamespaceTwo`. Step 3.c for a null-uri QName is `ToString` of null, the string `"null"`, and the prefix stays undefined. Other `ToString` stays out. The prefix note is not applied. |
| §13.2.4.2 Namespace.prototype.toString() | covered | `Names.dfy` `NamespacePrototypeToString` and `Namespace.js#toString`. The result is `uri`. |
| §13.3.1 The QName Constructor Called as a Function | covered | `Names.dfy` `QNameCopy` when the argument is a QName. Any other argument follows §13.3.2. |
| §13.3.2 The QName Constructor | covered | `Names.dfy` `QNameCopy` and `QNameConstruct`. `"*"` is `QnAbsent`. A null namespace is `QnNull`. A Namespace argument is `QnNamespace`. An omitted namespace other than `"*"` is `GetDefaultNamespace`, then `QnNamespace`. `[[Prefix]]` is not stored. `ToString` of a Name that is not already a string stays out. |
| §13.3.4.2 QName.prototype.toString() | covered | `Names.dfy` `QNamePrototypeToString`. This is the `*::` / `uri::` spelling. `QNameToString` remains the brace encoding. |
| §13.3.5.4 [[GetNamespace]] ([InScopeNamespaces]) | covered | `Names.dfy`. A null uri throws. The earliest matching uri is chosen. The prefix note is outside residue. |
| §13.4.1 The XML Constructor Called as a Function | covered | `Convert.dfy` `ToXMLDispatch` and `ToXml.dfy` `ToXMLFromString`. Null, undefined, and an omitted argument become the empty string. |
| §13.4.2 The XML Constructor | covered | The same conversion as §13.4.1, then `[[DeepCopy]]`. `DeepCopy(x) == x` because the immutable tree has no separate identity. |
| §13.4.3.7 XML.settings() | covered | `Settings.dfy` `Settings`. The result copies the five properties. |
| §13.4.3.8 XML.setSettings ([Settings]) | covered | `Settings.dfy` `SetSettings`. `prettyIndent` is an `int`. A non-integer Number is outside residue. |
| §13.4.3.9 XML.defaultSettings() | covered | `Settings.dfy` `DefaultSettings`. The four flags are true and `prettyIndent` is 2. |
| §13.4.3.10 [[HasInstance]] (V) | covered | `Internal.dfy` `HasInstance`. True for an XML value and for an XMLList. Steps 5–6 are outside residue. |
| §13.4.4.2 XML.prototype.addNamespace (namespace) | covered | `Names.dfy` and `HeapMut.dfy` `HeapAddInScope` (including §9.1.1.13 step 2.a empty-URI guard). |
| §13.4.4.3 XML.prototype.appendChild (child) | covered | `HeapMut.dfy` `AppendChild`. |
| §13.4.4.4 XML.prototype.attribute (attributeName) | covered | `Prototype.dfy` `attribute` (string) and `Accessors.dfy` `AttributeByName` (string or `QName`). |
| §13.4.4.5 XML.prototype.attributes() | covered | `Prototype.dfy` `attributes`. The model passes `AttrQuery("*", None)`. See the outside list. |
| §13.4.4.6 XML.prototype.child (propertyName) | covered | `Internal.dfy` `ChildIndex` (canonical uint32 string) and `Accessors.dfy` `ChildByName` (uint32 index, `"*"`, `"@attr"`, plain string via `GetDefaultNamespace`, or `QName`). |
| §13.4.4.7 XML.prototype.childIndex() | covered | `Heap.dfy` `ChildIndex`. |
| §13.4.4.8 XML.prototype.children() | covered | `Prototype.dfy` `children`. |
| §13.4.4.9 XML.prototype.comments() | covered | `Prototype.dfy` `comments`. |
| §13.4.4.10 XML.prototype.contains (value) | covered | `Internal.dfy` `Contains`. |
| §13.4.4.11 XML.prototype.copy() | covered | `Internal.dfy` `Copy`. |
| §13.4.4.12 XML.prototype.descendants ([name]) | covered | `Internal.dfy` and `Accessors.dfy` `DescendantsByIdent`. |
| §13.4.4.13 XML.prototype.elements ([name]) | covered | `Prototype.dfy` `elements` and `Accessors.dfy` `ElementsByName` (`ToXMLName` via `GetDefaultNamespace` or `QName`). |
| §13.4.4.14 XML.prototype.hasOwnProperty (P) | covered | `Internal.dfy` `HasOwnPropertyInstance` and `Accessors.dfy` `HasOwnPropertyByName` (uint32 index, `"*"`, `"@attr"`, plain string via `GetDefaultNamespace`, or `QName`). |
| §13.4.4.15 XML.prototype.hasComplexContent() | covered | `Prototype.dfy` `hasComplexContent`. |
| §13.4.4.16 XML.prototype.hasSimpleContent() | covered | `Prototype.dfy` `hasSimpleContent`. |
| §13.4.4.17 XML.prototype.inScopeNamespaces() | covered | `Heap.dfy` `InScopeNamespacesOf`. `Names.dfy` is the parent-null case. |
| §13.4.4.18 XML.prototype.insertChildAfter (child1, child2) | covered | `HeapMut.dfy` `InsertChildAfter`. |
| §13.4.4.19 XML.prototype.insertChildBefore (child1, child2) | covered | `HeapMut.dfy` `InsertChildBefore`. |
| §13.4.4.20 XML.prototype.length() | covered | `Prototype.dfy` `length`. |
| §13.4.4.21 XML.prototype.localName() | covered | `Prototype.dfy` `localName`. |
| §13.4.4.22 XML.prototype.name() | covered | `Prototype.dfy` `name`. |
| §13.4.4.23 XML.prototype.namespace ([prefix]) | covered | `Heap.dfy` `NamespaceOfOmitted` and `NamespaceOfPrefix`. A prefix argument is already a string. |
| §13.4.4.24 XML.prototype.namespaceDeclarations() | covered | `Heap.dfy` `NamespaceDeclarationsOf`. |
| §13.4.4.25 XML.prototype.nodeKind() | covered | `Prototype.dfy` `nodeKind`. |
| §13.4.4.26 XML.prototype.normalize() | covered | `Internal.dfy` `Normalize` (with `NormalizedSeq` invariant); runtime mutates in place via `edit.js#normalizeXml`. |
| §13.4.4.27 XML.prototype.parent() | covered | `Heap.dfy` `ParentOf`. |
| §13.4.4.28 XML.prototype.processingInstructions ([name]) | covered | `Prototype.dfy` `processingInstructions` and `Accessors.dfy` `PIsByName` (`ToXMLName` + `QName`). |
| §13.4.4.29 XML.prototype.prependChild (value) | covered | `HeapMut.dfy` `PrependChild`. |
| §13.4.4.30 XML.prototype.propertyIsEnumerable (P) | covered | `Internal.dfy` `PropertyIsEnumerable` (accepts `"0"` or numeric `0`). |
| §13.4.4.31 XML.prototype.removeNamespace (namespace) | covered | `Names.dfy`. Step 8.a is printed with `=` in both editions and is read as a comparison. |
| §13.4.4.32 XML.prototype.replace (propertyName, value) | covered | `HeapMut.dfy` `ReplaceCall` and `ReplaceByString` (step 4 canonical uint32 index; step 5 `"*"`, plain string via `GetDefaultNamespace`, or `QName`). No match returns `x`. |
| §13.4.4.33 XML.prototype.setChildren (value) | covered | `HeapMut.dfy` `SetChildren`. |
| §13.4.4.34 XML.prototype.setLocalName (name) | covered | `Names.dfy`. The name is already a string or a QName. |
| §13.4.4.35 XML.prototype.setName (name) | covered | `Names.dfy` `SetName` and `HeapSetName.dfy` `HeapSetName`. Step 3 is the one-argument constructor. `QNamePrefix` is `None`. A present uri is `NamespaceTwo(None, uri)`. A null uri is `NamespaceFromNullUriQName`. An attribute with a parent calls `[[AddInScopeNamespace]]` on that parent. Text and comment return unchanged. `[[Prefix]]` is not stored. A Boolean, Number, or Object name is not accepted. |
| §13.4.4.36 XML.prototype.setNamespace (ns) | covered | `Names.dfy` `SetNamespace` (parentless) and `HeapSetName.dfy` `HeapSetNamespace` (step 4.b calls `[[AddInScopeNamespace]]` on an attribute's `[[Parent]]`). |
| §13.4.4.37 XML.prototype.text() | covered | `Prototype.dfy` `text`. |
| §13.4.4.38 XML.prototype.toString() | covered | `Serialise.dfy` `ToStringFull` (delegates complex `Serializable` XML to `ToXMLStringSpec` per §10.1.1 step 3; legacy `ToString` kept for non-serializable prototype nodes). |
| §13.4.4.39 XML.prototype.toXMLString() | covered | `Serialise.dfy` `ToXMLStringSpec`. Step 1 is §10.2.1. |
| §13.4.4.40 XML.prototype.valueOf() | covered | The step returns this XML value, which is the node. `Prototype.dfy` `valueOf` is the string-value helper used by `ToString`, not this method. |
| §13.5.1 The XMLList Constructor Called as a Function | covered | `Convert.dfy` `ToXMLListDispatch` and `ToXml.dfy` `ToXMLListFromString`. Null, undefined, and an omitted argument become the empty string. |
| §13.5.2 The XMLList Constructor | covered | An XMLList argument is that sequence. The model has no identity that would distinguish the shallow copy. Any other value is §13.5.1. `[[TargetObject]]` and `[[TargetProperty]]` are not fields of `seq<XMLNode>`. |
| §13.5.4.2 XMLList.prototype.attribute (attributeName) | covered | `Internal.dfy` `ListAttribute` (string) and `Accessors.dfy` `ListAttributeByName` (string or `QName`). |
| §13.5.4.3 XMLList.prototype.attributes() | covered | `E4XListPrototype.dfy` `attributes`. |
| §13.5.4.4 XMLList.prototype.child (propertyName) | covered | `Internal.dfy` `ChildIndexList` (canonical uint32 string) and `Accessors.dfy` `ChildListByName` (uint32 index, `"*"`, `"@attr"`, plain string via `GetDefaultNamespace`, or `QName`). |
| §13.5.4.5 XMLList.prototype.children() | covered | `E4XListPrototype.dfy` `children`. |
| §13.5.4.6 XMLList.prototype.comments() | covered | `E4XListPrototype.dfy` `comments`. |
| §13.5.4.8 XMLList.prototype.contains (value) | covered | `Internal.dfy` `ListContains`. |
| §13.5.4.9 XMLList.prototype.copy() | covered | `Internal.dfy` `CopyList`. |
| §13.5.4.10 XMLList.prototype.descendants ([name]) | covered | `Internal.dfy` `ListDescendants`. |
| §13.5.4.11 XMLList.prototype.elements ([name]) | covered | `E4XListPrototype.dfy` `elements` and `Accessors.dfy` `ListElementsByName` (`ToXMLName` + `QName`). |
| §13.5.4.12 XMLList.prototype.hasOwnProperty (P) | covered | `Internal.dfy` `HasOwnPropertyList` and `Accessors.dfy` `HasOwnPropertyListByName` (uint32 index, `"*"`, `"@attr"`, plain string via `GetDefaultNamespace`, or `QName`). |
| §13.5.4.13 XMLList.prototype.hasComplexContent() | covered | `E4XListPrototype.dfy` `hasComplexContent`. |
| §13.5.4.14 XMLList.prototype.hasSimpleContent() | covered | `E4XListPrototype.dfy` `hasSimpleContent`. |
| §13.5.4.15 XMLList.prototype.length() | covered | `E4XListPrototype.dfy` `length`. |
| §13.5.4.16 XMLList.prototype.normalize() | covered | `Internal.dfy` `NormalizeList` (with `NormalizedSeq` invariant); runtime mutates in place via `edit.js#normalizeList`. |
| §13.5.4.17 XMLList.prototype.parent() | covered | `Heap.dfy` `ListParent`. |
| §13.5.4.18 XMLList.prototype.processingInstructions ([name]) | covered | `E4XListPrototype.dfy` `processingInstructions` and `Accessors.dfy` `ListPIsByName` (`ToXMLName` + `QName`). |
| §13.5.4.19 XMLList.prototype.propertyIsEnumerable (P) | covered | `Internal.dfy` `PropertyIsEnumerableList` (accepts canonical uint32 string or numeric index). |
| §13.5.4.20 XMLList.prototype.text() | covered | `E4XListPrototype.dfy` `text`. |
| §13.5.4.21 XMLList.prototype.toString() | covered | `Internal.dfy` `ToStringListFull` (delegates non-simple `SerializableList` to `ToXMLStringList` per §10.1.2 step 2; legacy `ToStringList` kept for non-serializable prototype nodes). |
| §13.5.4.22 XMLList.prototype.toXMLString() | covered | `Serialise.dfy` `ToXMLStringList`. |
| §13.5.4.23 XMLList.prototype.valueOf() | covered | `E4XListPrototype.dfy` `valueOf`. Length-1 XML-only methods forward via `Accessors.dfy` `SingleXmlItem` (§13.5.4). |

### Outside residue

These items are not in the ratio. The three residue rows above are the units in this list. The other rows are steps inside a covered unit, or text that is not a unit.

| Place | Quote | What remains |
|---|---|---|
| §10.6.1 step 3, numeric spellings | Return a QName object created as if by calling the constructor new QName(s) | A plain name is `ToXMLNameString` through `GetDefaultNamespace`. `1.0`, `0x10`, and `1e2` stay `XmlNameResidue`. |
| §11.1 steps 3.a–3.b | While (true) a. If there are no more objects on the scope chain, i. Throw a ReferenceException b. Let o be the next object on the scope chain. | Identifier resolution is not the §12.1.1 walk. The identifier and initialiser productions are the child units. |
| §11.1.2 step 4, non-string bracket | Return a new QName created as if by calling the constructor new QName(GetValue(ns), localName) | `anyname`, a Namespace, a QName, a raw string, and a null-uri QName are `QualifiedIdentifier`. `QualResidue` is a bracket operand that is not a string. The prefix note is not applied. |
| §11.2.1 steps 2 and 6 | Let o = ToObject(GetValue(oRef)) | Step 6 returns a Reference whose property name is `ToString(p)`. When the base is already XML or XMLList and the name is already a key, the E4X operations are `[[Get]]`, `[[Put]]`, and `[[Delete]]`. |
| §11.2.2 step 3 | Return the result of calling the operation CallMethod(r, args) | No function-call evaluator. |
| §11.2.2.1 steps 3.f.i and 7 | Let r0 be a new Reference with base object = ToObject(ToString(base)) and property name = P | Step 7 calls `[[Call]]`. Method lookup is not modeled. |
| §11.2.4 steps 6.b–6.c | Let ref be the result of evaluating Expression using the augmented scope chain of step 6a. Let match = ToBoolean(GetValue(ref)) | Steps 6.a and 6.d push and pop a frame that holds the item and does not carry `[[DefaultNamespace]]`. The predicate is the four tests or `FramedChildEquals`. An arbitrary expression and `ToBoolean` of a general value stay residue. |
| §11.4.1 steps 6–9 | Let pLeft = ToPrimitive(left). Let pRight = ToPrimitive(right). If Type(pLeft) is String or Type(pRight) is String, return the result of concatenating ToString(pLeft) and ToString(pRight). Else apply the addition operation to ToNumber(pLeft) and ToNumber(pRight) | Step 5, both operands XML or XMLList, is `XmlAddition`. |
| §11.5.1 steps 3.d–3.i and 5–13 | If Type(x) is undefined, return true | Steps 3.e–3.i continue through the same-type cases, and steps 5–13 are the ECMA-262 conversions. Steps 3.a–3.c are verified. Step 4 stays for an operand that is already a string. |
| §11.6.3, operators other than XML `+=` | E4X extends the semantics of the compound assignment operator by providing more elaborate [[Get]] and [[Put]] methods | The Syntax production in this section is `+=` only. `-=` and the other ECMA-262 compound operators are not transcribed. |
| §12.2 step 6.b.vi and §12.3 step 6.b.vi | If s.type is break and s.target is in the current label set, return (normal, V, empty) | `ForIn` and `ForEach` yield the numeric names or the values of an XML or XMLList. The host may lower that sequence. Completion records are not modeled. A non-XML object stays out. |
| §13.2.2 step 3.c, other than a null-uri QName | Else i. Let n.uri = ToString(uriValue) | `NamespaceFromNullUriQName` covers a QName whose uri is null. `ToString` of null is `"null"`. `ToString` of Boolean, Number, and Object is not this function. |
| §13.4.3.8 step 2.e | If Type(settings.prettyIndent) is Number i. Let XML.prettyIndent = settings.prettyIndent | `prettyIndent` is an `int`. Non-integer ECMA-262 Numbers are outside the record. The initial value 2 is an integer. |
| §13.4.3.10 steps 5–6 | Let objProto = V.[[Prototype]]. while (objProto is not null) | `HasInstance` is true for XML and for XMLList. The ECMA-262 prototype walk is not re-encoded. |
| §13.4.4.5 step 1 | Return the result of calling the [[Get]] method of x with argument ToAttributeName("*") | `ToAttributeName("*")` is `QName(Some(""), "*")`. `attributes()` passes `AttrQuery("*", None)` and returns every attribute. |
| `[[Prefix]]` notes | NOTE implementations that preserve prefixes in qualified names may also set q.[[Prefix]] to undefined | `QName` stays `(uri: Option<string>, localName)`. The same note on §13.2.2 step 3.b, §13.3.2 step 7, §13.3.5.4 steps 3 and 4, and §9.1.1.13 steps 2.f and 2.g is not applied. |
| Other numeric spellings | If ToString(ToUint32(s)) == ToString(s), throw a TypeError exception | The test is `IsNonNegativeIntString`: canonical non-negative decimal digits `< 2^32` (`< 4294967296`, matching ECMA-262 §7.1.7 `ToUint32`). `1.0`, `0x10`, `1e2`, and leading zeros stay residue for `ToXMLName`; `"4294967296"` and above are non-numeric QNames. |
| ToString and ToPrimitive of Boolean, Number, and ordinary Object | Boolean Return ToString(input argument). Number Return ToString(input argument). Object Apply the following steps: 1. Let p be the result of calling ToPrimitive(input argument, hint String) | These rows sit on §10.2, §10.3, §10.4, §10.5, and §10.6, which are container headings and not units. The throw rows and the rows whose operand is already a string, XML, or XMLList are the covered reading. |
| Annex A | The semantics of the domNode method are implementation dependent. | `domNodeList` is the same. `xpath` evaluates an XPath expression under the W3C XPath Recommendation. Annex A is not a unit. The FontoXPath query backend and the E5X query syntax are outside ECMA-357. |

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

Printed defects and spec-conflict resolutions recorded in `Serialise.dfy` (and mirrored in `packages/runtime/src/specstring.js`) for §10.2.1. Both editions print the indent loops the same way (`references/ECMA-357.pdf`, June 2004, the closing-indent loop).

- **Spec conflict & precedence (ECMA-357 §10.2.1 steps 11.b.i / 15.b.i vs. Namespaces in XML 1.0 3rd Ed. §6.2):** Default namespaces do not apply directly to attribute names in XML; an unprefixed attribute is always in no namespace (`""`), and a namespaced attribute (`uri != ""`) cannot bind to `prefix == ""`. **Precedence:** Namespaces in XML 1.0 Third Edition §6.2 wins over literal ECMA-357 §10.2.1 steps 11.b.i and 15.b.i. Accordingly, `EnsureAttrDeclared`, `GetAttrNamespace`, and `FreshAttrPrefix` never select or invent the empty prefix `""` for a namespaced attribute (always starting at `"n0"`, `"n1"`, …), and `EmitOneAttr` resolves attribute prefixes against `ancestors + decls` so emitted prefixes always match an in-scope or emitted `xmlns:prefix` declaration.
- Step 11 stores every name's namespace in one variable. Steps 13 and 25 read it beside `x.[[Name]].localName`. The model writes `[[GetNamespace]]` of `x.[[Name]]`.
- Step 15.b names the attribute `an` and then reads `a.[[Name]]`. The model reads `an.[[Name]]`. Step 15.b.iii.1 writes `namespace.prefix` after step 15.b.ii has set `ans.prefix`. The model writes `ans.prefix`.
- Step 20 writes `XML.PrettyIndent`. §13.4.3.6 names the property `prettyIndent`.
- Step 3 indents with `for i = 0 to IndentLevel-1`. Step 23.b indents with `for i = 0 to IndentLevel`. §7.1.3 includes the end index, so the end tag receives `IndentLevel + 1` spaces.
- §7.1.3 leaves set order implementation-dependent. Attributes are emitted in list order, then the namespace declarations from steps 10 and 11, in list order.
- Step 11.b.i leaves the fresh prefix implementation-defined and prefers the empty string for elements. The model uses `""` when it is free for elements, then the first of `"n0"`, `"n1"`, … that is free (for attributes, `"n0"`, `"n1"`, … only, per Namespaces in XML 1.0 §6.2 above).
- "A LineTerminator" has no production in ECMA-357. The model uses U+000A, the `<LF>` character named in §8. XML whitespace is `<SP>`, `<TAB>`, `<CR>`, and `<LF>` (§8).

Readings recorded for §10.3.1, §10.3.2.1, and §10.4.1:

- The §10.3.1 note allows any mechanism with the same semantics. Text is one run per contiguous character sequence. `ignoreWhitespace` sees that whole run. Step 6.k.iii.3's per-character skip is not also applied.
- `[[Parent]]` is not a field. Returned nodes are already parentless. `[[TargetObject]]` and `[[TargetProperty]]` are not fields of `seq<XMLNode>`.
- Steps 5.c and 6.c may copy `[prefix]` onto the QName. `QName` has no `[[Prefix]]`, so those notes are not applied.
- The Map-to note allows Let when the result is not a live foreign wrapper. The mapping builds a new `XMLNode`.
- `[attributes]` and `[in-scope namespaces]` are sets. §7.1.3 leaves set order implementation-dependent. The parser stores source order, with the implicit `xml` binding first. Step 6.f omits prefix `xml`.
- Duplicate `xmlns` or `xmlns:prefix` declarations on the same start tag are rejected as a syntax error per XML 1.0 Fifth Edition §3.1 (WFC: Unique Att Spec) and Namespaces in XML 1.0 Third Edition §3 (`XmlParse.dfy#ApplyDeclsSeen` and `fromString.js#hasDuplicateXmlnsDecl`), while nested child redeclaration (shadowing) remains valid.
- The fragment has no DTD. Only the five predefined entities are declared. A document type declaration fails the parse. Attribute values use the CDATA normalization in XML 1.0 §3.3.3. Line breaks are normalized by XML 1.0 §2.11 before parsing.
- §10.4's Object row says to convert the string with §10.3.1 (it names XML, not XMLList). That row still calls ECMA-262 `ToString` and is not modeled.

Printed defects and mutation semantics recorded in `HeapMut.dfy`:

- §9.1.1.2 step 6.e.ii removes that attribute and keeps the first match. The printed `[[Delete]](j.[[Name]])` would take the element path.
- §9.1.1.11 (`XmlInsert`) shifts existing children at and after index `i` right for all value variants (`VString`, `VXml`, and `VList`), and leaves the store unchanged when `i` is greater than `[[Length]]`.
- §9.1.1.11 / §9.1.1.12 step 6 (`PlaceOne` / `placeChild`) converts an `Attribute` value — whether standalone or inside an `XMLList` — into a `Text` node of its string value rather than attaching it to `[[Attributes]]`.
- §9.1.1.12 with `i` past `[[Length]]` appends one value, or the list, and does not keep a gap.
- §9.2.1.2 (`ListPut` / `AssignList`) returns `ListPutOutcome` so `TypeError` and `AncestorError` from underlying `[[Put]]` / `[[Replace]]` propagate rather than returning silently. Non-numeric `[[Put]]` on a list of length `> 1` returns unchanged per literal ECMA-357 2nd Edition §9.2.1.2 step 3; a single `XML` node resolved in step 3.a.ii always has length 1 regardless of child count.
- §9.2.1.2 step 2.c.viii.2 does not copy a name onto a text node.
- A text node created where the list is not an XML parent has parent null.
- §13.4.4.32 with no matching child returns `x`.
- `setChildren` of a string uses `[[Put]]("*")`, so it is not the primitive-assign path.
- `@*` fails `IsXmlName`, so `[[Put]]` does not allocate an attribute.
- When the host has no children, the predecessor loop in §9.2.1.2 step 2.c.viii would call `[[Insert]]("1")`. `ChildPos` appends.
- `AttributeForIndex` does not allocate a local name that is not an NCName.

---

The sections below are the original roadmap. The Dafny checkpoint and the Phase 4 scoreboard are the current record. Verification counts, “not started” lists, and the `DepthBound` axiom note in these sections describe that roadmap.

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

> **Historical notes.** From here through "How to verify everything", the text is the original roadmap. Where it disagrees with the overview, the Dafny checkpoint, or the Phase 4 scoreboard, those sections win. There is no `lib/` directory. The Babel plugin is `packages/babel-plugin`, it targets Babel 7, and it calls `@e5x/runtime` rather than `simple4x`. Phase 2 is done. `bignumber.js` is a root devDependency of the Dafny oracle, not a dependency of `@e5x/runtime`.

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
