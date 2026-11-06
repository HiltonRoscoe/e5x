# E4X / Dafny High-Assurance Prototype

Working project name: **E5X** — E4X with modern DX and XQuery annex.

This directory contains a formal, machine-verified implementation of a
**read-only subset of ECMA-357 (ECMAScript for XML)** written in
[Dafny](https://dafny.org/), with JavaScript as the compilation target.

---

## Rationale: why Dafny?

E4X's core data model is deceptively subtle.  The spec defines:

- Five node kinds with different structural rules
- A wildcard `[[Get]]("*")` that returns *all* children (including text/comment/PI nodes)
  — subtly different from `elements("*")` which returns *only element* children
- A numeric-index blur: every single XML object "is" a length-1 XMLList

These invariants are easy to violate in a dynamically-typed JavaScript runtime.
Dafny lets us **prove** them hold for every input, and then compile to idiomatic
JavaScript that carries zero proof overhead at runtime.

---

## Spec subset implemented

| Spec section | Content | Status |
|---|---|---|
| §9.1   | XML Type — internal properties, well-formedness | ✅ `Types.dfy` |
| §9.2   | XMLList Type | ✅ `Types.dfy` |
| §9.1.1.1 | `[[Get]](P)` — read path | ✅ `Core.dfy` |
| §9.1.1.6 | `[[HasProperty]](P)` | ✅ `Core.dfy` |
| §13.2  | Namespace objects | ✅ `Types.dfy` |
| §13.3  | QName objects | ✅ `Types.dfy` |
| §13.4.4.5  | `XML.prototype.attributes()` | ✅ `Prototype.dfy` |
| §13.4.4.8  | `XML.prototype.children()` | ✅ `Prototype.dfy` |
| §13.4.4.9  | `XML.prototype.comments()` | ✅ `Prototype.dfy` |
| §13.4.4.13 | `XML.prototype.elements([name])` | ✅ `Prototype.dfy` |
| §13.4.4.15 | `XML.prototype.hasComplexContent()` | ✅ `Prototype.dfy` |
| §13.4.4.16 | `XML.prototype.hasSimpleContent()` | ✅ `Prototype.dfy` |
| §13.4.4.20 | `XML.prototype.length()` | ✅ `Prototype.dfy` |
| §13.4.4.21 | `XML.prototype.localName()` | ✅ `Prototype.dfy` |
| §13.4.4.22 | `XML.prototype.name()` | ✅ `Prototype.dfy` |
| §13.4.4.25 | `XML.prototype.nodeKind()` | ✅ `Prototype.dfy` |
| §13.4.4.28 | `XML.prototype.processingInstructions([name])` | ✅ `Prototype.dfy` |
| §13.4.4.37 | `XML.prototype.text()` | ✅ `Prototype.dfy` |
| §13.5.4.13 | `XMLList.prototype.hasComplexContent()` | ✅ `E4XListPrototype.dfy` |
| §13.5.4.14 | `XMLList.prototype.hasSimpleContent()` | ✅ `E4XListPrototype.dfy` |
| §13.5.4.23 | `XMLList.prototype.valueOf()` | ✅ `E4XListPrototype.dfy` |
| §10.1.2 / §13.5.4.21 | `ToString` on XMLList / `toString()` | ✅ `Internal.dfy` `ToStringList` |
| §9.4, §10.1, §10.3–§10.6 | `anyname` and the in-scope conversion rows | ✅ `Convert.dfy` |
| §13.2.2 step 3.b | QName argument to `Namespace` | ✅ `Names.dfy` `NamespaceFromQName` |
| §13.4.4.6, §13.5.4.4 | numeric `child` | ✅ `Internal.dfy` `ChildIndex`, `ChildIndexList` |
| §13.5.4.16 | `XMLList.prototype.normalize` | ✅ `Internal.dfy` `NormalizeList` |
| §8.1–§8.3 | Context keywords, `..` `@` `::`, XML initialiser input elements | ✅ `Phase2.dfy` |
| §11.1.1–§11.1.5 | Attribute, qualified, and wildcard names; XML and XMLList initialisers | ✅ `Phase2.dfy` |
| §11.2.3, §11.2.4 | Descendant accessor and filter | ✅ `Phase2.dfy` |
| §12.1, §12.2, §12.3 | `default xml namespace`, `for-in`, `for-each-in` | ✅ `Phase2.dfy` |
| §9.1.1.2, §9.1.1.3, §9.1.1.11, §9.1.1.12 | `[[Put]]`, `[[Delete]]`, `[[Insert]]`, `[[Replace]]` on the id store | ✅ `HeapMut.dfy` |
| §9.2.1.2, §9.2.1.3, §9.2.1.10 | List `[[Put]]`, `[[Delete]]`, `[[ResolveValue]]` | ✅ `HeapMut.dfy` |
| §13.4.4.7, §13.4.4.27, §13.5.4.17 | `childIndex` and `parent` | ✅ `Heap.dfy` |
| §13.4.4.17, §13.4.4.23, §13.4.4.24 | In-scope namespaces along parent ids | ✅ `Heap.dfy` |
| §13.4.4.3, §13.4.4.18, §13.4.4.19, §13.4.4.29, §13.4.4.32, §13.4.4.33 | `appendChild`, `insertChildBefore`, `insertChildAfter`, `prependChild`, `replace`, `setChildren` | ✅ `HeapMut.dfy` |
| §11.3.1, §11.6.1, §11.6.2 | `delete` and assignment when the base is XML or XMLList and the name is a key | ✅ `HeapMut.dfy` |

**Out of scope for the immutable prototype:**
- `[[Put]]`, `[[Delete]]`, `[[Insert]]`, `[[Replace]]`, and list `[[Put]]` live on the id store in `HeapMut.dfy`
- `[[DeepCopy]]` of a store node is `HeapOps.dfy` `HeapDeepCopy`
- `toString()` / `toXMLString()` serialisation (§10.1–10.2)
- `for-each-in` statement (§12.3) — intentionally removed in E5X
- XML constructor / parser (§13.4.1–2)

---

## Key verified properties (Lemmas.dfy)

| ID | Statement |
|---|---|
| L1  | `length(x) == 1` for any node |
| L2  | `nodeKind(x) ∈ {"element","attribute","text","comment","processing-instruction"}` |
| L3  | `Get(x, NumericKey(0)) == [x]` (XML-as-length-1-list blur) |
| L4  | `Get(x, NumericKey(i)) == []` for `i ≠ 0` |
| L5  | `HasProperty(x, k) ⟺ |Get(x, k)| > 0` |
| L6  | `Get(x, AttrQuery(...))` contains only Attribute nodes |
| L7  | `Get(x, ChildQuery("foo",_))` contains only Element nodes |
| L8  | `|text(x)| ≤ |x.children|` |
| L9  | `|comments(x)| ≤ |x.children|` |
| L10 | `|elements(x,n)| ≤ |x.children|` |
| L11 | No node in `children(x)` is an Attribute |
| L12 | Every node in `attributes(x)` is an Attribute |
| L13 | For element `x`: `hasSimpleContent ⟺ ¬hasComplexContent` |
| L14 | `|elements("*")| + |text()| + |comments()| + |PIs("*")| = |children()|` |
| L15 | `Get(x, ChildQuery("*", None)) == x.children` |

---

## Critical spec insight: `children()` vs `elements("*")`

This prototype correctly captures a non-obvious distinction in ECMA-357 §9.1.1.1 step 5:

```
// [[Get]] step 5 condition for child x[k]:
(n.localName == "*"  OR  (x[k].class=="element" AND x[k].name.localName == n.localName))
AND
(n.uri == null  OR  (x[k].class=="element" AND n.uri == x[k].name.uri))
```

When `localName == "*"` and `uri == null`:
- **ALL children** are included regardless of kind (element, text, comment, PI)
- This is what `children()` returns

`elements("*")` uses a **different algorithm** that explicitly filters for `[[Class]] == "element"`,
so it returns *only element children*, even if text/comment/PI nodes are present.

Formally (L14/L15): `Get(x,"*") == x.children`, but `elements(x,"*") ⊆ x.children`.

---

## File structure

```
dafny/
  Types.dfy            — §9.1, §9.2, §13.2, §13.3: types, WellFormed, QNameToString, QNamePrototypeToString
  Settings.dfy         — §13.4.3.2–.9: XML constructor settings
  Infoset.dfy          — §10.3.2.1 MapInfoItemToXML
  XmlNames.dfy         — XML 1.0 Fifth Edition Char and Name; Namespaces in XML 1.0 NCName
  XmlParse.dfy         — element fragment for §10.3.1 step 3 and §10.4.1 step 3
  ToXml.dfy            — §10.3.1 ToXMLFromString and §10.4.1 ToXMLListFromString
  Names.dfy            — isXMLName, Namespace and QName constructors, §13.2.2 step 3.b, ToAttributeName, [[GetNamespace]], addNamespace, [[AddInScopeNamespace]], inScopeNamespaces, namespace, namespaceDeclarations, removeNamespace, setLocalName, setNamespace
  Core.dfy             — §9.1.1.1, §9.1.1.6: [[Get]] and [[HasProperty]]
  Prototype.dfy        — §13.4.4: XML.prototype methods (pure functions)
  E4XListPrototype.dfy — §13.5.4 and §9.2.1: XMLList aggregation
  ListLemmas.dfy       — XMLList lemmas
  Serialise.dfy        — §10.1 subset ToXMLString, §10.2 ToXMLStringSpec / ToXMLStringList, §13.4.4.33 ToString
  Construct.dfy        — CreateElement / CreateList (Babel entry points)
  Internal.dfy         — §9.1.1.4–.10, §9.2.1.4/.6/.7/.8/.9, §10.1.2 ToStringList, §11.3.2, §11.4.1 step 5, §13.4.3.10, §13.4.4.6 numeric child, §13.4.4.10 contains, §13.5.4.2/.4/.8/.9/.12/.16/.19, and §13.4.4.26 normalize
  Convert.dfy          — §9.4 anyname, §10.1 AttributeName ToString, in-scope rows of §10.3, §10.4, §10.5, and §10.6
  Phase2.dfy           — §8.1–§8.3, §11.1.1–§11.1.5, §11.2.3, §11.2.4, §12.1, §12.2, §12.3
  Heap.dfy             — id store, parent, childIndex, in-scope walks, [[Get]]
  HeapOps.dfy          — Attach, DetachAt, [[DeepCopy]]
  HeapMut.dfy          — [[Put]], [[Delete]], [[Insert]], [[Replace]], list [[Put]] and [[ResolveValue]]
  Lemmas.dfy           — single-node lemmas L1–L15
  Xdm.dfy              — XDM node store, WellFormed, DepthBound, ghost accessors
  E4xMutations.dfy     — LocalNsBindings, AddNamespaceBinding, Delete/Insert/ReplaceChild
  README.md            — this file
```

---

## How to verify

Install Dafny 4.x (https://github.com/dafny-lang/dafny/releases):

```sh
# Verify all files
dafny verify dafny/Types.dfy dafny/Core.dfy dafny/Prototype.dfy dafny/Lemmas.dfy

# Or verify one file at a time (dependencies resolved via module imports)
dafny verify dafny/Lemmas.dfy
```

---

## How to compile to JavaScript

```sh
# Compile all modules to a single JavaScript file
dafny build --target js \
  dafny/Types.dfy dafny/Core.dfy dafny/Prototype.dfy \
  --output dist/e4x-core.js

# Alternatively, target Node.js
dafny build --target js --compile-suffix:mjs \
  dafny/Types.dfy dafny/Core.dfy dafny/Prototype.dfy \
  --output dist/e4x-core.mjs
```

The generated JavaScript is self-contained.  Dafny lemmas are erased from
the compiled output — they exist only for verification.

---

## Design decisions

### Immutable value-type tree
`XMLNode` is a Dafny `datatype` (algebraic, immutable).  This eliminates a
large class of aliasing bugs and makes the proofs straightforward.  The
compiled JS output uses plain JavaScript objects.

### `[[Parent]]` omitted
The spec's `[[Parent]]` pointer creates a circularity that cannot be
represented in a value-type datatype.  Since the entire read-only subset
(`[[Get]]`, `[[HasProperty]]`, all `XML.prototype` read methods) does not
require `[[Parent]]`, it is omitted.  Phase 2 (`[[Put]]`, serialisation)
will need to introduce a separate mutable layer.

### `WellFormed` as a `requires` precondition
Rather than encoding well-formedness in the type system (which would require
dependent types or refinement types), we express it as a `requires WellFormed(x)`
precondition on every operation.  Constructor helpers (`MakeElement`,
`MakeText`, etc.) have `ensures WellFormed(...)` postconditions so that
only well-formed trees can be built.

### Property key pre-parsing
`[[Get]]` and `[[HasProperty]]` accept a `XMLPropertyKey` (a discriminated
union) rather than a raw string.  This separates the parsing step
(`ParsePropertyKey`, which covers §10.6 ToXMLName) from the core logic,
making the Dafny proofs simpler and the generated JS more efficient.

---

## Still out of scope

These have no verifying Dafny method. The runtime must not grow them until a proof exists.

1. **`[[Put]]` / `[[Delete]]`** — property assignment and `delete` (§9.1.1.2–5). The property trap throws.
2. **`[[DeepCopy]]`, `[[Resolve]]`, `[[Append]]`** (§9.1.1.7–8)
3. **`descendants()`** (§13.4.4.12)
4. **XML parser** (§13.4.1–2). `createElement` only builds the shapes `Construct.dfy` proves.
5. **`for-each-in`** (§12.3) — removed from E5X
6. **E5X query expressions** and **FontoXPath**

`InsertChild` / `ReplaceChild` still `assume {:axiom} Acyclic(store')`. The requires do not forbid grafting a root under its own descendant, so the assume is not just a missing calculation. See `IMPLEMENTATION.md`.
