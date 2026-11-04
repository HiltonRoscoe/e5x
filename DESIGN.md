# E4X Implementation — Normative Reference Policy

Analysis of ECMA-357's normative references: how each is used, whether it is mandatory or optional, and which version this implementation targets.

---

## References

### ECMA-262 — ECMAScript Language Specification
- **Cited:** 3rd Edition (1999)
- **Target:** ES2025
- **Usage:** Mandatory. Foundational throughout — internal property notation (`[[Get]]`, `[[Put]]`, `[[Class]]`), type coercion operators (`ToString`, `ToUint32`), exception types, variable object model (for `default xml namespace` scoping), and the base Object type.
- **Notes:** Section cross-references to ES3 (e.g. "section 9 of ECMAScript Edition 3") must be remapped to their ES2025 equivalents. The double-bracket internal property notation is unchanged across all editions. UCS-2 (mentioned in §3 conformance) is dropped in favour of UTF-16 exclusively.

---

### Extensible Markup Language (XML)
- **Cited:** 1.0 Second Edition (2000)
- **Target:** XML 1.0 Fifth Edition (2008)
- **Usage:** Mandatory. Underlies the E4X lexical grammar (§8.3): XML entity references (`&apos;`, `&quot;`, `&lt;`, `&#x7B;`), XMLComment, XMLCDATA, XMLPI productions, and the well-formedness requirement for XML initialisers.
- **Not using XML 1.1:** Near-zero adoption in parsers (including browser `DOMParser`). Requires an explicit `<?xml version="1.1"?>` declaration. A JavaScript runtime targeting standard tooling cannot rely on it.

---

### Namespaces in XML
- **Cited:** 1.0 (1999)
- **Target:** Namespaces in XML 1.0 Third Edition (2009) — see `references/xml-names-10-3e.xml`
- **Usage:** Mandatory. Central to the core data model: the `Namespace` and `QName` built-in objects, `localName`/`uri` properties, the `::` name qualifier, `default xml namespace`, and `[[InScopeNamespaces]]`.

---

### XML Information Set
- **Cited:** First Edition (2001)
- **Target:** Second Edition (2004) — see `references/XML Information Set (Second Edition).htm`
- **Usage:** Mandatory. Defines the E4X data model. The `MapInfoItemToXML` algorithm maps element, attribute, text, comment, processing-instruction, and document information items using Infoset property names (`[local name]`, `[namespace name]`, `[attributes]`, `[children]`, `[content]`, `[character code]`, `[normalized value]`, etc.). Note: §10.3.1 states implementations may use any mechanism that provides equivalent semantics — the Infoset is the normative *definition*, not a required runtime object.

---

### XML Path Language (XPath)
- **Cited:** 1.0 (1999)
- **Target:** XPath 3.1 (2017) — see `references/xpath-31.xml`
- **Usage:** **Optional (Annex A, non-normative).** Used only by the optional `xpath(XPathExpression)` methods on `XML` and `XMLList`. The node-set-to-XMLList conversion is explicitly implementation-defined. XPath 3.1 sequences of nodes satisfy the same semantic intent.

---

### XML Schema Part 1: Structures & Part 2: Datatypes
- **Cited:** 1.0 (2001)
- **Target:** XML Schema 1.1 (2012) — see `references/structures.xml`, `references/datatypes.xml`
- **Usage:** **Optional / dormant.** The only normative mention is a forward-looking note in §9: *"Future versions will also provide the capability to derive user-defined types for specific XML vocabularies using XML Schemas."* No schema validation or type derivation is defined in ECMA-357 itself.

---

### Document Object Model (DOM)
- **Cited:** Level 2 (2000)
- **Target:** DOM Living Standard (WHATWG)
- **Usage:** **Optional (Annex A, non-normative).** The `domNode()` and `domNodeList()` methods return `Node` and `NodeList` objects; semantics are implementation-defined. §10.3.2 explicitly states: *"E4X implementations are not required to support the W3C DOM."*

---

### ISO/IEC 10646 — Universal Coded Character Set
- **Cited:** 2003
- **Target:** ISO/IEC 10646:2020
- **Usage:** Mandatory (conformance clause, §3). The §3 text reads "Version 2.1 or later" for Unicode and an equivalent latitude applies here.

---

### Unicode Standard
- **Cited:** Version 2.0 (1996) + UTR #8 Version 2.1 (1998)
- **Target:** Unicode 16.0
- **Usage:** Mandatory (conformance clause, §3). The clause explicitly reads *"Version 2.1 or later"* — newer versions are already authorised by the spec.

---

### Unicode Normalization Forms (UTR #15)
- **Cited:** 1998
- **Target:** Unicode Standard Annex #15 (current, per Unicode 16.0)
- **Usage:** Mandatory (conformance clause). Normalization algorithm is unchanged; only character data tables expand with new Unicode versions.

---

## Data Model

### What E4X defined and anticipated

ECMA-357 defines its own internal data model — not the XML Infoset itself, but a custom model using the Infoset as a normative reference point. The E4X model has:

- **Five node kinds** (stored in `[[Class]]`): `"element"`, `"attribute"`, `"text"`, `"comment"`, `"processing-instruction"`. No document node. No namespace node.
- **`XML` type** — a single node: ordered indexed children, a set of attributes, a set of in-scope namespaces, a QName or null name, and a parent pointer.
- **`XMLList` type** — an ordered indexed collection of `XML` objects, plus `[[TargetObject]]` and `[[TargetProperty]]` back-pointers supporting mutating write-through assignment.
- **`QName`** — uri + localName + optional prefix.
- **`Namespace`** — prefix + uri.

The Infoset appears in the spec as the vocabulary for `MapInfoItemToXML` (§10.3.2), which defines how external data maps into the E4X model. §10.3.1 immediately adds:

> *"The use of a W3C XML Information Item is purely illustrative. A W3C XML Information Item is not required to perform this type conversion and implementations may use any mechanism that provides the same semantics."*

The Infoset was the normative definition; it was never a required runtime object.

The spec also explicitly anticipated the XQuery Data Model in §10.3.2:

> *"It permits implementations to create an XML object from a W3C DOM object, **XPath node, XQuery item** or an instance of any other data model that can be mapped to a W3C XML Information Item."*

This was written in 2004 while XQuery 1.0 was still in draft. The forward-looking note in §9 — *"Future versions will also provide the capability to derive user-defined types for specific XML vocabularies using XML Schemas"* — reserved space for typed values from schema validation. Both signals point toward the XQuery Data Model as the intended trajectory.

---

### Why XDM, not the XML Infoset, as normative reference

This implementation uses the **XQuery/XPath Data Model 3.1 (XDM)** as its primary normative data model reference in place of the XML Information Set.

**Structural alignment.** The Infoset models text content as individual *character information items*, one per character. `MapInfoItemToXML` has to stitch these back into a single text node by grouping contiguous character items with the same parent — a non-trivial bridging algorithm invented solely to cross this conceptual gap. XDM has proper string-valued text nodes, exactly matching E4X's `"text"` class.

**XMLList is a node sequence.** XDM's fundamental result type is a *sequence* of items. E4X's `XMLList` is a sequence of XML nodes. Every XPath 3.1 path expression returns an XDM sequence; every E4X property accessor returns an `XMLList`. If `XMLList` is defined as wrapping an XDM node sequence, the conceptual mapping is direct. The Infoset has no sequence concept.

**Typed values.** XDM incorporates typed values natively via `dm:typed-value()` and `dm:type-name()`. An unvalidated node carries `xs:untyped` / `xs:untypedAtomic`; a schema-validated node carries the derived type (`xs:date`, `xs:integer`, etc.). This is exactly the mechanism §9 anticipated for future schema-driven type derivation. The Infoset alternative — PSVI (Post-Schema-Validation Infoset) — provides `[type definition]`, `[schema normalized value]`, and `[validity]` as augmented information item properties, but PSVI was designed as the Infoset's answer to the same problem XDM solves. XDM was built as a cleaner replacement for PSVI in the query context: it carries type annotations without PSVI's validation-status properties (`[validity]`, `[schema error code]`), which are outside E4X's scope. No Infoset or PSVI path is needed to reach typed values.

**Query backend alignment.** The chosen query backend is FontoXPath, which operates natively on XDM semantics. If the E4X data model were specified in Infoset terms, every FontoXPath result would require a translation pass back through the Infoset vocabulary. Specifying in XDM terms means the query engine and the E4X runtime share the same conceptual node representation directly.

**Node identity.** XDM has a well-specified notion of node identity — two nodes are the same iff they share identity, independent of value equality. The Infoset has no formal identity model. This matters for E4X's `[[Equals]]` semantics and for the `[[TargetObject]]` write-through assignment, both of which require stable node identity.

**What the Infoset reference is retained for.** The XML Information Set (Second Edition) remains a reference for property terminology used in `MapInfoItemToXML` — this section is the bridge for callers who pass in Infoset-conforming objects. It is not the primary definition of the runtime data model.

---

### Concrete representation — DOM nodes

XDM is a **logical specification**, not a concrete API or wire format. Every XDM implementation (Saxon, FontoXPath, BaseX) has its own private in-memory node representation; there is no portable "XDM object" to pass between libraries. Using XDM as the normative reference eases the conceptual mapping — the abstractions align — but does not eliminate the need to choose a concrete node representation.

This implementation uses **DOM Living Standard nodes** as the concrete backing store:

- DOM nodes are available natively in every browser and Node.js environment.
- FontoXPath accepts DOM nodes directly as its context node input and returns DOM nodes in result sequences.
- The mapping from DOM node properties to XDM accessors is well-defined and direct: `node.localName` = `dm:local-name()`, `node.namespaceURI` = `dm:namespace-uri()`, `node.nodeValue` = `dm:string-value()` for leaf nodes, and so on.
- Mutations are applied through standard DOM mutation APIs.

The E4X XML type is a **thin mutable wrapper** over a DOM node. The E4X XMLList type is a **mutable sequence facade** over an array of DOM node references, augmented with the `[[TargetObject]]` and `[[TargetProperty]]` back-pointers that E4X requires for write-through assignment semantics (e.g. `employees[0].name = "John"` propagating back to the tree). XDM sequences are immutable; E4X's mutation model lives entirely in this facade layer.

---

### Mapping summary

| E4X concept | XDM reference | Concrete (DOM) |
|---|---|---|
| `XML` `[[Class]] = "element"` | element node | `Element` |
| `XML` `[[Class]] = "attribute"` | attribute node | `Attr` |
| `XML` `[[Class]] = "text"` | text node | `Text` |
| `XML` `[[Class]] = "comment"` | comment node | `Comment` |
| `XML` `[[Class]] = "processing-instruction"` | processing-instruction node | `ProcessingInstruction` |
| `XMLList` | sequence of nodes (mutable wrapper) | `Array<Node>` + TargetObject/TargetProperty |
| `QName` | `xs:QName` | `{namespaceURI, localName, prefix}` |
| `Namespace` | namespace binding | `{prefix, namespaceURI}` |
| `[[InScopeNamespaces]]` | `dm:namespace-bindings()` | Computed from DOM ancestor chain |
| `ToXML(XQuery item)` | XDM node → E4X wrapper | DOM Node → XML wrapper |
| Schema typed value (future) | `dm:typed-value()` / `dm:type-name()` | Side table: DOM node identity → `xs:type` |

DOM nodes do not carry typed values natively. Schema type information, when needed, will be maintained in a side table keyed on DOM node identity, populated after XSD validation and consulted by the E4X layer when exposing typed values. This is deferred to the schema integration phase.

---

## Dafny Reference Specification

### Files
- `dafny/Xdm.dfy` — XDM reference model: types, `WellFormed`, `AncestorCount`/`Acyclic`, and the four XDM read accessor ghost functions (`StringValue`, `NodeName`, `ComputedNsBindings`, `TypedValue`). 21 checks, 0 errors.
- `dafny/E4xMutations.dfy` — E4X-specific layer: `LocalNsBindings`, `SetParent`, and the four mutation methods. 15 checks, 0 errors.
- `lib/node-model.js` — compiled JS output (52 KB). **Sidecar test oracle only — not the production runtime.** The production runtime uses DOM nodes. Conformance tests for the DOM adapter are run against this file.

### Proof status
| Element | Status |
|---|---|
| Types, `WellFormed`, accessor ghost functions | Fully proved (`Xdm.dfy`) |
| `AddNamespaceBinding` | Fully proved (`E4xMutations.dfy`) |
| `DeleteChild`, `InsertChild`, `ReplaceChild` | Specs verified; WellFormed preservation uses `assume {:axiom}` |

### Known TODOs
- **`ChildrenHaveCorrectParent`**: `WellFormed` in `Xdm.dfy` needs a bidirectional `ParentConsistency` sub-predicate asserting that if `id ∈ p.childIds` then `NodeParent(store[id]) == Some(p)`. Without it, three acyclicity assertions in the mutation methods must be axiomatised.
- **`DeleteChildWellFormed` lemma**: full structural preservation proof for `DeleteChild`.
- **`InsertChildWellFormed` lemma**: full structural preservation proof for `InsertChild`.
- **`ReplaceChildWellFormed` lemma**: full structural preservation proof for `ReplaceChild`.

---
## Summary

| Reference | Cited | Target |
|---|---|---|
| ECMAScript | 3rd Ed. (1999) | ES2025 |
| XML | 1.0 2nd Ed. (2000) | 1.0 5th Ed. (2008) |
| Namespaces in XML | 1.0 (1999) | 1.0 3rd Ed. (2009) |
| XML Information Set | 1st Ed. (2001) | 2nd Ed. (2004) |
| XPath | 1.0 (1999) | 3.1 (2017) |
| XML Schema (Parts 1 & 2) | 1.0 (2001) | 1.1 (2012) |
| DOM | Level 2 (2000) | Living Standard |
| ISO/IEC 10646 | 2003 | 2020 |
| Unicode | 2.0 / 2.1 | 16.0 |
| Unicode Normalization | UTR #15 (1998) | UAX #15 (current) |

---

## Data Model

### What E4X defined and anticipated

ECMA-357 defines its own internal data model — not the XML Infoset itself, but a custom model that uses the Infoset as a normative reference point. The E4X model has:

- **Five node kinds** (stored in `[[Class]]`): `"element"`, `"attribute"`, `"text"`, `"comment"`, `"processing-instruction"`. No document node. No namespace node.
- **`XML` type** — a single node: ordered indexed children, a set of attributes, a set of in-scope namespaces, a QName or null name, and a parent pointer.
- **`XMLList` type** — an ordered indexed collection of `XML` objects, plus `[[TargetObject]]` and `[[TargetProperty]]` back-pointers supporting mutating write-through assignment.
- **`QName`** — uri + localName + optional prefix.
- **`Namespace`** — prefix + uri.

The Infoset appears in the spec as the vocabulary for `MapInfoItemToXML` (§10.3.2), which defines how external data maps into the E4X model. §10.3.1 immediately qualifies this:

> *"The use of a W3C XML Information Item is purely illustrative. A W3C XML Information Item is not required to perform this type conversion and implementations may use any mechanism that provides the same semantics."*

The spec also explicitly named XQuery items as anticipated input in §10.3.2:

> *"It permits implementations to create an XML object from a W3C DOM object, XPath node, XQuery item or an instance of any other data model that can be mapped to a W3C XML Information Item."*

This was written in 2004, while XQuery 1.0 was still in draft. Combined with §9's forward-looking note — *"Future versions will also provide the capability to derive user-defined types for specific XML vocabularies using XML Schemas"* — the spec was clearly anticipating the XQuery Data Model as its eventual trajectory.

---

### Why XDM, not the XML Infoset, as normative reference

This implementation uses the **XQuery/XPath Data Model 3.1 (XDM)** as its primary normative data model reference in place of the XML Information Set. The Infoset reference is retained only for the `MapInfoItemToXML` bridge definition.

**Structural alignment.** The Infoset models text content as individual *character information items*, one per character. `MapInfoItemToXML` has to stitch these into a single text node by grouping contiguous character items with the same parent — a non-trivial bridging algorithm invented solely to cross this conceptual gap. XDM has proper string-valued text nodes, exactly matching E4X's `"text"` class. No bridging algorithm needed.

**XMLList is a node sequence.** XDM's fundamental result type is a *sequence* of items. E4X's `XMLList` is a sequence of XML nodes. Every XPath 3.1 path expression returns an XDM sequence; every E4X property accessor returns an `XMLList`. Specifying `XMLList` in XDM terms makes the mapping direct. The Infoset has no sequence concept at all.

**Query backend alignment.** FontoXPath operates natively on XDM semantics. If the E4X data model were specified in Infoset terms, every FontoXPath result would require a translation pass back through Infoset vocabulary before it could be expressed as an `XMLList`. Specifying in XDM terms means the query engine and the E4X runtime share the same conceptual node representation with no intermediate conversion.

**Node identity.** XDM has a well-specified notion of node identity — two nodes are the same iff they share identity, independent of value equality. The Infoset has no formal identity model. This matters for E4X's `[[Equals]]` semantics and for the `[[TargetObject]]` write-through assignment, both of which require stable node identity.

**Typed values — XDM supersedes PSVI.** The Infoset's answer to schema-derived typing is PSVI (Post-Schema-Validation Infoset), which augments information items with `[type definition]`, `[schema normalized value]`, `[validity]`, and `[schema error code]` properties. XDM was designed as a cleaner replacement for PSVI in the query context: it carries the same type annotation (`dm:type-name()`) and typed value (`dm:typed-value()`) without PSVI's validation-status properties (`[validity]`, `[schema error code]`), which are outside E4X's scope. An unvalidated node carries `xs:untyped` / `xs:untypedAtomic`; a schema-validated node carries the derived type (`xs:date`, `xs:integer`, etc.). The §9 forward-looking note about XML Schema integration is fully satisfied by XDM typed values. No Infoset or PSVI path is needed to reach typed values.

---

### Concrete representation — DOM nodes

XDM is a **logical specification**, not a concrete API or wire format. Every XDM implementation (Saxon, FontoXPath, BaseX) has its own private in-memory node representation; there is no portable "XDM object" to pass between libraries. Using XDM as the normative reference eases the conceptual mapping — the abstractions align — but does not eliminate the need to choose a concrete node representation. A mapping layer is always required; XDM makes it smaller and better-defined.

This implementation uses **DOM Living Standard nodes** as the concrete backing store:

- DOM nodes are available natively in every browser and Node.js environment with no dependencies.
- FontoXPath accepts DOM nodes directly as its context node input and returns DOM nodes in result sequences — no adapter needed at the query boundary.
- The correspondence between DOM node properties and XDM accessors is well-defined: `node.localName` = `dm:local-name()`, `node.namespaceURI` = `dm:namespace-uri()`, `node.nodeValue` = `dm:string-value()` for leaf nodes, and so on.
- Mutations are applied through standard DOM mutation APIs, and are reflected immediately in any E4X wrapper holding the same node reference.

The E4X `XML` type is a **thin mutable wrapper** over a single DOM node. The E4X `XMLList` type is a **mutable sequence facade** over an array of DOM node references, augmented with the `[[TargetObject]]` and `[[TargetProperty]]` back-pointers that E4X requires for write-through assignment (e.g. `employees[0].name = "John"` propagating back into the DOM tree). XDM sequences are immutable values; E4X's mutation model lives entirely in this facade layer above DOM.

DOM nodes do not carry typed values natively. When schema type information is needed (future work), it will be maintained in a **side table keyed on DOM node identity**, populated after XSD validation and consulted by the E4X layer when exposing typed values via `dm:typed-value()` semantics.

---

### Node-kind mapping

| E4X concept | XDM reference | Concrete (DOM) |
|---|---|---|
| `XML [[Class]] = "element"` | element node | `Element` |
| `XML [[Class]] = "attribute"` | attribute node | `Attr` |
| `XML [[Class]] = "text"` | text node | `Text` |
| `XML [[Class]] = "comment"` | comment node | `Comment` |
| `XML [[Class]] = "processing-instruction"` | PI node | `ProcessingInstruction` |
| `XMLList` | sequence of nodes (mutable wrapper) | `Node[]` + TargetObject/TargetProperty |
| `QName` | `xs:QName` | `{ namespaceURI, localName, prefix }` |
| `Namespace` | namespace binding | `{ prefix, namespaceURI }` |
| `[[InScopeNamespaces]]` | `dm:namespace-bindings()` | Computed from DOM ancestor chain |
| `ToXML(XQuery item)` | XDM node → E4X wrapper | DOM `Node` → `XML` wrapper |
| Schema typed value (future) | `dm:typed-value()` / `dm:type-name()` | Side table: DOM node identity → `xs:type` |
