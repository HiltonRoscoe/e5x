# E5X Formal Traceability Policy

**Status:** Normative · **Version:** 1.0 · **Applies to:** `packages/runtime`

---

## 1. Purpose and Scope

This document defines the traceability obligations between the **formal Dafny specification**
in `dafny/` and the **JavaScript runtime implementation** in `packages/runtime/`.

The central constraint is a **proof-first gate**:

> **No runtime function implementing an ECMA-357 operation may be merged to `main`
> unless a machine-verified Dafny proof of that operation already exists in the repository.**

This constraint prevents the implementation from outpacing the formal basis.
Traceability is enforced at three levels — syntactic, behavioural, and semantic —
with the first two being fully machine-checkable in CI.

Scope: `packages/runtime/src/**/*.js` only. The Babel plugin (`packages/babel-plugin`)
and `@e5x/syntax` are syntactic transforms with no semantic obligations under this
policy. `@e5x/syntax` runs on `*.e5x.js` only. The query annex is deferred and is
not a runtime surface.

---

## 2. Foundational Principles

### 2.1 Proof-First Development

Proof-first development is the discipline of proving properties of a specification
before implementing them. It is required by FAA DO-333 §6.3 (Formal Methods
Supplement to DO-178C, 2011) and is the defining characteristic of high-assurance
verified software projects:

- **seL4** (Klein et al., SOSP 2009) proved an Isabelle/HOL specification of an
  OS kernel before certifying the C implementation correct by refinement. The
  verified Haskell prototype served as the executable oracle.
- **CompCert** (Leroy, JAR 2009) proved each compiler pass in Coq before
  generating machine code, achieving the first formally verified C compiler.
- **Project Everest / HACL\*** (Bhargavan et al., SNAPL 2017) proved cryptographic
  protocol specifications in F\* and extracted verified C implementations, deployed
  in production HTTPS stacks (Firefox, WireGuard).

The E5X project adopts the same discipline: Dafny is the proof language; the
JavaScript runtime is the extracted/refined implementation.

### 2.2 Refinement and Abstraction

The Dafny model is an **abstract specification** using immutable algebraic datatypes
(`seq<XMLNode>`, `XMLNode`). The JavaScript runtime is a **concrete refinement**
using DOM nodes. This mirrors the refinement methodology of the B-Method and
Event-B (Abrial, *Modeling in Event-B*, 2010): every abstract operation is
refined by a concrete operation that preserves its postconditions.

A refinement is correct if:
1. The concrete implementation satisfies the abstract postcondition (`ensures` clause).
2. The concrete implementation preserves every invariant (`WellFormed` / structural correctness).

The oracle conformance tests (§6) are the machine-checkable proxy for refinement
correctness, following the **verified oracle pattern** used by seL4's Haskell
prototype and by model-based testing tools (Utting & Legeard, *Practical MBT*, 2007).

### 2.3 Annotation-Based Traceability

Lightweight annotation-based traceability — embedding specification references
in code — is the standard practice in high-integrity software:

- **SPARK Ada** (Barnes, *High Integrity Software*, 2003): `--#` pragmas link Ada
  subprograms to formal contracts checkable by GNAT Prove.
- **ACSL / Frama-C** (Baudin et al., 2008): C source annotated with ANSI/ISO C
  Specification Language, verified by Frama-C's WP plugin.
- **Proof-Carrying Code** (Necula, POPL 1997): Each function carries a pointer to
  a machine-checkable proof of its own correctness.

This policy adopts JSDoc annotations as the traceability carrier. The annotations
are machine-readable and checked in CI.

---

## 3. The Traceability Chain

Every ECMA-357 operation must traverse all four links before it may appear in
`packages/runtime` on the `main` branch:

```
ECMA-357 §N.N — normative requirement
       ↓  [formalised in]
Dafny function/method  (dafny/*.dfy)
       ↓  [proved correct by]
Dafny verifier — 0 errors, 0 warnings
       ↓  [compiled to]
oracle/node-model.js — reference executable
       ↓  [conforms to, via]
Oracle conformance tests  (oracle/test/)
       ↓  [implemented by]
packages/runtime/src/**/*.js  — production code
```

A link is **broken** if:
- The Dafny function does not exist or does not verify.
- The JS function lacks a `@proof` annotation pointing to an existing Dafny function.
- The oracle conformance test for the operation fails.

A broken link at any level **blocks merge to main**.

---

## 4. Proof Status Classification

Each ECMA-357 operation is classified into one of four statuses.
The status must be declared in the JSDoc annotation of every implementing function.

| Status | Meaning | Merge to `main` allowed? |
|---|---|---|
| `proven` | Dafny verifies with 0 errors, no `assume` | Yes |
| `axiomatized` | Dafny proof present but includes `assume {:axiom}` | Yes, with documented gap in `IMPLEMENTATION.md` |
| `unproven` | No Dafny proof exists for this operation | **No** |
| `out-of-scope` | Operation explicitly excluded from E5X (e.g. `for-each-in`) | Yes, with justification |

The current status of all operations is tracked in `IMPLEMENTATION.md`.

**The gate rule:** Any function in `packages/runtime/src/` with status `unproven`
causes the CI `traceability:check` job to fail. No exceptions except through the
exception process in §8.

---

## 5. Annotation Schema

Every public function in `packages/runtime/src/` that implements an ECMA-357
operation **must** carry the following JSDoc tags.

### 5.1 Required tags

```js
/**
 * @ecma357 §13.4.4.8 XML.prototype.children()
 *   Returns all children of this XML object in order.
 *
 * @proof dafny/Prototype.dfy#children
 *   The Dafny function `children(x: XMLNode)` returns x.children directly;
 *   the DOM equivalent is Array.from(node.childNodes).
 *
 * @proof-status proven
 *   71 checks pass with 0 errors (Types+Core+Prototype+Lemmas).
 *
 * @lemmas L11 (no child is Attribute), L14 (partition), L15 (Get(*,None)==children)
 *   These are machine-checked. Each generates a mandatory oracle conformance test.
 *
 * @oracle-test oracle/test/children.test.js
 */
function children(domNode) { ... }
```

### 5.2 Tag semantics

| Tag | Required | Value format | Machine-checked |
|---|---|---|---|
| `@ecma357` | Yes | `§N.N.N <title>` | Reference lookup (future) |
| `@proof` | Yes | `<file>#<function>` | ✓ CI checks function exists |
| `@proof-status` | Yes | `proven` \| `axiomatized` \| `unproven` \| `out-of-scope` | ✓ CI blocks `unproven` |
| `@lemmas` | If applicable | `L1,L5,L14` or prose | Checked against lemma inventory |
| `@oracle-test` | Yes if status ≠ `out-of-scope` | relative path to test file | ✓ CI runs the file |
| `@proof-gap` | If `axiomatized` | Description of open assumption | Logged to gap registry |

### 5.3 Axiomatized operations

When a Dafny proof contains `assume {:axiom}`, the annotation must name
the specific assumption and the blocking dependency:

```js
/**
 * @proof dafny/E4xMutations.dfy#InsertChild
 * @proof-status axiomatized
 * @proof-gap Acyclic(store') assumed; blocked on DepthBound lemma in Xdm.dfy.
 *   Proof strategy: define AncestorSeq, show ancestors are distinct + pigeonhole.
 *   See IMPLEMENTATION.md §Phase2.
 */
function insertChild(store, parentId, childNode, index) { ... }
```

### 5.4 Out-of-scope operations

```js
/**
 * @ecma357 §12.3 for-each-in statement
 * @proof-status out-of-scope
 * @rationale Intentionally removed from E5X per design decision in DESIGN.md §3.
 */
// Not implemented.
```

---

## 6. CI Enforcement

`.github/workflows/ci.yml` runs the Dafny gate, then lint and `npm test`.
`oracle:conformance` and `traceability:check` are local commands in
`package.json`. They are not separate jobs in that workflow.

### 6.1 `dafny:verify` — Proof gate

The `dafny` job runs `npm run dafny:verify` with `DAFNY_SOLVER_PATH` set to
the system `z3`. The file list is `dafnyFilesForVerify` in
`scripts/dafny-utils.mjs`. Any error or warning blocks the build. The
recorded result is the Dafny checkpoint in `IMPLEMENTATION.md`. The same job
then runs `dafny:build:js` and `dafny:smoke` and uploads `oracle/`.

### 6.2 `traceability:check` — Annotation gate

A CI script (`scripts/traceability-check.mjs`) performs the following:

1. **Annotation presence**: Every class method on `XML`, `XMLList`, `QName`,
   and `Namespace`, and every top-level function whose name appears in any
   runtime `module.exports`, must have `@proof` and `@proof-status`.
   Missing annotations fail the build. `@e5x/syntax` is outside this check.

2. **Dafny reference resolution**: For every `@proof <file>#<function>` tag,
   verify that:
   - The file `<file>` exists in the repository.
   - The file contains a `function`, `method`, `lemma`, or `predicate` named `<function>`.
   This is a grep-based check: machine-checkable without running Dafny.

3. **Status gate**: If any exported function has `@proof-status unproven`,
   exit with code 1. No implementation without proof.

4. **Coverage matrix output**: Emit `traceability-matrix.json` listing every
   annotated function with its `@ecma357`, `@proof`, and `@proof-status` values.
   This is uploaded as a CI artifact for audit.

### 6.3 `oracle:conformance` — Behavioral gate

For every operation with `@oracle-test`, the referenced test file runs both:
- **Oracle**: the compiled `oracle/node-model.js` (Dafny-compiled reference)
- **Implementation**: the DOM-backed function in `packages/runtime`

The test asserts identical output for every input. Any divergence is a
correctness bug in the implementation, not in the proof.

This implements the **verified oracle pattern** (seL4's approach): the oracle
is known correct by proof; the implementation is correct iff it agrees.

---

## 7. The Oracle Conformance Suite

### 7.1 Structure

```
oracle/
  e4x-core.js            — immutable model (Types, Core, Prototype, XMLList, Serialise, Construct, Infoset, XmlNames, XmlParse, ToXml)
  node-model.js          — Xdm + E4xMutations
  test/
    core.test.js
    prototype.test.js
    nodeKind.test.js
    list-prototype.test.js
    serialise.test.js
    toxmlstring-spec.test.js
    toxml-spec.test.js
    mutations.test.js
    construct.test.js
    get-trap.test.js
```

### 7.2 Test contract

Each conformance test must:
1. Call the oracle function with a given input.
2. Call the implementation function with the DOM-equivalent input.
3. Assert output equivalence.

Where the oracle returns a Dafny `seq<XMLNode>`, the test adapts the types;
the semantic content (node kinds, names, values, counts) must agree.

### 7.3 Lemma-to-test mapping

Each proved Dafny lemma in `Lemmas.dfy` generates at least one mandatory
oracle conformance test. The current mapping:

| Lemma | Property tested | File |
|---|---|---|
| L1 `LengthAlwaysOne` | `length()` returns 1 for every node kind | `length.test.js` |
| L2 `NodeKindStringInRange` | `nodeKind()` ∈ valid set | `nodeKind.test.js` |
| L3 `NumericZeroReturnsSelf` | `get("0")` returns `[x]` | `get.test.js` |
| L4 `NumericNonZeroReturnsEmpty` | `get("1")` returns `[]` | `get.test.js` |
| L5 `HasPropertyIffGetNonEmpty` | `hasProperty ⟺ |get| > 0` | `hasProperty.test.js` |
| L6 `GetAttrQueryReturnsAttrs` | `get("@*")` ⊆ Attribute nodes | `get.test.js` |
| L7 `GetNamedQueryReturnsElements` | `get("foo")` ⊆ Element nodes | `get.test.js` |
| L8–L10 | `|text|,|comments|,|elements|` ≤ `|children|` | `children.test.js` |
| L11 `ChildrenAreNotAttributes` | No child is Attribute | `children.test.js` |
| L12 `AttributesAreAllAttributes` | Every attribute() result is Attribute | `attributes.test.js` |
| L13 `SimpleComplexComplement` | `hasSimpleContent ⟺ ¬hasComplexContent` | `content.test.js` |
| L14 `ChildrenPartition` | `|elem|+|text|+|comments|+|PIs|` = `|children|` | `children.test.js` |
| L15 `GetWildcardNoneIsChildren` | `get("*")` = `children()` | `get.test.js` |

Property-based testing (fast-check or similar) is recommended for L3–L15 to
cover randomly generated inputs beyond hand-crafted examples.

---

## 8. Proof Gap Policy

An open proof gap is a Dafny `assume {:axiom}` or `assume {:axiom} false`.
Proof gaps are tolerated only under the following conditions:

1. **Documented**: The gap is recorded in `IMPLEMENTATION.md` with a description
   and a proof strategy.
2. **Tracked**: A corresponding issue exists in the project tracker.
3. **Annotated**: Every JS function that depends on the axiomatized operation
   carries `@proof-status axiomatized` and `@proof-gap <description>`.
4. **Bounded**: The gap does not affect safety-critical properties. A gap in
   termination (`DepthBound`) is lower severity than a gap in a postcondition.

**Current gaps** (as of initial commit):
- `DepthBound` lemma (`Xdm.dfy`): assumed in `InsertChild` and `ReplaceChild`
  acyclicity proofs. Proof strategy documented in `IMPLEMENTATION.md §Phase2`.

Operations whose proofs contain only the `DepthBound` axiom may be implemented
with status `axiomatized`, not `unproven`.

---

## 9. Proof Inventory

The following Dafny proof artifacts are available as of the initial commit.
Each is a valid target for a `@proof` tag. This table is regenerated by
`scripts/traceability-check.mjs` on every CI run.

### Types.dfy
`WellFormed`, `WellFormedList`, `NodeKindString`, `QNameToString`, `QNamePrototypeToString`, `ParsePropertyKey`, `ParseNat`,
`IsNonNegativeIntString`, `MakeElement`, `MakeText`, `MakeAttribute`, `MakeComment`, `MakePI`

### Core.dfy
`Get`, `HasProperty`, `ElemNameMatches`, `AttrNameMatches`,
`FilterAttrs`, `FilterChildrenWildcard`, `FilterChildrenNamed`, `FilterChildrenByUri`,
`AttrExists`, `ChildExistsWildcard`, `ChildExistsNamed`, `FilterByKind`

### Prototype.dfy
`length`, `nodeKind`, `localName`, `name`, `children`, `attributes`, `elements`,
`text`, `comments`, `processingInstructions`, `hasComplexContent`, `hasSimpleContent`

### Lemmas.dfy (L1–L15 + auxiliaries)
`LengthAlwaysOne`, `NodeKindStringInRange`, `NumericZeroReturnsSelf`,
`NumericNonZeroReturnsEmpty`, `HasPropertyIffGetNonEmpty`, `GetAttrQueryReturnsAttrs`,
`GetNamedQueryReturnsElements`, `TextSubsetOfChildren`, `CommentsSubsetOfChildren`,
`ElementsSubsetOfChildren`, `ChildrenAreNotAttributes`, `AttributesAreAllAttributes`,
`SimpleComplexComplement`, `ChildrenPartition`, `GetWildcardNoneIsChildren`

### Xdm.dfy
`WellFormed` (NodeStore), `WellFormed_NoDepth`, `Acyclic`, `AncestorCount`,
`RefsExist`, `ParentConsistency`, `ChildrenHaveCorrectParent`, `AttrsHaveCorrectParent`,
`AttrsAreAttributes`, `ChildrenAreNonAttributes`, `UniqueAttrNames`, `UniqueChildIds`,
`StringValue`, `NodeName`, `ComputedNsBindings`, `TypedValue`,
lemmas: `DepthDecreases`, `AncestorCountStabilize`, `AncestorCountMonotone`,
`SelfParentCycles`, `NotOwnAncestor`, `NoMutualAncestry`, `EmptyStoreIsWellFormed`

### E4xMutations.dfy
`AddNamespaceBinding`, `DeleteChild`, `InsertChild`, `ReplaceChild`,
`LocalNsBindings`, `SetParent`, plus helper lemmas

### Serialise.dfy
`EscapeText`, `EscapeAttr`, `EscapeElementValue`, `EscapeAttributeValue`,
`QNameStr`, `ToXMLString`, `ToXMLStringSpec`, `ToXMLStringList`,
`Serializable`, `FreshPrefix`, `ToString`,
`SerialiseChildren`, `SerialiseAttr`, `SerialiseAttrs`, `SerialiseAttrsFromElement`

### Settings.dfy
`DefaultSettings`, `Settings`, `SetSettings`

### Infoset.dfy
`MapInfoItemToXML`, `MapChildList`, `MapAttrList`, `MapNamespaces`

### XmlNames.dfy
`Char`, `NameStartChar`, `NameChar`, `Name`, `NCName`, `NCNameStart`, `NCNameChar`

### XmlParse.dfy
`ParseElementString`, `ParseElement`, `ParseContent`

### ToXml.dfy
`ToXMLFromString`, `ToXMLListFromString`, `ParentString`

### Names.dfy
`NamespacePrototypeToString`, `QNamesEqual`, `NamespacesEqual`, `NamespaceZero`,
`NamespaceCopy`, `NamespaceFromUriString`, `NamespaceFromQName`, `NamespaceTwo`,
`IsXmlName`, `IsXmlNameQName`, `ToAttributeName`, `AddNamespace`,
`NamespacePrefixRejected`, `QNameCopy`, `QNameConstruct`, `GetNamespace`,
`AddInScopeNamespace`, `InScopeNamespacesMethod`, `NamespaceQueryOmitted`,
`NamespaceQueryPrefix`, `NamespaceDeclarations`, `RemoveNamespace`,
`SetLocalName`, `SetNamespace`

### E4XListPrototype.dfy
`length`, `children`, `attributes`, `elements`, `text`, `comments`,
`processingInstructions`, `hasComplexContent`, `hasSimpleContent`, `valueOf`, `Get`, `HasProperty`, `ListContainsElement`

### Construct.dfy
`CreateText`, `CreateComment`, `CreatePI`, `CreateAttribute`, `CreateElement`, `CreateList`

### Internal.dfy
`DeepCopy`, `Copy`, `DeleteByIndex`, `Descendants`, `DescendantsMethod`,
`ListDescendants`, `AppendXml`, `AppendList`, `ContentEquals`, `XmlEqual`,
`ListEquals`, `Contains`, `ListContains`, `DefaultValue`, `ResolveValue`, `PropertyIsEnumerable`,
`HasOwnPropertyInstance`, `Normalize`, `ToStringList`, `ToStringListSimple`, `ToStringListXml`,
`DefaultValueList`, `DeepCopyList`, `CopyList`, `XmlAddition`, `TypeofE4X`, `HasInstance`,
`ListAttribute`, `HasOwnPropertyList`, `PropertyIsEnumerableList`,
`ChildIndex`, `ChildIndexList`, `NormalizeList`, `WellFormedListSkipTwo`, `MergedTextWellFormed`

### Convert.dfy
`anyname`, `AttributeNameToString`, `ToXMLDispatch`, `ToXMLListDispatch`,
`ToAttributeNameDispatch`, `ToXMLNameString`, `ToXMLName`

### Lexical.dfy
`ContextKeywordSpelling`, `IsContextKeyword`, `ContextKeywordIsIdentifier`,
`MatchE4XPunctuator`, `XmlName`, `ReadTagElement`, `ReadContentElement`,
`BalancedHoleEnd`, `MarkupRaw`

### Initialiser.dfy
`AssembleXml`, `AssembleXmlList`, `XmlInitialiser`, `XmlListInitialiser`

### Identifiers.dfy
`AttributeFromSelector`, `AttributeFromQualified`, `AttributeFromExpression`,
`QualifiedIdentifier`, `WildcardIdentifier`

### Accessors.dfy
`DescendantsByIdent`, `DescendantsByProperty`, `FilterAccessor`

### Statements.dfy
`InitialXmlContext`, `DefaultXmlNamespace`, `ForIn`, `ForEach`

### Heap.dfy
`ChildIndex`, `ParentOf`, `ListParent`, `InScopeNamespacesOf`,
`NamespaceDeclarationsOf`, `NamespaceOfOmitted`, `NamespaceOfPrefix`,
`HeapGet`, `ListGet`

### HeapOps.dfy
`HeapDeepCopy`

### HeapMut.dfy
`XmlDeleteByIndex`, `XmlDelete`, `XmlInsert`, `XmlReplace`, `XmlPut`,
`AppendChild`, `PrependChild`, `InsertChildAfter`, `InsertChildBefore`,
`SetChildren`, `ReplaceCall`, `AssignXml`, `DeleteXmlRef`, `ListDelete`,
`DeleteListRef`, `XmlResolve`, `ListResolve`, `ListPut`, `AssignList`,
`ListAppend`, `HeapAddInScope`, `HeapDeepCopyList`

`scripts/traceability-check.mjs` rewrites `traceability-matrix.json` (gitignored) from the JSDoc tags on each run. That file is the machine-readable inventory. The names above are the Dafny declarations those tags may cite.

---

## 10. Procedure for Adding a New Operation

When implementing a new ECMA-357 operation in `packages/runtime`:

1. **Identify the spec section.** Locate the normative algorithm in ECMA-357 2nd Ed.

2. **Write the Dafny proof first.**
   - Add a `function` or `method` to the appropriate `.dfy` file.
   - Add at least one `lemma` establishing a non-trivial property.
   - Run `npm run dafny:verify` and confirm 0 errors, 0 warnings.
   - Commit the proof before writing any JS.

3. **Write the oracle conformance test.**
   - In `oracle/test/`, add a test that invokes both oracle and DOM implementation.
   - The test may reference the new Dafny lemma as documentation of what it checks.

4. **Implement in the runtime.**
   - Add the JS function with `@proof`, `@proof-status proven`, `@ecma357`,
     `@lemmas`, and `@oracle-test` annotations.
   - Ensure the oracle conformance test passes.

5. **Submit for review.** CI enforces §6; review enforces semantic correctness
   (that the JS function actually matches the Dafny specification it claims).

---

## 11. Deferred Automation

The following checks are planned but not yet implemented.
They are part of the traceability system once the runtime package is non-empty.

- **`scripts/traceability-check.mjs`** — annotation parser and matrix generator
- **`scripts/gen-oracle-stubs.mjs`** — scaffolds oracle test files from lemma inventory
- **`oracle/test/*.test.js`** — conformance test files (one per proved operation)
- **Property-based testing harness** — fast-check integration for lemma properties
- **Coverage badge** — ratio of proven operations to total spec operations

---

## 12. References

- Bhargavan K. et al. "Everest: Towards a Verified, Drop-In Replacement of HTTPS."
  *SNAPL 2017*. <https://project-everest.github.io>

- Klein G. et al. "seL4: Formal Verification of an OS Kernel." *SOSP 2009*.
  <https://doi.org/10.1145/1629575.1629596>

- Leroy X. "Formally Verified Compiler Back-End." *Journal of Automated Reasoning* 43 (2009).
  <https://doi.org/10.1007/s10817-009-9155-4>

- Necula G. "Proof-Carrying Code." *POPL 1997*.
  <https://doi.org/10.1145/263699.263712>

- Abrial J.-R. *Modeling in Event-B: System and Software Engineering.* CUP, 2010.

- Barnes J. *High Integrity Software: The SPARK Approach to Safety and Security.* Addison-Wesley, 2003.

- RTCA / FAA. *DO-333: Formal Methods Supplement to DO-178C and DO-278A.* 2011.

- Utting M., Legeard B. *Practical Model-Based Testing.* Elsevier, 2007.

- Baudin P. et al. "ACSL: ANSI/ISO C Specification Language." CEA LIST / INRIA, 2008.

- ECMA International. *Standard ECMA-357: ECMAScript for XML (E4X) Specification,*
  2nd Ed. December 2005. `references/ECMA-357_2nd_edition_december_2005.pdf`
