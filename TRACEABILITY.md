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

The E5X project adopts the same discipline: Dafny is the proof language.
The compiler emits the oracle JavaScript. `packages/runtime` is a handwritten
DOM refinement. Paired fixtures check that refinement against the oracle.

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
oracle/e4x-core.js       — compiled Dafny oracle (immutable + heap modules)
       ↓  [conforms to, via]
Oracle conformance tests  (oracle/test/)
       ↓  [implemented by]
packages/runtime/src/**/*.js  — handwritten DOM refinement
```

`oracle/e4x-core.js` is gitignored. `npm run dafny:build:js` rebuilds it.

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
| `out-of-scope` | Operation explicitly excluded from E5X (e.g. `setDOMParser`, a DOM host hook) | Yes, with justification |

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
 * @proof-gap assume {:axiom} Acyclic(store') in InsertChildWellFormed.
 *   Blocked on a missing precondition: a root must not be inserted under its
 *   own descendant. DOM throws HierarchyRequestError for that insertion.
 *   DepthBound is proved. See DESIGN.md, Known gap.
 */
function insertChildAt(index, child) { ... }
```

### 5.4 Out-of-scope operations

```js
/**
 * @proof dafny/ToXml.dfy#ToXMLFromString
 * @proof-status out-of-scope
 *   Dafny parses with E4XXmlParse. This is the DOM hosting hook, the same
 *   kind of hook as setOwnerDocument.
 */
function setDOMParser(Parser) { ... }
```

`Statements.dfy` `ForEach` verifies ECMA-357 §12.3. `@e5x/syntax` lowers `for each` onto `forEachValues`.

---

## 6. CI Enforcement

`.github/workflows/ci.yml` runs the Dafny gate, then `oracle:conformance` and
`traceability:check` in the `dafny` job, then `lint`, `typecheck`, `npm test`, and `fiddle:test` in the
`packages` job.

### 6.1 `dafny:verify` — Proof gate

The `dafny` job runs `npm run dafny:verify` with `DAFNY_SOLVER_PATH` set to
the system `z3`. The file list is `dafnyFilesForVerify` in
`scripts/dafny-utils.mjs`. Any error or warning blocks the build. The
recorded result is the Dafny checkpoint in `IMPLEMENTATION.md`. The same job
then runs `dafny:build:js`, `dafny:smoke`, `oracle:conformance`, and
`traceability:check`, and uploads `oracle/`.

### 6.2 `traceability:check` — Annotation gate

A CI script (`scripts/traceability-check.mjs`, parsed with Acorn AST and tested by `scripts/traceability-check.test.mjs`) performs the following:

1. **Annotation presence**: Every class method on `XML`, `XMLList`, `QName`,
   and `Namespace` (including `static`, getter/setter, computed `Symbol`, and
   multiline signatures), and every top-level function whose name appears in any
   runtime `module.exports`, must have `@proof` and `@proof-status`.
   Missing annotations fail the build. `@e5x/syntax` is outside this check.

2. **Dafny reference resolution & `@oracle-test` existence**: For every `@proof <file>#<function>` tag,
   verify that:
   - The file `<file>` exists in the repository.
   - The file contains a `function`, `method`, `lemma`, `predicate`, `datatype`, `type`, or `const` named `<function>`.
   - Any declared `@oracle-test` path exists on disk.

3. **Status gate**: If any exported function has `@proof-status unproven`,
   exit with code 1. No implementation without proof. If any function has
   `@proof-status axiomatized`, `@proof-gap` is required or the check fails.

4. **Coverage matrix output**: Emit `traceability-matrix.json` listing every
   annotated function with its `@ecma357`, `@proof`, `@proof-status`,
   `@proof-gap`, and `@oracle-test` values. The file is gitignored.

5. **Paired-testing report**: For each `proven` declaration, print a line when
   `@oracle-test` is missing or does not name a file under `oracle/test/` that
   loads `e4x-core.js` and `packages/runtime`. `axiomatized` and `out-of-scope`
   are counted on their own lines and are not required to pair.

### 6.3 `oracle:conformance` — Behavioral gate

A paired test runs one compiled declaration and the runtime function on the
same fixture and asserts the same observable. The observable is a string, a
boolean, a number, or a sequence of `{ kind, localName, uri, text }`. A
mutation also compares the parent link, recorded as `null` or set. `null` and
`""` stay distinct. Object identity is not compared.

The compiled oracle is `oracle/e4x-core.js` (covering both the immutable modules
and the Phase 3 `Heap` / `HeapOps` / `HeapMut` / `HeapSetName` store). Agreement on a fixture is
evidence for that fixture. It is not a proof that the runtime refines Dafny
for every input.

An oracle-only file, and a file under `packages/runtime/test/`, do not satisfy
the paired-testing report. `out-of-scope` functions are not paired.

---

## 7. The Oracle Conformance Suite

### 7.1 Structure

```
oracle/
  e4x-core.js            — compiled oracle, gitignored, rebuilt by dafny:build:js
  test/
    helpers.js
    abstraction.js       — canonical DOM↔Dafny abstraction (α) and fast-check arbitraries
    construct.test.js
    convert.test.js
    core.test.js
    internal.test.js
    list-prototype.test.js
    mutations.test.js
    names.test.js
    nodeKind.test.js
    nsops.test.js
    pbt-exhaustive-and-pure.test.js       — exhaustive BMP/ASCII & differential PBT
    pbt-parsing-and-initialiser.test.js   — malformed XML fuzzer, rich XML & template initialiser PBT
    pbt-stateful-mutations.test.js        — stateful fc.commands model-based HeapMut suite
    pbt-xmllist-and-operators.test.js     — XMLList read-path, toString, contains, addXml, forwarding & nsops PBT
    phase2.test.js       — current suite file
    phase3.test.js       — current suite file
    prototype.test.js
    serialise.test.js
    toxml-spec.test.js
    toxmlstring-spec.test.js
```

`phase2.test.js` and `phase3.test.js` are part of this suite. They are not a roadmap.
The `pbt-*.test.js` suites extend fixture-based checks with exhaustive domain sweeps, differential property-based tests, malformed XML fuzzing, and stateful model-based mutation sequences over the canonical abstraction function in `abstraction.js` (`npm run oracle:pbt`; configurable via `PBT_RUNS` and replayable via `PBT_SEED`).
The runtime-only proxy trap suite lives in `packages/runtime/test/get-trap.test.js`.

### 7.2 Test contract

A paired conformance test:

1. Builds one scenario as a Dafny value and as the DOM value the runtime accepts. Shared constructors live in `oracle/test/helpers.js`. A no-namespace oracle element uses a DOM node whose recorded uri is null or `""`, matching that Dafny option, when linkedom would otherwise stamp the XHTML namespace.
2. Calls the compiled declaration and the runtime function cited by `@proof`.
3. Asserts the observable from §6.3. The equality assertion is named `Refinement:`.

A model test may call only the compiled oracle. Those tests stay in this suite and do not clear a `proven` row in the paired-testing report.

### 7.3 Lemma-to-test mapping

`npm run dafny:verify` checks the lemmas in `Lemmas.dfy`. The oracle files
below name those lemmas in example titles. They are not one file per lemma.

| Lemma | Example file |
|---|---|
| L1, L7–L14 | `oracle/test/prototype.test.js` |
| L2 | `oracle/test/nodeKind.test.js` |
| L3, L4, L5, L6, L7, L15 | `oracle/test/core.test.js` |
| L15 | also named in `oracle/test/prototype.test.js` |

---

## 8. Proof Gap Policy

An open proof gap is a Dafny `assume {:axiom}`.
Proof gaps are tolerated only under the following conditions:

1. **Documented**: The gap is the axiom line in the `IMPLEMENTATION.md` checkpoint and the known-gap paragraph in `DESIGN.md`.
2. **Annotated**: Every JS function that depends on the axiomatized operation carries `@proof-status axiomatized` and `@proof-gap <description>`.

**Current gap:** **None (0 `assume {:axiom}`).** The earlier `Xdm.dfy` / `E4xMutations.dfy` store (with its two `Acyclic` axioms) was retired; `insertChildAt` (`HeapOps.dfy#Attach`) and `replaceChildAt` (`HeapMut.dfy#XmlReplace`) are `proven` and explicitly enforce acyclicity on DOM nodes.

This repository does not require a tracker issue for the gap.

---

## 9. Proof Inventory

`scripts/traceability-check.mjs` checks each `@proof file#name` by searching that `.dfy` file for a `function`, `method`, `lemma`, `predicate`, `datatype`, `type`, or `const` of that name. Each run writes gitignored `traceability-matrix.json` from the JSDoc tags. That file is the machine-readable inventory.

Module roles are in `dafny/README.md`. This policy does not keep a second list of declaration names.

---

## 10. Procedure for Adding a New Operation

When implementing a new ECMA-357 operation in `packages/runtime`:

1. **Identify the spec section.** Locate the normative algorithm in ECMA-357 2nd Edition. The module that owns the clause is the one named in the `IMPLEMENTATION.md` scoreboard.

2. **Write the Dafny proof first.**
   - Add a `function` or `method` to that module.
   - Add at least one `lemma` establishing a non-trivial property.
   - Run `npm run dafny:verify` and confirm 0 errors, 0 warnings.
   - Commit the proof before writing any JS.

3. **Land the oracle test and the runtime function in the same change.**
   - Add the JS function with `@proof`, `@proof-status proven`, `@ecma357`, `@lemmas`, and `@oracle-test` annotations.
   - In `oracle/test/`, add a test that calls the compiled declaration and the runtime function on one fixture. The test does not have to exist before the function does.
   - `npm run oracle:conformance` compares the observable from §6.3. Agreement on that fixture does not transfer the Dafny proof onto every input.

4. **Submit for review.** CI enforces §6. Review checks that the JS function matches the Dafny specification it claims.

---

## 11. Deferred Automation

`scripts/traceability-check.mjs` and `oracle/test/*.test.js` exist. The CI `dafny` job runs both. There is no `scripts/gen-oracle-stubs.mjs` and no coverage badge.

All `proven` runtime declarations are paired in `oracle/test/` (`0` unpaired proven, `0` axiomatized). New `proven` declarations should ship with a paired `oracle/test/` fixture so the backlog remains at zero.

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
