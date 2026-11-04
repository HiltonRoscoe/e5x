# Implementation Status

Working project name: **E5X** (E4X with modern DX and XQuery annex).
Branch: `phase1/compat-policy` · Last updated: 2026-07-12

---

## Overview

| Layer | What | Status |
|---|---|---|
| Reference policy | Normative reference versions + data model choice | ✅ Done |
| Dafny — read-only E4X | Immutable tree, `[[Get]]`, `[[HasProperty]]`, 13 `XML.prototype` methods, 15 lemmas | ✅ 71 checks |
| Dafny — XDM reference model | Types, `WellFormed` (8 sub-predicates), accessors, 8 helper lemmas | ✅ 32 checks |
| Dafny — E4X mutations | `AddNamespaceBinding`/`DeleteChild` fully proved; `InsertChild`/`ReplaceChild` WellFormed_NoDepth proved | ✅ 29 checks |
| Babel plugin | E4X literal → `simple4x` runtime transformation | ✅ v1.2.2 (existing) |
| Runtime (`simple4x` integration) | Full E4X runtime surface | 🔲 Not started |
| Query backend (FontoXPath) | XPath 3.1 / XQuery 3.1 integration | 🔲 Not started |
| E5X query syntax | `query from … where … return` / `xquery\`…\`` tagged template | 🔲 Not started |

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
- **`LocalNsBindings` vs `ComputedNsBindings`**: E4X §9.1.1.13 explicitly does not require namespace inheritance; `LocalNsBindings` (per-node stored) is E4X semantics, `ComputedNsBindings` (ancestor walk) is XDM/XPath semantics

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
