# Contributing to E5X

E5X is a fresh implementation of ECMAScript for XML (ECMA-357), written from scratch with a formal verification layer backed by [Dafny](https://dafny.org/). It is not a fork of any existing project.

Using the packages is described in [README.md](README.md). Commands, the Dafny gate, and CI are in [DEVELOPMENT.md](DEVELOPMENT.md).

## Repository layout

```
packages/
  babel-plugin/   @e5x/babel-plugin — JSX literals in ordinary .js
  runtime/        @e5x/runtime — DOM-backed XML, XMLList, QName, and Namespace
  syntax/         @e5x/syntax — *.e5x.js Node loader and Vite plugin
fiddle/           E5X Fiddle — client-side Vite playground
dafny/            Formal specification (26 Dafny 4.x modules)
oracle/           Conformance sidecar. oracle/*.js is rebuilt by build:dafny and is gitignored
scripts/          Dafny pipeline, browser bundle, and the traceability check
examples/         Node programs (tea, order, ubl-order-invoice) and the browser pages
test/             TypeScript consumer contract checks (`npm run typecheck`)
DESIGN.md         Normative reference policy and the XDM-over-DOM rationale
IMPLEMENTATION.md Current status, Dafny checkpoint, and clause scoreboard
SYNTAX.md         Supported E5X syntax and XPath 3.1 equivalents
TRACEABILITY.md   Proof-first traceability policy and CI gates
README.md         Install paths and supported syntax overview
```

## Prerequisites

- Node.js ≥ 22.18.0
- Dafny 4.x for the formal verification layer (see [DEVELOPMENT.md](DEVELOPMENT.md))

## Dafny

The `dafny/` directory contains the formal specification. All `.dfy` files must verify with 0 errors before any PR is merged. The resolver order and environment variables are in [DEVELOPMENT.md](DEVELOPMENT.md).

Phase 6 is deferred. This tree does not depend on FontoXPath, and it has no `xpath` method and no `xquery` template.
