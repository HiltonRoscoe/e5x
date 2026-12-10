# Contributing to E5X

E5X is a fresh implementation of ECMAScript for XML (ECMA-357), written from scratch with a formal verification layer backed by [Dafny](https://dafny.org/). It is not a fork of any existing project.

Using the packages is described in [README.md](README.md). Commands, the Dafny gate, and CI are in [DEVELOPMENT.md](DEVELOPMENT.md).

## Repository layout

```
packages/
  babel-plugin/   @e5x/babel-plugin — JSX literals in ordinary .js
  runtime/        @e5x/runtime — DOM-backed XML, XMLList, QName, and Namespace
  syntax/         @e5x/syntax — *.e5x.js Node loader and Vite plugin
dafny/            Formal specification (Dafny 4.x)
oracle/           Conformance sidecar. oracle/*.js is rebuilt by build:dafny and is gitignored
scripts/          Dafny pipeline, browser bundle, and the traceability check
examples/         Node programs (tea.mjs, tea.e5x.js, order.mjs, order.e5x.js) and the browser pages
DESIGN.md         Normative reference policy and the XDM-over-DOM rationale
IMPLEMENTATION.md Current status. Phase 6, the query annex, is deferred
README.md         Install paths for the three packages
```

## Prerequisites

- Node.js ≥ 22
- Dafny 4.x for the formal verification layer (see `dafny/BUILD.md`)

## Development

```sh
# Install workspace dependencies
npm ci

# Dafny gate: verify, build the two oracle files, smoke-load them.
# The recorded result is the Dafny checkpoint in IMPLEMENTATION.md.
npm run build:dafny

# Package tests (runtime, Babel plugin, and @e5x/syntax), oracle, traceability, lint
npm test
npm run oracle:conformance
npm run traceability:check
npm run lint

# *.e5x.js example. No --experimental-strip-types.
node --import @e5x/syntax/register ./examples/node/order.e5x.js
```

Phase 6 is deferred. This tree does not depend on FontoXPath, and it has no `xpath` method and no `xquery` template.
- Node.js ≥ 22.18.0
- Dafny 4.x for the formal verification layer (see [DEVELOPMENT.md](DEVELOPMENT.md))

## Dafny

The `dafny/` directory contains the formal specification. All `.dfy` files must verify with 0 errors before any PR is merged. The resolver order and environment variables are in [DEVELOPMENT.md](DEVELOPMENT.md).

Phase 6 is deferred. This tree does not depend on FontoXPath, and it has no `xpath` method and no `xquery` template.

## License

MIT. All code in this repository is original work.
