# Development guide
This document describes the local development flow for this repository: the Dafny gate, the package tests, and the `*.e5x.js` host.

## Prerequisites
- Node.js `>=22` (see `package.json` `engines`)
- npm (matching your Node install)
- Dafny 4.x (required for `build:dafny`)

## Install dependencies
```sh
npm ci
```

`@e5x/babel-plugin` depends on Babel 7 helpers and peers `@babel/core` `^7.23.0`. The root devDependency is `@babel/core` 7. Vite is a devDependency of `@e5x/syntax` for the browser example, and an optional peer for apps that use the Vite plugin. The transform does not import Vite.

## Dafny pipeline
Run the full Dafny gate:
```sh
npm run build:dafny
```

This runs:
1. `toolchain:check` — resolves the Dafny command and validates the major version.
2. `dafny:verify` — verifies every file in `dafnyFilesForVerify` (`scripts/dafny-utils.mjs`) and fails on warnings or errors.
3. `dafny:build:js` — compiles the prototype modules to `oracle/e4x-core.js` and `E4xMutations.dfy` to `oracle/node-model.js`. Both are gitignored.
4. `dafny:smoke` — smoke-loads those artifacts in Node.

The recorded verify result is the Dafny checkpoint in `IMPLEMENTATION.md`. This page does not copy those counts. Phases that do not change `dafny/` leave that checkpoint in place.

## JavaScript checks
```sh
npm test
npm run oracle:conformance
npm run traceability:check
npm run lint
```

`npm test` runs each workspace test script: the runtime (Mocha), the Babel plugin (Mocha), and `@e5x/syntax` (`node --test`). There is no `ci:phase1`, `test:babel7`, or `test:babel8` script.

## `*.e5x.js`
The loader and the Vite plugin share `packages/syntax/src/transform.js`. From the repository root:

```sh
npm run example:node    # examples/node/tea.mjs and tea.e5x.js
npm run example:order   # examples/node/order.e5x.js
npm run example:vite
```

`example:node` is the short consumer path (`@e5x/runtime/node`). `example:order` is the conformance sample. The Vite script is:

```sh
node ./node_modules/vite/bin/vite.js build --config ./examples/browser/vite.config.js
```

That writes `examples/browser/dist/` (`dist/` is gitignored). The syntax test reads `#out` back with headless Edge when `C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe` is installed. `examples/browser/index.html` is the separate IIFE page. `scripts/bundle-browser-example.mjs` regenerates `examples/browser/e5x.js`. Do not hand-edit that file.

Phase 6, the query annex, is deferred. Do not add FontoXPath, `xpath`, or an `xquery` template under that deferral.

## Dafny command resolution
Build scripts resolve Dafny in this order:
1. `DAFNY_BIN` (explicit path to `dafny`)
2. `DAFNY_TOOL_CMD` (full command prefix, e.g. `dotnet tool run dafny`)
3. `dafny` on PATH
4. `%USERPROFILE%\dafny\Dafny.exe` (Windows: standard user-local zip-release location)
5. `dotnet tool run dafny` (requires `dotnet tool restore` first)

If no resolver works, scripts fail with setup guidance.

Optional override:
- `DAFNY_EXPECTED_MAJOR` (default `4`)
- `DAFNY_SOLVER_PATH` (path to `z3` executable when Dafny cannot locate Z3 automatically, e.g. `dotnet tool` installs)

## Generated artifacts
- `npm run dafny:build:js` writes `oracle/e4x-core.js` and `oracle/node-model.js`.
- Those files are gitignored. Do not edit them.

## Publish
The root package is `"private": true`. Do not publish it. Publish from a clean `master` (or the release commit) after `npm test`. The scope `@e5x` has to exist on npmjs.com before the first publish; creating it is a step in the npm website UI, then `npm login` on this machine.

From the repository root, dry-run each tarball and read the file list. `files` should keep out `test/`, `dafny/`, and `oracle/`:

```sh
npm publish --dry-run --access public -w @e5x/runtime
npm publish --dry-run --access public -w @e5x/syntax
npm publish --dry-run --access public -w @e5x/babel-plugin
```

Publish in this order. `syntax` depends on `runtime`, and the Babel plugin peers it. Wait until each version is visible on the registry before the next publish:

```sh
npm publish --access public -w @e5x/runtime
npm publish --access public -w @e5x/syntax
npm publish --access public -w @e5x/babel-plugin
```

Confirm with `npm view @e5x/runtime version` (and the same for `@e5x/syntax` and `@e5x/babel-plugin`). Consumers then run `npm install @e5x/runtime`. Bump the `version` in the package you are shipping, and the `@e5x/runtime` range in the other two when the runtime version moves, before the next publish.

## Publish
The root package is `"private": true`. Do not publish it. Publish from a clean `master` (or the release commit) after `npm test`. The scope `@e5x` has to exist on npmjs.com before the first publish; creating it is a step in the npm website UI, then `npm login` on this machine.

From the repository root, dry-run each tarball and read the file list. `files` should keep out `test/`, `dafny/`, and `oracle/`:

```sh
npm publish --dry-run --access public -w @e5x/runtime
npm publish --dry-run --access public -w @e5x/syntax
npm publish --dry-run --access public -w @e5x/babel-plugin
```

Publish in this order. `syntax` depends on `runtime`, and the Babel plugin peers it. Wait until each version is visible on the registry before the next publish:

```sh
npm publish --access public -w @e5x/runtime
npm publish --access public -w @e5x/syntax
npm publish --access public -w @e5x/babel-plugin
```

Confirm with `npm view @e5x/runtime version` (and the same for `@e5x/syntax` and `@e5x/babel-plugin`). Consumers then run `npm install @e5x/runtime`. Bump the `version` in the package you are shipping, and the `@e5x/runtime` range in the other two when the runtime version moves, before the next publish.

## CI
`.github/workflows/ci.yml` runs on push to `master`, `main`, and `phase*/**`, and on every pull request. The `dafny` job uses Node 24. It runs `npm ci`, `dafny:verify`, `dafny:build:js`, `dafny:smoke`, `oracle:conformance`, and `traceability:check`, then uploads `oracle/`. The `packages` job downloads that oracle and runs `npm run lint` and `npm test` on Node 22 and Node 24.

This checkout's branch is `master`. A push to `master` does not start that workflow. A pull request does.
