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
3. `dafny:build:js` — compiles the Dafny modules to `oracle/e4x-core.js` (gitignored).
4. `dafny:smoke` — smoke-loads that oracle in Node and checks its module exports.

The recorded verify result is the Dafny checkpoint in `IMPLEMENTATION.md`. This page does not copy those counts. Phases that do not change `dafny/` leave that checkpoint in place.

## JavaScript checks
```sh
npm test
npm run typecheck
npm run oracle:conformance
npm run traceability:check
npm run lint
npm run fiddle:test
```

All test suites (`@e5x/runtime`, `@e5x/babel-plugin`, `@e5x/syntax`, `oracle:conformance`, and `fiddle:test`) run on `node --test`. `npm run typecheck` checks the TypeScript consumer contracts (`tsconfig.typecheck.json`). `npm run lint` runs ESLint (`eslint.config.mjs`) across packages, Fiddle, oracle tests, and scripts.

## `*.e5x.js`
The loader and the Vite plugin share `packages/syntax/src/transform.js`. From the repository root:

```sh
npm run example:node    # examples/node/tea.mjs and tea.e5x.js
npm run example:order   # examples/node/order.e5x.js
npm run example:vite
```

`example:node` is the short consumer path (`@e5x/runtime/node`). `example:order` is the conformance sample. The Vite script is:

```sh
npm run example:browser
```

This serves the browser examples locally; `examples/browser/order.html` is the Vite page, and `examples/browser/index.html` is the separate IIFE page. To build the Vite page into `examples/browser/dist/` (`dist/` is gitignored), run `npm run example:browser:build`. The IIFE bundle `examples/browser/e5x.js` is gitignored and built on demand with `npm run example:browser:bundle`.

## E5X Fiddle
`fiddle/` is a client-side static Vite playground that lowers `*.e5x.js` in the browser with `@e5x/syntax` and runs it inside an isolated `sandbox="allow-scripts"` iframe against `@e5x/runtime`:

```sh
npm run fiddle          # start local Vite dev server
npm run fiddle:build    # build static site to fiddle/dist/
npm run fiddle:test     # run unit, preset, and build tests
```

To deploy the static build to GitHub Pages, enable **Settings → Pages → Source: GitHub Actions** and run `.github/workflows/fiddle-pages.yml`.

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
- `npm run dafny:build:js` writes `oracle/e4x-core.js` (gitignored).
- `npm run example:browser:bundle` writes `examples/browser/e5x.js` (gitignored).
- Do not hand-edit generated files.

## Publish
The root package is `"private": true`. Do not publish it. Publish from a clean `main` (or the release commit) after `npm test`. The scope `@e5x` has to exist on npmjs.com before the first publish; creating it is a step in the npm website UI, then `npm login` on this machine.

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

### Release workflow (`prepare-release.yml` + `publish.yml`)

To avoid manual version-bump commits while keeping real SemVer versions in `package.json` and `package-lock.json` (for accurate SBOM/SCA PURLs and compatibility with `main` branch protection):

1. Run the **Prepare Release PR** workflow (`.github/workflows/prepare-release.yml`) from `main` via **Actions → Prepare Release PR → Run workflow** and select `patch`, `minor`, `major`, or `custom` + an explicit version (or run `npm run release:bump -- minor` locally). It bumps the root `package.json`, all three workspace manifests, internal `@e5x/runtime` ranges, and `package-lock.json`, validates the CycloneDX SBOM, and opens a `chore(release): vX.Y.Z` pull request using `GITHUB_TOKEN`.
2. Wait for CI and CodeQL to pass on that PR, then merge it into `main`.
3. Create a GitHub Release on `main` with tag `vX.Y.Z` (or push tag `vX.Y.Z`). That triggers `.github/workflows/publish.yml`.

### GitHub Actions trusted publishing & SBOM attestation

The semver-tag workflow at `.github/workflows/publish.yml` (`v[0-9]*.[0-9]*.[0-9]*`) uses npm trusted publishing, not an npm token. An npm package administrator must configure a GitHub Actions trusted publisher **on each package**, including `@e5x/babel-plugin`, with these values:

- Organization or user: `HiltonRoscoe`
- Repository: `e5x`
- Workflow filename: `publish.yml`
- Environment: leave blank (the publish job does not use a GitHub environment)

A successful runtime or syntax publish does not authorize the Babel plugin. If its publish fails with `E404` on the registry `PUT`, check that package's trusted-publisher settings and publishing access. Successful provenance signing alone does not establish npm publishing authorization.

Before running CI or publishing, the `preflight` job verifies that:
1. The tagged commit is reachable from `origin/main`.
2. The tag is valid semver (`vX.Y.Z` or `vX.Y.Z-prerelease`) and matches `version` in the root `package.json` and all three workspace manifests (`@e5x/runtime`, `@e5x/syntax`, `@e5x/babel-plugin`).
3. Internal `@e5x/runtime` ranges in `@e5x/syntax` (`dependencies`) and `@e5x/babel-plugin` (`peerDependencies`) match `^<version>`, and `package-lock.json` is in sync.

You can run the same checks locally before tagging with `npm run release:check` (or `node ./scripts/release-preflight.mjs --tag vX.Y.Z`), `npm run pack:smoke`, and `npm run sbom`.

In parallel with CI, the `verify-tarballs` job packs all three tarballs, verifies that `test/`, `dafny/`, and `oracle/` are excluded, installs the packed `.tgz` files into an isolated temporary directory, runs CJS, ESM, Babel plugin, Vite plugin, register-loader, and `e5x` CLI smoke checks, and validates CycloneDX SBOM generation before the `publish` job requests OIDC credentials (`id-token: write`).

The `publish` job publishes `@e5x/runtime`, waits until the new version is visible on npm, and then publishes `@e5x/syntax` and `@e5x/babel-plugin`. Stable tags publish to `--tag latest`; prerelease tags (e.g. `v0.6.0-rc.1`) publish to the prerelease identifier dist-tag (e.g. `--tag rc`, or `next` for numeric-only prereleases). Exact package versions already present on npm are skipped so a partially completed release can resume without republishing immutable versions. Registry errors other than `E404` stop the job rather than being treated as an unpublished version. To use a workflow fix after a failed release, create a new tag on a release commit on `main` containing the fix; rerunning the old Actions run still uses the old workflow.

After `publish` succeeds, the `sbom` job generates a CycloneDX 1.5 SBOM via built-in `npm sbom` (`scripts/generate-sbom.mjs`), attests it to the release tarballs via `actions/attest`, uploads it as a 90-day workflow artifact, and attaches `e5x-vX.Y.Z.cdx.json` to the matching GitHub Release if one exists.

## CI
`.github/workflows/ci.yml` runs on push to `main`, `master`, and `phase*/**`, and on every pull request. The `dafny` job uses Node 24. It runs `npm ci`, `dafny:verify`, `dafny:build:js`, `dafny:smoke`, `oracle:conformance`, and `traceability:check`, then uploads `oracle/`. The `packages` job downloads that oracle and runs `npm run lint`, `npm run typecheck`, `npm test`, and `npm run fiddle:test` on Node 22 and Node 24.
