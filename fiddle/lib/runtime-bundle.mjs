/**
 * Builds a self-contained ES module string for `@e5x/runtime` from
 * `packages/runtime/src/*.js` (excluding Node-only entry points).
 *
 * Delegates to `scripts/runtime-cjs-bundle.mjs` so the fiddle and the
 * browser example share one CommonJS-to-browser wrapper implementation.
 */
export {
  repoRoot,
  runtimeSrcDir,
  RUNTIME_EXPORTS,
  buildRuntimeEsmSource
} from '../../scripts/runtime-cjs-bundle.mjs';
