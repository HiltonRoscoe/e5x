/**
 * Unit tests for scripts/runtime-cjs-bundle.mjs verifying both the browser IIFE
 * and ESM runtime bundle outputs stay consistent and omit Node-only modules.
 */
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import vm from 'node:vm';
import {
  RUNTIME_EXPORTS,
  buildBrowserIifeBundle,
  buildRuntimeEsmSource
} from './runtime-cjs-bundle.mjs';

describe('scripts/runtime-cjs-bundle.mjs', () => {
  it('excludes Node-only entry points from both ESM and IIFE bundles', () => {
    const esm = buildRuntimeEsmSource();
    const iife = buildBrowserIifeBundle();
    assert.doesNotMatch(esm, /factories\["node\.js"\]/);
    assert.doesNotMatch(iife, /factories\["node\.js"\]/);
    assert.match(esm, /factories\["index\.js"\]/);
    assert.match(iife, /factories\["index\.js"\]/);
  });

  it('evaluates the browser IIFE and exposes every symbol in RUNTIME_EXPORTS on globalThis.E5X', () => {
    const iife = buildBrowserIifeBundle();
    const sandbox = { globalThis: null };
    sandbox.globalThis = sandbox;
    vm.runInNewContext(iife, sandbox, { filename: 'e5x.js' });

    assert.ok(sandbox.E5X && typeof sandbox.E5X === 'object');
    for (const name of RUNTIME_EXPORTS) {
      assert.ok(
        Object.prototype.hasOwnProperty.call(sandbox.E5X, name),
        `missing export ${name} on globalThis.E5X`
      );
      assert.notStrictEqual(sandbox.E5X[name], undefined, `export ${name} is undefined`);
    }
  });

  it('emits matching named and default ESM exports for every RUNTIME_EXPORTS entry', () => {
    const esm = buildRuntimeEsmSource();
    for (const name of RUNTIME_EXPORTS) {
      assert.match(esm, new RegExp(`\\b${name}\\b`), `missing ${name} in ESM bundle`);
    }
    assert.match(esm, /export default _e5xApi;/);
  });
});
