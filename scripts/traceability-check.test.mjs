import { describe, it } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { runTraceabilityCheck } from './traceability-check.mjs';

function makeTempProject(files) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'e5x-trace-'));
  for (const [rel, content] of Object.entries(files)) {
    const abs = path.join(dir, rel);
    fs.mkdirSync(path.dirname(abs), { recursive: true });
    fs.writeFileSync(abs, content, 'utf8');
  }
  return dir;
}

describe('scripts/traceability-check.mjs (AST annotation gate)', () => {
  it('parses class methods (including static, getter, computed Symbol, multiline) and exported functions', () => {
    const dir = makeTempProject({
      'dafny/Sample.dfy': 'module S {\n  function Foo(): int { 1 }\n  function Bar(): int { 2 }\n}\n',
      'oracle/test/sample.test.js': '// e4x-core.js packages/runtime\n',
      'packages/runtime/src/XML.js': `
        class XML {
          /**
           * @proof dafny/Sample.dfy#Foo
           * @proof-status proven
           * @oracle-test oracle/test/sample.test.js
           */
          static settings(
            opts = { a: '{not a brace}' }
          ) { return opts; }

          /**
           * @proof dafny/Sample.dfy#Bar
           * @proof-status out-of-scope
           */
          get [Symbol.toStringTag]() { return 'XML'; }
        }
        /**
         * @proof dafny/Sample.dfy#Foo
         * @proof-status proven
         * @oracle-test oracle/test/sample.test.js
         */
        function helper() { return 1; }
        module.exports = { XML, helper };
      `
    });
    try {
      const res = runTraceabilityCheck({ rootDir: dir, writeMatrix: false });
      assert.deepStrictEqual(res.errors, []);
      assert.strictEqual(res.matrix.length, 3);
      assert.strictEqual(res.pairedProven, 2);
      assert.strictEqual(res.unpairedProven.length, 0);
      assert.strictEqual(res.outOfScope, 1);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it('rejects @proof-status axiomatized without @proof-gap and accepts it when @proof-gap is present', () => {
    const dir = makeTempProject({
      'dafny/Sample.dfy': 'module S {\n  function Foo(): int { 1 }\n}\n',
      'packages/runtime/src/mod.js': `
        /**
         * @proof dafny/Sample.dfy#Foo
         * @proof-status axiomatized
         */
        function missingGap() {}

        /**
         * @proof dafny/Sample.dfy#Foo
         * @proof-status axiomatized
         * @proof-gap Uses assume {:axiom} Pending in Sample.dfy.
         */
        function withGap() {}

        module.exports = { missingGap, withGap };
      `
    });
    try {
      const res = runTraceabilityCheck({ rootDir: dir, writeMatrix: false });
      assert.strictEqual(res.axiomatized, 2);
      assert.strictEqual(res.errors.length, 1);
      assert.match(res.errors[0], /missingGap.*missing @proof-gap/);
      const withGapRow = res.matrix.find(r => r.name === 'withGap');
      assert.match(withGapRow.proofGap, /assume \{:axiom\} Pending/);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it('rejects unproven status, missing @proof, unknown Dafny declaration, and nonexistent @oracle-test', () => {
    const dir = makeTempProject({
      'dafny/Sample.dfy': 'module S {\n  function RealDecl(): int { 1 }\n}\n',
      'packages/runtime/src/mod.js': `
        /**
         * @proof dafny/Sample.dfy#RealDecl
         * @proof-status unproven
         */
        function badStatus() {}

        /**
         * @proof dafny/Sample.dfy#MissingDecl
         * @proof-status proven
         * @oracle-test oracle/test/does-not-exist.test.js
         */
        function badRefs() {}

        module.exports = { badStatus, badRefs };
      `
    });
    try {
      const res = runTraceabilityCheck({ rootDir: dir, writeMatrix: false });
      assert.ok(res.errors.some(e => /badStatus.*unproven/.test(e)));
      assert.ok(res.errors.some(e => /badRefs.*does not match a Dafny declaration/.test(e)));
      assert.ok(res.errors.some(e => /badRefs.*@oracle-test file does not exist/.test(e)));
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
});
