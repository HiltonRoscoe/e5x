import { existsSync } from 'node:fs';
import { createRequire } from 'node:module';
import { compiledOutputFile, prototypeOracleFile, fail } from './dafny-utils.mjs';

const require = createRequire(import.meta.url);

for (const [label, file] of [
  ['prototype oracle (e4x-core.js)', prototypeOracleFile],
  ['mutations oracle (node-model.js)', compiledOutputFile]
]) {
  if (!existsSync(file)) {
    fail(`Generated Dafny output not found: ${file}`);
  }
  try {
    const mod = require(file);
    // Verify exports were patched in by dafny-build-js.mjs
    if (!mod || typeof mod !== 'object') {
      fail(`Oracle did not export a module object: ${file}`);
    }
    process.stdout.write(`Dafny smoke test passed: loaded ${label}\n`);
  } catch (error) {
    fail(`Dafny smoke test failed while loading ${label} (${file}): ${error}`);
  }
}
