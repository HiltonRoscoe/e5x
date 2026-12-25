import { existsSync } from 'node:fs';
import { createRequire } from 'node:module';
import { prototypeOracleFile, fail } from './dafny-utils.mjs';

const require = createRequire(import.meta.url);
const REQUIRED_EXPORTS = ['_dafny', 'E4XTypes', 'E4XCore', 'E4XPrototype', 'E4XHeap', 'E4XHeapOps', 'E4XHeapMut'];

if (!existsSync(prototypeOracleFile)) {
  fail(`Generated Dafny output not found: ${prototypeOracleFile}`);
}

try {
  const mod = require(prototypeOracleFile);
  if (!mod || typeof mod !== 'object') {
    fail(`Oracle did not export a module object: ${prototypeOracleFile}`);
  }
  const missing = REQUIRED_EXPORTS.filter(name => !mod[name]);
  if (missing.length > 0) {
    fail(`Oracle is missing expected exports (${missing.join(', ')}): ${prototypeOracleFile}`);
  }
  process.stdout.write('Dafny smoke test passed: loaded E4X oracle (e4x-core.js)\n');
} catch (error) {
  fail(`Dafny smoke test failed while loading E4X oracle (${prototypeOracleFile}): ${error}`);
}
