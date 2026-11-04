import { existsSync } from 'node:fs';
import { createRequire } from 'node:module';
import { compiledOutputFile, fail } from './dafny-utils.mjs';

if (!existsSync(compiledOutputFile)) {
  fail(`Generated Dafny output not found: ${compiledOutputFile}`);
}

try {
  const require = createRequire(import.meta.url);
  require(compiledOutputFile);
  process.stdout.write(`Dafny smoke test passed: loaded ${compiledOutputFile}\n`);
} catch (error) {
  fail(`Dafny smoke test failed while loading ${compiledOutputFile}: ${error}`);
}
