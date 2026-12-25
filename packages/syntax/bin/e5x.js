#!/usr/bin/env node
/**
 * Run a *.e5x.js file with the E5X loader.
 * Usage: e5x <file.e5x.js> [args...]
 */
import { spawnSync } from 'node:child_process';

const file = process.argv[2];
if (!file || file === '-h' || file === '--help') {
  console.error('usage: e5x <file.e5x.js> [args...]');
  process.exit(file ? 0 : 1);
}

const registerUrl = new URL('../src/register.js', import.meta.url).href;
const child = spawnSync(
  process.execPath,
  ['--import', registerUrl, file, ...process.argv.slice(3)],
  { stdio: 'inherit' }
);

if (child.error) {
  console.error(child.error.message);
  process.exit(1);
}
process.exit(child.status === null ? 1 : child.status);
