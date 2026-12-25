/**
 * Bundle packages/runtime/src into examples/browser/e5x.js so the
 * browser page can load the CommonJS runtime without a bundler.
 */
import { writeFileSync } from 'node:fs';
import path from 'node:path';
import { buildBrowserIifeBundle, repoRoot } from './runtime-cjs-bundle.mjs';

const outFile = path.join(repoRoot, 'examples', 'browser', 'e5x.js');
writeFileSync(outFile, buildBrowserIifeBundle());
console.log(outFile);
