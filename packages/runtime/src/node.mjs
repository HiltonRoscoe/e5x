import { createRequire } from 'node:module';

// Delegate DOM initialization to CJS node.js so loading both CJS and ESM
// `@e5x/runtime/node` shares the exact same linkedom document and DOMParser
// without overwriting host singletons twice.
const require = createRequire(import.meta.url);
require('./node.js');

export * from './index.mjs';
export { default } from './index.mjs';
