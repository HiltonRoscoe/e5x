/**
 * Bundle packages/runtime/src into examples/browser/e5x.js so the
 * browser page can load the CommonJS runtime without a bundler.
 */
import { readFileSync, readdirSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const srcDir = path.join(repoRoot, 'packages', 'runtime', 'src');
const outFile = path.join(repoRoot, 'examples', 'browser', 'e5x.js');

const NODE_ONLY_FILES = new Set(['node.js']);
const files = readdirSync(srcDir)
  .filter((name) => name.endsWith('.js') && !NODE_ONLY_FILES.has(name))
  .sort();
const bodies = files.map((name) => {
  const code = readFileSync(path.join(srcDir, name), 'utf8').replace(/\r\n/g, '\n');
  return `factories[${JSON.stringify(name)}] = function (require, module, exports) {\n${code}\n};`;
});

const bundle = `'use strict';
(function (global) {
  const factories = {};
  const cache = {};
  function normalize(fromKey, id) {
    const slash = fromKey.lastIndexOf('/');
    const dir = slash < 0 ? '' : fromKey.slice(0, slash);
    const parts = [];
    for (const part of (dir + '/' + id).split('/')) {
      if (part === '' || part === '.') continue;
      if (part === '..') parts.pop();
      else parts.push(part);
    }
    let key = parts.join('/');
    if (!key.endsWith('.js')) key += '.js';
    return key;
  }
  function req(key) {
    if (cache[key]) return cache[key].exports;
    const factory = factories[key];
    if (!factory) throw new Error('E5X bundle: missing ' + key);
    const module = { exports: {} };
    cache[key] = module;
    function localRequire(id) {
      return req(normalize(key, id));
    }
    factory(localRequire, module, module.exports);
    return module.exports;
  }
  ${bodies.join('\n')}
  global.E5X = req('index.js');
})(globalThis);
`;

writeFileSync(outFile, bundle);
console.log(outFile);
