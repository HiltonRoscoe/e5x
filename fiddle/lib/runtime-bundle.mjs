/**
 * Builds a self-contained ES module string for `@e5x/runtime` from
 * `packages/runtime/src/*.js` (excluding Node-only entry points).
 *
 * The fiddle loads this ESM source via an import map `data:` URL inside a
 * sandboxed iframe so lowered `import { ... } from '@e5x/runtime'` statements
 * resolve natively in any browser without a server or external CDN.
 */
import { readFileSync, readdirSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
export const repoRoot = path.resolve(__dirname, '..', '..');
export const runtimeSrcDir = path.join(repoRoot, 'packages', 'runtime', 'src');

const NODE_ONLY_FILES = new Set(['node.js']);

export const RUNTIME_EXPORTS = [
  'XML',
  'QName',
  'XMLList',
  'Namespace',
  'NoNamespace',
  'domNodeKind',
  'parsePropertyKey',
  'escapeText',
  'escapeAttr',
  'serialiseNode',
  'DOM_NODE_KIND',
  'VALID_NODE_KINDS',
  'createElement',
  'createList',
  'setOwnerDocument',
  'xml',
  'xmlList',
  'setDOMParser',
  'isXMLName',
  'addXml',
  'forEachValues',
  'settings',
  'setSettings',
  'defaultSettings',
  'setDefaultNamespace',
  'getDefaultNamespace',
  'enterFunctionContainingDefault',
  'popScopeFrame'
];

/**
 * Assemble all browser-compatible runtime modules into one ESM source string.
 *
 * @returns {string}
 */
export function buildRuntimeEsmSource() {
  const files = readdirSync(runtimeSrcDir)
    .filter((name) => name.endsWith('.js') && !NODE_ONLY_FILES.has(name))
    .sort();

  const bodies = files.map((name) => {
    const code = readFileSync(path.join(runtimeSrcDir, name), 'utf8').replace(/\r\n/g, '\n');
    return `factories[${JSON.stringify(name)}] = function (require, module, exports) {\n${code}\n};`;
  });

  return `const _e5xApi = (function () {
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
    if (!factory) throw new Error('E5X runtime bundle: missing ' + key);
    const module = { exports: {} };
    cache[key] = module;
    function localRequire(id) {
      return req(normalize(key, id));
    }
    factory(localRequire, module, module.exports);
    return module.exports;
  }
  ${bodies.join('\n')}
  return req('index.js');
})();

export const {
  ${RUNTIME_EXPORTS.join(',\n  ')}
} = _e5xApi;

export default _e5xApi;
`;
}
