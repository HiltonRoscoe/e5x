/**
 * Node loader hook for `*.e5x.js`. Shares `transformWithMap` with the Vite plugin
 * and appends an inline V3 source map so Node stack traces map back to `*.e5x.js`.
 */
import { readFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { transformWithMap } from './transform.js';

function isE5x(url) {
  let path;
  try {
    path = fileURLToPath(url);
  } catch {
    return false;
  }
  return path.endsWith('.e5x.js');
}

export async function load(url, context, nextLoad) {
  if (!isE5x(url)) return nextLoad(url, context);
  const filename = fileURLToPath(url);
  const source = await readFile(filename, 'utf8');
  const { code, map } = transformWithMap(source, filename);
  const mapUrl = map && typeof map.toUrl === 'function' ? map.toUrl() : '';
  const output = mapUrl ? `${code}\n//# sourceMappingURL=${mapUrl}\n` : code;
  return {
    format: 'module',
    source: output,
    shortCircuit: true
  };
}
