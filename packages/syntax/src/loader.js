/**
 * Node loader hook for `*.e5x.js`. Shares `transform` with the Vite plugin.
 */
import { readFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { transform } from './transform.js';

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
  const source = await readFile(fileURLToPath(url), 'utf8');
  return {
    format: 'module',
    source: transform(source, fileURLToPath(url)),
    shortCircuit: true
  };
}
