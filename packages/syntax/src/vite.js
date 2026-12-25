/**
 * Vite plugin. The same transform as the Node loader, and only `*.e5x.js`.
 */
import { transformWithMap } from './transform.js';

export function e5x() {
  return {
    name: '@e5x/syntax',
    enforce: 'pre',
    transform(code, id) {
      const file = id.split('?')[0];
      if (!file.endsWith('.e5x.js')) return null;
      return transformWithMap(code, file);
    }
  };
}
