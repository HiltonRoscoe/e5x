/**
 * Vite plugin. The same transform as the Node loader, and only `*.e5x.js`.
 */
import { transform } from './transform.js';

export function e5x() {
  return {
    name: '@e5x/syntax',
    enforce: 'pre',
    transform(code, id) {
      const file = id.split('?')[0];
      if (!file.endsWith('.e5x.js')) return null;
      return { code: transform(code, file), map: null };
    }
  };
}
