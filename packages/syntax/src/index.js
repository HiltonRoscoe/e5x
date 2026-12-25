/**
 * @e5x/syntax
 *
 * ECMA-357 2nd Edition (December 2005). The transform lowers the punctuators
 * and `for each` in a `*.e5x.js` file onto the proved runtime calls.
 * Ordinary `.js` files stay on the Babel plugin.
 */
export { transform, transformWithMap } from './transform.js';
export { e5x } from './vite.js';
