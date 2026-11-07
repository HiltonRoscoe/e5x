/**
 * Node module register hook. Load with `node --import @e5x/syntax/register`.
 * No --experimental-strip-types. The loader is plain JavaScript.
 */
import { register } from 'node:module';

register('./loader.js', import.meta.url);
