import { createRequire } from 'node:module';
import { setDOMParser, setOwnerDocument } from './index.mjs';

const require = createRequire(import.meta.url);
const { DOMParser, parseHTML } = require('linkedom');

const { document } = parseHTML('<!DOCTYPE html><html></html>');
setOwnerDocument(document);
setDOMParser(DOMParser);

export * from './index.mjs';
export { default } from './index.mjs';
