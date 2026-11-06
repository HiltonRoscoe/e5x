import { createRequire } from 'node:module';
import { xml, setDOMParser, setOwnerDocument } from '@e5x/runtime';

const require = createRequire(import.meta.url);
const { DOMParser, parseHTML } = require('linkedom');

const { document } = parseHTML('<!DOCTYPE html><html></html>');
setOwnerDocument(document);
setDOMParser(DOMParser);

const name = 'Tea';
const order = xml`<order id="1"><item>${name}</item></order>`;
const text = order.item.toString();
if (text !== 'Tea') {
  console.error(text);
  process.exit(1);
}
console.log(text);
