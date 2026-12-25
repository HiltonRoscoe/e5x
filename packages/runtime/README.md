# @e5x/runtime

DOM-backed `XML`, `XMLList`, `QName`, and `Namespace` for ECMA-357. This package is ordinary JavaScript. XML literals are tagged templates. E4X punctuation (`.@`, `..`, `::`, `default xml namespace`) lives in [`@e5x/syntax`](https://www.npmjs.com/package/@e5x/syntax).

## Node

```sh
npm install @e5x/runtime linkedom
```

```js
import { xml } from '@e5x/runtime/node';

const name = 'Tea';
const order = xml`<order id="1"><item>${name}</item></order>`;
console.log(order.child('0').toString()); // Tea
```

`@e5x/runtime/node` builds a document with the optional peer dependency `linkedom` and calls `setDOMParser` and `setOwnerDocument`. The main entry does not require `linkedom`; use it in the browser, where `DOMParser` and `document` already exist:

```js
import { xml } from '@e5x/runtime';
```

`order.item` and `order.item[0].name = 'John'` work through the `XML` proxy. `order.@id` and `order..item` are not ordinary JavaScript; call `order.attribute('id')` and `order.descendants('item')` (or pass `'*'`, `'@name'`, or a `QName`).

## Manual DOM host

```js
import { parseHTML, DOMParser } from 'linkedom';
import { setDOMParser, setOwnerDocument, xml } from '@e5x/runtime';

const { document } = parseHTML('<!DOCTYPE html><html></html>');
setOwnerDocument(document);
setDOMParser(DOMParser);
```

Node 22 or newer.
