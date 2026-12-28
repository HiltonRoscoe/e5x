# E5X

E5X puts XML literals and XML queries back into JavaScript.

JavaScript once let you write XML in the source and then read it the way you read an object. A value could be a tree, a child could be a property, and an attribute or a descendant could be named with a punctuator:

```js
const name = 'Tea';
const order = <order id="1"><item>{name}</item></order>;

order.item.toString();                         // Tea
order.@id;                                      // the attribute
order.descendants(new QName(null, 'item'));     // every item element
```

That language is ECMAScript for XML. Ecma standardized it as ECMA-357, and people called it E4X. It was part of ActionScript 3, so Adobe Flash, Flex, and AIR applications used it as ordinary language. Adobe XFA forms, the XML forms inside PDF and LiveCycle, used the same idea in their JavaScript. Firefox implemented it for a time. Node and current browsers do not. A file that contains `<order>` is a syntax error there.

E5X provides a modern implementation of that language. It implements the ECMA-357 2nd Edition (December 2005) surface on Node and in the browser. 

## Why use it

**Lift an application that already speaks this language.** A Flash, Flex, or AIR program, or an XFA form, often keeps its data in XML and reaches that data with E4X literals, attributes, descendants, and namespaces. When the player or the form runtime is no longer the place that code can run, the XML logic still has to go somewhere. E5X is the language piece of that move: the same literals, queries, and edits, hosted by Node or a page. 

**Write new code in the same syntax.** When the data is an order, a form, a configuration file expressed as XML, it can be represented directly in the source, without having to convert it to objects first. 

This is not a full implementation of ECMA-357. The tables further down list the forms that run.

## Install from npm

E5X is published as npm packages you can install and use directly in your project; you do not need to clone this repository. Browse the [E5X packages on npm](https://www.npmjs.com/settings/e5x/packages).

- For E4X punctuation in `*.e5x.js` files, install `@e5x/syntax` (it also installs `@e5x/runtime`):

  ```sh
  npm install @e5x/syntax
  ```

- For the runtime and tagged-template API only:

  ```sh
  npm install @e5x/runtime
  ```

- For JSX-shaped XML literals with Babel, install `@e5x/runtime` and `@e5x/babel-plugin`:

  ```sh
  npm install @e5x/runtime
  npm install --save-dev @e5x/babel-plugin
  ```

## Repository setup

Node.js `>=22`. From the repository root:

```sh
npm ci
```

## Pick a host

| Host | Use it for |
|---|---|
| `*.e5x.js` and `node --import @e5x/syntax/register` | E4X punctuators: `@`, `..`, `::`, `+=` of a literal, filters, `for each`, and `default xml namespace` |
| `` xml`...` `` and `` xmlList`...` `` from `@e5x/runtime` | The same literals in ordinary JavaScript, without those punctuators |
| `@e5x/babel-plugin` | JSX-shaped literals in ordinary `.js`. `+=` of a literal becomes `addXml` |
| Browser | A page that already has `document` and `DOMParser` |

`@e5x/babel-plugin` peers `@babel/core` `^7.23.0`:

```js
plugins: ['@e5x/babel-plugin']
```

The Vite plugin is `e5x()` from `@e5x/syntax/vite`. 

## Node needs a DOM

`@e5x/runtime` stores XML on DOM nodes and parses strings with `DOMParser`. In a browser, the global `document` and `DOMParser` are enough. In Node, install the optional peer dependency `linkedom` and import `@e5x/runtime/node` (or call `setOwnerDocument` and `setDOMParser` manually before the first literal).

Missing hooks throw:

- `E5X: no DOM document. Call setOwnerDocument(doc) before createElement.`
- `E5X: no DOMParser. In Node, call setDOMParser(DOMParser) from linkedom.`

## Example

`examples/node/order.e5x.js` and `examples/node/order.mjs` are assertion programs. The same calls look like this:

```js
import { createRequire } from 'node:module';
import { setDOMParser, setOwnerDocument, QName, XML } from '@e5x/runtime';

const require = createRequire(import.meta.url);
const { DOMParser, parseHTML } = require('linkedom');
const { document } = parseHTML('<!DOCTYPE html><html></html>');
setOwnerDocument(document);
setDOMParser(DOMParser);

const name = 'Tea';
const order = <order id="1"><item>{name}</item></order>;

order.descendants(new QName(null, 'item')).toString(); // Tea
order..item.toString();                                 // Tea
order.@id.toString();                                   // 1
order.children().(localName == 'item');
order.(item == 'Tea');

XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
const printed = order.toXMLString();
```

Run the repository program from the repository root:

```sh
node --import @e5x/syntax/register ./examples/node/order.e5x.js
```

Both unnamespaced elements and the initial `default xml namespace` carry the empty-string URI `""` (ECMA-357 §10.3.2.1), so `order..item` is `Tea`, `order.@id` is `1`, and `order.toXMLString()` pretty-prints directly. After `default xml namespace = 'urn:order'`, `inNamespace..item` matches elements in `urn:order`, and `new QName("item")` uses the same walk.

In ordinary JavaScript the filter is `order.children().filter({ localName: 'item' })`, and the literal is `` xml`<order id="1"><item>${name}</item></order>` ``.

`examples/node/ubl-order-invoice.e5x.js` reads a UBL 2.1 Order and writes the Invoice for it: the seller becomes the accounting supplier, each `cac:LineItem` becomes a `cac:InvoiceLine`, and the payable amount is the sum of the line amounts.

```sh
node --import @e5x/syntax/register ./examples/node/ubl-order-invoice.e5x.js
```

## Syntax that runs

`@e5x/syntax` lowers `*.e5x.js` onto `@e5x/runtime`. Ordinary `.js` stays on the Babel plugin.

| Source | Result |
|---|---|
| `<order>…</order>` and `<>…</>` | `xml` / `xmlList` tagged templates |
| `base.@name`, `base.@*`, `base.@ns::name`, `base.@*::name` | `base.attribute("name")`, `base.attributes()`, `base.attribute(new QName(...))` |
| `base.ns::name`, `base.*::name` | `base.child(new QName(...))` |
| `base..name`, `base..*`, `base..ns::name`, `base..*::name` | `base.descendants("name")`, `base.descendants("*")`, `base.descendants(new QName(...))` |
| `ns::local`, `"uri"::local`, `*::local`, `null::local`, `new QName(...)::local` | `new QName(...)` |
| `base.(…)` (`localName`, `nodeKind`, `true`, `false`, `hasOwnProperty`, `!`/`&&`/`||`, child/`@attr`/nested/qualified paths with `==`/`!=`/`<`/`<=`/`>`/`>=` and `length()`) | `base.filter(...)` |
| `default xml namespace = "…"` | `XML.setDefaultNamespace("…")`. A nested function pushes a frame and pops it |
| `for each (lhs in expr)` and `for each (lhs of expr)` | `for (lhs of forEachValues(expr))` |
| `new QName()` and `new QName("local")` | Left as written. The constructor walks the default namespace |
| `xml.setName(name)` | Left as written. `XML.prototype.setName` |

These forms do not run:

- Arbitrary JS filter expressions outside the verified `FilterExpr` DSL (such as user function calls `order.(fn(x))`, arithmetic `order.(a + b == 3)`, or non-integer floats `order.(price > 1.5)`). The syntax error points at `filter` and `for...of`.
- A `for each` body that depends on `break`, `continue`, a label, or a completion record. The host loop's own control flow is not that proof.
- Prefix preservation. A `QName` stays a uri and a local name.
- `::` with `new QName(null)` is a syntax error.
- A descendant name that is a canonical uint32 integer (`0`..`4294967295`) throws; Boolean, Number, and Object names throw. Non-canonical numeric spellings such as `"1.0"`, `"0x10"`, or `"1e2"` resolve as plain QNames through the default namespace.

`QName.prototype.toString` uses the brace form `{uri}local`. A null uri returns the local name. That is `QNameToString`, not ECMA-357 §13.3.4.2.

## Settings

`XML.setSettings` starts from these defaults:

| Property | Default |
|---|---|
| `ignoreComments` | `true` |
| `ignoreProcessingInstructions` | `true` |
| `ignoreWhitespace` | `true` |
| `prettyPrinting` | `true` |
| `prettyIndent` | `2` |

`XML.setSettings()` with no argument, `null`, or `undefined` restores the default record.

## Further reading

- [SYNTAX.md](SYNTAX.md) — supported E5X forms and XPath 3.1 equivalents
- [DEVELOPMENT.md](DEVELOPMENT.md) — commands, the Dafny gate, E5X Fiddle (`fiddle/`), and CI
- [IMPLEMENTATION.md](IMPLEMENTATION.md) — clause record and scoreboard
- [TRACEABILITY.md](TRACEABILITY.md) — proof-first traceability policy
- [DESIGN.md](DESIGN.md) — which editions this tree targets, and why XML values are DOM nodes
