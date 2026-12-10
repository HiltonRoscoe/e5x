# E5X

E5X is ECMAScript for XML (ECMA-357) for current JavaScript: a DOM-backed `XML` runtime, plus an optional compiler for `*.e5x.js`. The XQuery annex is deferred.

You call the runtime from normal JavaScript. You add `@e5x/syntax` only when you want the E4X punctuation. You add the Babel plugin only when a Babel 7 pipeline should treat JSX-looking literals as XML. Node 22 or newer.

| You write | Install | What you get |
|---|---|---|
| `` xml`<order/>` `` in `.js` / `.mjs` | `@e5x/runtime` | No build step |
| `<order/>`, `order.@id`, `order..*` in `*.e5x.js` | `@e5x/syntax` | Node loader and Vite plugin. It depends on the runtime |
| `<order/>` inside Babel, file not named `*.e5x.js` | `@e5x/babel-plugin` and `@e5x/runtime` | JSX literals become `createElement`. Not `.@`, `..`, or `::` |

## Node, no compiler

```sh
npm install @e5x/runtime
```

```js
import { xml } from '@e5x/runtime/node';

const name = 'Tea';
const order = xml`<order id="1"><item>${name}</item></order>`;
console.log(order.child('0').toString()); // Tea
```

`@e5x/runtime/node` is the Node entry. It creates a document with `linkedom`. Browsers import `@e5x/runtime` and use the platform `DOMParser`. `order.item` and assignment go through the `XML` proxy. `order.@id` is not JavaScript.

`examples/node/tea.mjs` is this snippet.

## E4X punctuation

```sh
npm install @e5x/syntax
```

`app.e5x.js`:

```js
import '@e5x/runtime/node';

const name = 'Tea';
const order = <order id="1"><item>{name}</item></order>;
console.log(order.@*.toString());                  // 1
console.log(order..*.(localName == 'item').toString()); // Tea
```

```sh
node --import @e5x/syntax/register app.e5x.js
npx @e5x/syntax app.e5x.js
```

Import `@e5x/runtime/node` in Node. The transform injects `import { xml } from '@e5x/runtime'`, and that entry does not set up a DOM. The two entries share one runtime, so the side-effect import is enough. Skip it in the browser.

`order..item` throws. The name is outside the proved descendant query. Use `order..*` or `descendants(new QName(null, 'item'))`. Filters accept `localName`, `nodeKind`, `true`, and `false`. `for each` is a syntax error. Use `for...of`.

Vite:

```js
import { e5x } from '@e5x/syntax/vite';

export default { plugins: [e5x()] };
```

`examples/node/tea.e5x.js` is the short file. `examples/node/order.e5x.js` is the conformance sample.

## Babel, only if you already use Babel 7

The plugin parses JSX, then emits `createElement`. It will rewrite React components if you enable it for the whole project. Keep it on a different extension from `*.e5x.js`.

```sh
npm install @e5x/runtime
npm install --save-dev @e5x/babel-plugin
```

```js
// babel.config.js
module.exports = {
  overrides: [
    { test: /\.e5xml\.jsx?$/, plugins: ['@e5x/babel-plugin'] }
  ]
};
```

## In this repository

```sh
npm ci
npm test
npm run example:node
npm run example:order
npm run example:vite
```

Dafny is how the runtime is checked. It is not part of installing the packages. See `DEVELOPMENT.md`.

## For contributors

`DESIGN.md` is the normative-reference policy. `IMPLEMENTATION.md` is the current status. The overview, the Dafny checkpoint, and the Phase 4 scoreboard win where older notes disagree. `CONTRIBUTING.md` is the repo map.
