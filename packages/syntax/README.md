# @e5x/syntax

Lowers `*.e5x.js` onto [`@e5x/runtime`](https://www.npmjs.com/package/@e5x/runtime). One transform, two hosts: a Node loader and a Vite plugin. Ordinary `.js` files are left alone.

```sh
npm install @e5x/syntax
```

That installs `@e5x/runtime` as well.

`app.e5x.js`:

```js
import '@e5x/runtime/node';

const name = 'Tea';
const order = <order id="1"><item>{name}</item></order>;
console.log(order.@*.toString());
console.log(order..*.(localName == 'item').toString());
```

The side-effect import matters in Node. The transform injects `import { xml } from '@e5x/runtime'`, which does not set up a DOM. Importing `@e5x/runtime/node` does, and both entries share one runtime. Browsers can skip that import.

```sh
node --import @e5x/syntax/register app.e5x.js
npx @e5x/syntax app.e5x.js
```

Vite:

```js
import { e5x } from '@e5x/syntax/vite';

export default { plugins: [e5x()] };
```

`order..item` is emitted as `descendants("item")` and throws. Use `order..*` or `descendants(new QName(null, 'item'))`. Filters are only `localName`, `nodeKind`, `true`, and `false`. Anything else, including `for each`, is a syntax error that points at `filter` and `for...of`.

`transform(source, filename)` is exported from `@e5x/syntax` for other bundlers. Call it on files that end in `.e5x.js`.

Do not also run `@e5x/babel-plugin` on `*.e5x.js`. This package owns that extension.
