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

`order..item` is emitted as `descendants("item")`, and qualified accessors (`order.ns::item`, `order.*::item`, `order.@ns::id`, `order..ns::item`) lower to `.child(new QName(...))`, `.attribute(new QName(...))`, and `.descendants(new QName(...))`. `null::local`, `new QName()::local`, and `new QName("local")::local` lower to `new QName(...)`. With the initial uri `""`, unnamespaced elements (whose uri is `""` per §10.3.2.1) match directly. After `default xml namespace = "urn:order"`, the same form matches elements in `"urn:order"`. `new QName("local")` is left as written, and the constructor uses that walk.

Filters support the verified compositional `FilterExpr` DSL: `localName`, `nodeKind`, `true`, `false`, `hasOwnProperty(...)`, `!`/`&&`/`||`, and child/`@attr`/nested/qualified paths with string `==`/`!=`, signed integer `==`/`!=`/`<`/`<=`/`>`/`>=`, and `length()` comparisons. Any predicate outside this verified DSL is a syntax error that points at `filter` and `for...of`. `lhs += <item/>` and `lhs += <>…</>` lower to `lhs = addXml(lhs, ...)` (§11.6.3 / §11.4.1 step 5); non-XML right-hand sides stay ordinary JavaScript `+=`. `for each (lhs in expr)` and `for each (lhs of expr)` become `for (lhs of forEachValues(expr))`. `break`, `continue`, labels, and completion records in that body stay the host loop. `setName` is left as written and runs as `XML.prototype.setName`. A prefix is not stored.

`transform(source, filename)` is exported from `@e5x/syntax` for other bundlers. Call it on files that end in `.e5x.js`.

Do not also run `@e5x/babel-plugin` on `*.e5x.js`. This package owns that extension.
