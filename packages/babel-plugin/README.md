# @e5x/babel-plugin

Babel 7 plugin. It turns JSX-shaped XML literals into `createElement`, `createList`, and `addXml` calls from [`@e5x/runtime`](https://www.npmjs.com/package/@e5x/runtime).

It does not parse E4X. `.@`, `..`, `::`, filtering predicates, and `default xml namespace` need [`@e5x/syntax`](https://www.npmjs.com/package/@e5x/syntax) and a `*.e5x.js` file.

```sh
npm install @e5x/runtime
npm install --save-dev @e5x/babel-plugin
```

Put the plugin on its own filename. A root `plugins` entry rewrites every JSX element in the program, including React components.

```js
// babel.config.js
module.exports = {
  overrides: [
    { test: /\.e5xml\.jsx?$/, plugins: ['@e5x/babel-plugin'] }
  ]
};
```

In Node, import `@e5x/runtime/node` before the first literal so `createElement` has a document. The plugin's output imports `@e5x/runtime`, which does not do that itself.

```js
import '@e5x/runtime/node';

const name = 'Tea';
const order = <order id="1"><item>{name}</item></order>;
```

Requires `@babel/core` `^7.23.0` and Node 22 or newer.
