/**
 * @e5x/babel-plugin
 *
 * Transforms E4X XML literals (parsed as JSX) into calls to @e5x/runtime:
 *
 *   <person id={id}><name>{name}</name></person>
 *   →
 *   createElement('person', { id }, createElement('name', null, name))
 *
 * Key differences from the old simple4x approach:
 *   - Builds an AST node tree directly (no XML string serialization at runtime)
 *   - Runtime calls are composable: dynamic children, spread attrs, fragments all work naturally
 *   - Compatible with both Babel 7 (^7.23.0) and Babel 8 (^8.0.0)
 *
 * Runtime API surface expected from @e5x/runtime:
 *   createElement(tag: string, attrs: object|null, ...children: any[]): XML
 *   createList(...items: any[]): XMLList
 */

'use strict';

const { declare } = require('@babel/helper-plugin-utils');
const { addNamed } = require('@babel/helper-module-imports');
const { parseExpression } = require('@babel/parser');

// Load @babel/plugin-syntax-jsx — may differ between Babel 7 and 8
let syntaxJsx;
try {
  const m = require('@babel/plugin-syntax-jsx');
  syntaxJsx = m.default || m;
} catch {
  syntaxJsx = null; // Babel 8 may bundle JSX syntax differently
}

const RUNTIME_PACKAGE = '@e5x/runtime';

/** Per-file state key holding the injected runtime identifier references. */
const RUNTIME_STATE_KEY = '__e5xRt';

// =============================================================================
// Plugin declaration
// =============================================================================

module.exports = declare(function e5xPlugin(api, options) {
  api.assertVersion('^7.23.0 || ^8.0.0-0');

  const t = api.types;
  const runtimePkg = (options && options.runtime) || RUNTIME_PACKAGE;

  return {
    name: 'e5x-transform',

    // Inherit JSX syntax support (makes E4X literals parseable)
    ...(syntaxJsx ? { inherits: syntaxJsx } : {}),

    visitor: {
      /**
       * On program enter: scan for any JSX and inject the runtime import once.
       * We do this here so the import lands at the top and all JSXElement.exit
       * visitors can find the runtime identifiers in state.
       */
      Program: {
        enter(path, state) {
          const scan = scanForJsx(path);
          if (!scan.hasJsx) return;
          state[RUNTIME_STATE_KEY] = injectRuntime(path, t, runtimePkg, scan.hasFragment);
        }
      },

      /**
       * Bottom-up: by the time we visit a JSXElement in exit phase,
       * all its JSXElement children have already been replaced with
       * createElement() calls, so we can safely build the parent call.
       *
       * We skip elements that are direct children of another JSX node
       * (they are handled recursively inside buildElementCall).
       */
      JSXElement: {
        exit(path, state) {
          if (isDirectJsxChild(path, t)) return;
          const rt = state[RUNTIME_STATE_KEY];
          replaceAtPath(path, buildElementCall(path.node, t, rt), t);
        }
      },

      JSXFragment: {
        exit(path, state) {
          if (isDirectJsxChild(path, t)) return;
          const rt = state[RUNTIME_STATE_KEY];
          replaceAtPath(path, buildFragmentCall(path.node, t, rt), t);
        }
      }
    }
  };
});

// =============================================================================
// Runtime injection
// =============================================================================

/**
 * Inject `import { createElement [, createList] } from runtimePkg` (ESM)
 * or `var { createElement: _e5xEl [, createList: _e5xList] } = require(runtimePkg)` (CJS).
 *
 * Returns { createElement: Identifier, createList: Identifier | null }.
 */
function injectRuntime(programPath, t, runtimePkg, needsCreateList) {
  if (programPath.node.sourceType === 'module') {
    return injectEsmImports(programPath, t, runtimePkg, needsCreateList);
  }
  return injectCjsRequire(programPath, t, runtimePkg, needsCreateList);
}

function injectEsmImports(programPath, t, runtimePkg, needsCreateList) {
  // Don't duplicate if the user already imported from the runtime
  for (const node of programPath.node.body) {
    if (!t.isImportDeclaration(node) || node.source.value !== runtimePkg) continue;
    let elId = null, listId = null;
    for (const spec of node.specifiers) {
      if (!t.isImportSpecifier(spec)) continue;
      const name = t.isIdentifier(spec.imported)
        ? spec.imported.name
        : spec.imported.value; // StringLiteral imported name (Babel 7.12+)
      if (name === 'createElement') elId = t.identifier(spec.local.name);
      if (name === 'createList')    listId = t.identifier(spec.local.name);
    }
    if (elId) return { createElement: elId, createList: listId };
  }

  // addNamed inserts `import { createElement as _e5xEl } from runtimePkg`
  const elId   = addNamed(programPath, 'createElement', runtimePkg, { nameHint: '_e5xEl' });
  const listId = needsCreateList
    ? addNamed(programPath, 'createList', runtimePkg, { nameHint: '_e5xList' })
    : null;

  return { createElement: elId, createList: listId };
}

function injectCjsRequire(programPath, t, runtimePkg, needsCreateList) {
  // var { createElement: _e5xEl [, createList: _e5xList] } = require('@e5x/runtime');
  const scope = programPath.scope;
  const elId   = scope.generateUidIdentifier('e5xEl');
  const listId = needsCreateList ? scope.generateUidIdentifier('e5xList') : null;

  const props = [
    t.objectProperty(
      t.identifier('createElement'),
      t.cloneNode(elId),
      false,
      true /* shorthand=false, computed=false — but id !== key so shorthand=false */
    )
  ];
  if (listId) {
    props.push(
      t.objectProperty(t.identifier('createList'), t.cloneNode(listId), false, true)
    );
  }

  // ObjectPattern for destructuring: { createElement: _e5xEl, ... }
  const pattern = t.objectPattern(
    [
      t.objectProperty(t.identifier('createElement'), t.cloneNode(elId), false, false),
      ...(listId ? [t.objectProperty(t.identifier('createList'), t.cloneNode(listId), false, false)] : [])
    ]
  );

  programPath.unshiftContainer('body', [
    t.variableDeclaration('var', [
      t.variableDeclarator(
        pattern,
        t.callExpression(t.identifier('require'), [t.stringLiteral(runtimePkg)])
      )
    ])
  ]);

  return { createElement: elId, createList: listId };
}

// =============================================================================
// JSX → createElement tree builder
// =============================================================================

/**
 * <tag attr={v}>children</tag>
 * → createElement('tag', { attr: v }, ...children)
 */
function buildElementCall(node, t, rt) {
  const tagName  = getTagName(node.openingElement.name, t);
  const attrs    = buildAttrs(node.openingElement.attributes || [], t);
  const children = buildChildren(node.children || [], t, rt);

  return t.callExpression(t.cloneNode(rt.createElement), [
    t.stringLiteral(tagName),
    attrs,
    ...children
  ]);
}

/**
 * <>{...}</>
 * → createList(...children)   if createList is available
 * → [child1, child2, ...]     fallback (array literal)
 */
function buildFragmentCall(node, t, rt) {
  const children = buildChildren(node.children || [], t, rt);
  if (rt.createList) {
    return t.callExpression(t.cloneNode(rt.createList), children);
  }
  // Fallback: plain array — runtime should coerce it to XMLList
  return t.arrayExpression(children);
}

// =============================================================================
// Attributes
// =============================================================================

/**
 * Returns null (for no attrs) or an ObjectExpression like { id: v, class: 'x', ...rest }.
 */
function buildAttrs(attributes, t) {
  if (!attributes.length) return t.nullLiteral();

  const properties = [];
  for (const attr of attributes) {
    if (t.isJSXSpreadAttribute(attr)) {
      // {...obj} → spread element in object
      properties.push(t.spreadElement(t.cloneNode(attr.argument)));
      continue;
    }
    const key   = t.stringLiteral(getAttrName(attr.name, t));
    const value = buildAttrValue(attr.value, t);
    properties.push(t.objectProperty(key, value));
  }
  return t.objectExpression(properties);
}

function buildAttrValue(valueNode, t) {
  // No value → boolean true: <input required/>
  if (!valueNode) return t.booleanLiteral(true);

  // Plain string — but check for E4X-style {expr} interpolation inside the string
  // (e.g. <item type="{item.t}"/> used in the old E4X style attribute interpolation)
  if (t.isStringLiteral(valueNode)) {
    return tryParseInterpolatedString(valueNode.value) ?? valueNode;
  }

  // {expr} → use the expression directly
  if (t.isJSXExpressionContainer(valueNode)) {
    return t.isJSXEmptyExpression(valueNode.expression)
      ? t.stringLiteral('')
      : t.cloneNode(valueNode.expression);
  }

  return valueNode;
}

/**
 * Handle legacy E4X-style string-interpolated attributes:
 *   type="{item.type}"  →  parses to `item.type` expression
 * Returns null if the string is not in `{expr}` form.
 */
function tryParseInterpolatedString(value) {
  const match = /^\{([\s\S]+)\}$/.exec(value || '');
  if (!match) return null;
  try {
    return parseExpression(match[1], { plugins: ['jsx'] });
  } catch {
    return null;
  }
}

// =============================================================================
// Children
// =============================================================================

function buildChildren(children, t, rt) {
  const result = [];
  for (const child of children) {
    if (t.isJSXText(child)) {
      const text = normalizeJsxText(child.value);
      if (text) result.push(t.stringLiteral(text));
      continue;
    }
    if (t.isJSXExpressionContainer(child)) {
      if (!t.isJSXEmptyExpression(child.expression)) {
        result.push(t.cloneNode(child.expression));
      }
      continue;
    }
    if (t.isJSXSpreadChild(child)) {
      // {...items} inside JSX children — spread the array into the children list
      result.push(t.spreadElement(t.cloneNode(child.expression)));
      continue;
    }
    if (t.isJSXElement(child)) {
      result.push(buildElementCall(child, t, rt));
      continue;
    }
    if (t.isJSXFragment(child)) {
      result.push(buildFragmentCall(child, t, rt));
    }
  }
  return result;
}

// =============================================================================
// Path replacement
// =============================================================================

/**
 * Replace the JSX path with the transformed expression, preserving the
 * declaration kind and handling E4X append-child patterns.
 */
function replaceAtPath(path, expression, t) {
  const parent = path.parentPath;
  if (!parent) {
    path.replaceWith(expression);
    return;
  }

  // ── const/let/var html = <html/> ──────────────────────────────────────────
  // The VariableDeclarator wraps the JSX. We replace the entire declaration
  // to preserve the `const`/`let`/`var` kind (Babel loses it otherwise).
  if (t.isVariableDeclarator(parent.node)) {
    const declarationPath = parent.parentPath;
    declarationPath.replaceWith(
      t.variableDeclaration(declarationPath.node.kind || 'var', [
        t.variableDeclarator(t.cloneNode(parent.node.id), expression)
      ])
    );
    return;
  }

  // ── x += <item/> ──────────────────────────────────────────────────────────
  // E4X append semantics: mutate the left-hand XMLList by appending the new node.
  // → x = x.appendChild(createElement('item', null))
  if (t.isAssignmentExpression(parent.node) && parent.node.operator === '+=') {
    parent.replaceWith(
      t.assignmentExpression(
        '=',
        t.cloneNode(parent.node.left),
        t.callExpression(
          t.memberExpression(t.cloneNode(parent.node.left), t.identifier('appendChild')),
          [expression]
        )
      )
    );
    return;
  }

  // ── x = x + <item/> ───────────────────────────────────────────────────────
  // The BinaryExpression `x + <item/>` signals E4X append.
  // → x.appendChild(createElement('item', null))
  // The parent AssignmentExpression `x = ...` then becomes `x = x.appendChild(...)`.
  if (t.isBinaryExpression(parent.node) && parent.node.operator === '+') {
    parent.replaceWith(
      t.callExpression(
        t.memberExpression(t.cloneNode(parent.node.left), t.identifier('appendChild')),
        [expression]
      )
    );
    return;
  }

  path.replaceWith(expression);
}

// =============================================================================
// Name helpers
// =============================================================================

function getTagName(nameNode, t) {
  if (t.isJSXIdentifier(nameNode))      return nameNode.name;
  if (t.isJSXMemberExpression(nameNode)) {
    return getTagName(nameNode.object, t) + '.' + getTagName(nameNode.property, t);
  }
  if (t.isJSXNamespacedName(nameNode)) {
    // svg:circle → 'svg:circle'
    return getTagName(nameNode.namespace, t) + ':' + getTagName(nameNode.name, t);
  }
  return '';
}

function getAttrName(nameNode, t) {
  if (t.isJSXIdentifier(nameNode))     return nameNode.name;
  if (t.isJSXNamespacedName(nameNode)) {
    return getTagName(nameNode.namespace, t) + ':' + getTagName(nameNode.name, t);
  }
  return '';
}

// =============================================================================
// JSX text normalization
// =============================================================================

/**
 * Remove leading/trailing whitespace runs that are purely JSX indentation
 * (newline followed by spaces). Mimics how JSX itself drops insignificant whitespace.
 *
 * "  \n  hello  \n  " → "hello"
 * "  hello world  "  → "hello world"   (inline, preserve interior space)
 */
function normalizeJsxText(raw) {
  // Drop leading and trailing newline+whitespace blocks
  const result = raw.replace(/^[\r\n][ \t]*/gm, '').replace(/[ \t]*[\r\n]$/gm, '');
  // If what remains is purely whitespace (indent-only line), drop it
  return result.trim() ? result : '';
}

// =============================================================================
// Pre-scan utilities
// =============================================================================

function scanForJsx(programPath) {
  let hasJsx = false, hasFragment = false;
  programPath.traverse({
    JSXElement(innerPath)  { hasJsx = true;                         innerPath.skip(); },
    JSXFragment(innerPath) { hasJsx = true; hasFragment = true;     innerPath.skip(); }
  });
  return { hasJsx, hasFragment };
}

/**
 * Returns true when the path is a direct child of a JSXElement or JSXFragment.
 * In that case, the parent's buildElementCall / buildFragmentCall will handle it.
 */
function isDirectJsxChild(path, t) {
  if (!path.parentPath) return false;
  const pn = path.parentPath.node;
  return t.isJSXElement(pn) || t.isJSXFragment(pn);
}
