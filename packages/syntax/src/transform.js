/**
 * @e5x/syntax transform
 *
 * ECMA-357 2nd Edition (December 2005), references/ECMA-357_2nd_edition_december_2005.pdf.
 *
 * Parses `*.e5x.js` with Acorn (`parser.js`) and surgically lowers E4X syntax
 * spans onto the proved runtime with `MagicString`. Nothing else is rewritten.
 *
 *   §11.1.4 / §11.1.5   <order>…</order> and <>…</>  → xml / xmlList templates
 *   §11.1.1             base.@name / base.@* / base.@ns::name / base.@*::name
 *                       → attribute / attributes / attribute(new QName(...))
 *   §11.2.1             base.ns::name / base.*::name → child(new QName(...))
 *   §11.2.3             base..name / base..* / base..ns::name / base..*::name
 *                       → descendants("name" | "*" | new QName(...))
 *                       A plain name (including non-canonical numeric spellings
 *                       "1.0", "0x10", "1e2" per Convert.dfy#NonCanonicalNeverMatchesUint32)
 *                       resolves through the walked default namespace.
 *   §11.1.2             ns::local                    → new QName
 *                       A string literal is new QName(new Namespace(s), local)
 *                       (QualString, NamespaceFromUriString). A string, QName, or
 *                       Namespace variable is new QName(variable, local).
 *                       null::local is new QName(null, local) (QualNull).
 *                       new QName()::local, new QName("local")::local,
 *                       new QName(null, "x")::local, and new QName("*")::local
 *                       are new QName(new Namespace(qname), local).
 *                       *::local is new QName(null, local) (QualAnyName).
 *                       new QName(null)::local stays a syntax error; a bracket
 *                       operand that is not a string stays QualResidue.
 *   §11.2.4             base.(…)                     → filter(...) (FilterAccessorExpr)
 *                       Supports localName ==/!= "…", nodeKind ==/!= "…",
 *                       true, false, hasOwnProperty(…), !/&&/||, and child/@attr/
 *                       nested/qualified paths with string ==/!=, signed integer
 *                       ==/!=/</<=/>/>=, and length() comparisons. Any predicate
 *                       outside this verified DSL is a syntax error pointing at
 *                       filter and for...of.
 *   §11.6.3 / §11.4.1   lhs += <elem/> / <>…</>      → lhs = addXml(lhs, xml`…` / xmlList`…`)
 *                       Parentheses around the literal are unwrapped, matching
 *                       @e5x/babel-plugin. Non-XML right-hand sides, compound
 *                       expressions like `x += <a/> + <b/>`, and other compound
 *                       operators (`*=`, `-=`, …) stay ordinary JS. Side-effecting
 *                       member LHS expressions are evaluated once.
 *   §12.1               default xml namespace = "…"  → XML.setDefaultNamespace
 *                       A nested function that contains the statement pushes
 *                       a frame and pops it, so the outer uri returns.
 *   §12.3               for each (lhs in expr)
 *                       for each (lhs of expr)       → for (lhs of forEachValues(expr))
 *                       The sequence is Statements.dfy ForEach. An XML value
 *                       is that one node, an XMLList is its items, and any
 *                       other value throws TypeError. Children are not
 *                       enumerated. Break, continue, labels, and completion
 *                       records stay the host loop.
 *
 * A filter outside the verified DSL is a syntax error pointing at filter and
 * for...of. setName stays as written. new QName("local") stays as written; the
 * constructor walks the chain. The Babel plugin is not used here. Plain .js
 * activations the loader never sees do not get a frame.
 */
import MagicString from 'magic-string';
import { CLOSED_FILTER_ERR, QUAL_ERR, parseE5x } from './parser.js';

const IMPORT_ORDER = [
  'xml', 'xmlList', 'addXml', 'XML', 'QName', 'Namespace', 'forEachValues',
  'enterFunctionContainingDefault', 'popScopeFrame'
];

const SKIP_KEYS = new Set(['loc', 'range']);

function syntaxError(message, source, index) {
  const before = source.slice(0, index);
  const lines = before.split(/\r\n?|\n|\u2028|\u2029/);
  const line = lines.length;
  const column = lines[lines.length - 1].length;
  const err = new SyntaxError(`${message} (${line})`);
  err.line = line;
  err.loc = { line, column };
  err.index = index;
  err.pos = index;
  throw err;
}

function escapeTemplateStatic(text) {
  return text.replace(/\\/g, '\\\\').replace(/`/g, '\\`').replace(/\$\{/g, '\\${');
}

function isXmlLiteral(node) {
  return node && (node.type === 'XMLLiteral' || node.type === 'XMLListLiteral');
}

function isStringLiteralNode(node) {
  return node && node.type === 'Literal' && typeof node.value === 'string';
}

function isFunctionNode(node) {
  return node.type === 'FunctionDeclaration' ||
    node.type === 'FunctionExpression' ||
    node.type === 'ArrowFunctionExpression';
}

function isSideEffectFreeLhs(node) {
  if (!node) return false;
  if (node.type === 'Identifier' || node.type === 'ThisExpression' || node.type === 'Super') {
    return true;
  }
  if (node.type === 'MemberExpression') {
    if (!isSideEffectFreeLhs(node.object)) return false;
    if (!node.computed) return true;
    return node.property.type === 'Identifier' || node.property.type === 'Literal';
  }
  if (
    node.type === 'XMLDescendantExpression' ||
    node.type === 'XMLAttributeExpression' ||
    node.type === 'XMLChildQualifiedExpression' ||
    node.type === 'XMLFilterExpression'
  ) {
    return isSideEffectFreeLhs(node.object);
  }
  return false;
}

function findTokenOutsideComments(source, token, from, to) {
  let i = from;
  while (i < to) {
    const c = source.charCodeAt(i);
    if (c === 47 && source.charCodeAt(i + 1) === 47) { // '//'
      const nl = source.indexOf('\n', i + 2);
      if (nl < 0 || nl >= to) return -1;
      i = nl + 1;
      continue;
    }
    if (c === 47 && source.charCodeAt(i + 1) === 42) { // '/*'
      const end = source.indexOf('*/', i + 2);
      if (end < 0 || end >= to) return -1;
      i = end + 2;
      continue;
    }
    if (source.startsWith(token, i)) return i;
    i++;
  }
  return -1;
}

const FILTER_REL_OPS = new Set(['==', '!=', '<', '<=', '>', '>=']);
const RESERVED_FILTER_IDENTS = new Set([
  'localName', 'nodeKind', 'true', 'false', 'null', 'undefined', 'NaN', 'Infinity'
]);

function flipRelOp(op) {
  switch (op) {
    case '<': return '>';
    case '<=': return '>=';
    case '>': return '<';
    case '>=': return '<=';
    default: return op;
  }
}

function extractStringLiteral(node) {
  if (isStringLiteralNode(node)) return node.value;
  if (node && node.type === 'TemplateLiteral' && node.expressions.length === 0) {
    return node.quasis[0].value.cooked;
  }
  return null;
}

function extractIntLiteral(node) {
  if (!node) return null;
  if (node.type === 'Literal' && typeof node.value === 'number' && Number.isSafeInteger(node.value)) {
    return node.value;
  }
  if (
    node.type === 'UnaryExpression' &&
    (node.operator === '-' || node.operator === '+') &&
    node.argument &&
    node.argument.type === 'Literal' &&
    typeof node.argument.value === 'number' &&
    Number.isSafeInteger(node.argument.value)
  ) {
    const v = node.operator === '-' ? -node.argument.value : node.argument.value;
    return Number.isSafeInteger(v) ? (v === 0 ? 0 : v) : null;
  }
  return null;
}

function emitQualifiedParts(namespaceName, local, helpers) {
  const qn = helpers.use('QName');
  const nsExpr = namespaceName === null ? 'null' : namespaceName;
  return `new ${qn}(${nsExpr}, ${JSON.stringify(local)})`;
}

function emitQualifiedNode(node, source, errIndex, helpers) {
  const localLit = JSON.stringify(node.local);
  const qn = helpers.use('QName');
  if (node.namespace === null) {
    return `new ${qn}(null, ${localLit})`;
  }
  const mode = classifyQualNamespace(node.namespace, source, errIndex);
  const nsCode = source.slice(node.namespace.start, node.namespace.end);
  if (mode === 'namespace') {
    const nsCls = helpers.use('Namespace');
    return `new ${qn}(new ${nsCls}(${nsCode}), ${localLit})`;
  }
  return `new ${qn}(${nsCode}, ${localLit})`;
}

/**
 * Extract a FilterStep[] sequence from a filter path AST node (e.g. `item`,
 * `@id`, `a.b`, `a.@id`, `ns::price`, `@ns::id`, `a.ns::b`).
 * Returns `null` if the node is not a valid filter path.
 */
function extractFilterPath(node, source, errIndex, helpers) {
  if (!node) return null;
  if (node.type === 'Identifier') {
    if (RESERVED_FILTER_IDENTS.has(node.name)) return null;
    return [{ kind: 'child', expr: JSON.stringify(node.name), plainName: node.name }];
  }
  if (node.type === 'XMLWildcard') {
    return [{ kind: 'child', expr: '"*"', plainName: '*' }];
  }
  if (node.type === 'XMLAttributeIdentifier') {
    if (node.qualified) {
      return [{
        kind: 'attr',
        expr: emitQualifiedParts(node.qualified.namespace, node.qualified.local, helpers),
        plainAttr: null
      }];
    }
    return [{ kind: 'attr', expr: JSON.stringify(node.name), plainAttr: node.name }];
  }
  if (node.type === 'XMLQualifiedIdentifier') {
    return [{
      kind: 'child',
      expr: emitQualifiedNode(node, source, errIndex, helpers),
      plainName: null
    }];
  }
  if (node.type === 'MemberExpression' && !node.computed && node.property.type === 'Identifier') {
    const base = extractFilterPath(node.object, source, errIndex, helpers);
    if (!base) return null;
    return [...base, { kind: 'child', expr: JSON.stringify(node.property.name), plainName: node.property.name }];
  }
  if (node.type === 'XMLAttributeExpression') {
    const base = extractFilterPath(node.object, source, errIndex, helpers);
    if (!base) return null;
    if (node.qualified) {
      return [...base, {
        kind: 'attr',
        expr: emitQualifiedParts(node.qualified.namespace, node.qualified.local, helpers),
        plainAttr: null
      }];
    }
    return [...base, { kind: 'attr', expr: JSON.stringify(node.property), plainAttr: node.property }];
  }
  if (node.type === 'XMLChildQualifiedExpression') {
    const base = extractFilterPath(node.object, source, errIndex, helpers);
    if (!base) return null;
    return [...base, {
      kind: 'child',
      expr: emitQualifiedParts(node.namespace, node.local, helpers),
      plainName: null
    }];
  }
  return null;
}

function formatFilterPath(steps) {
  return `[${steps.map(s => `{ ${s.kind}: ${s.expr} }`).join(', ')}]`;
}

function extractLengthPath(node, source, errIndex, helpers) {
  if (!node || node.type !== 'CallExpression' || node.arguments.length !== 0) return null;
  if (node.callee.type === 'Identifier' && node.callee.name === 'length') {
    return [];
  }
  if (
    node.callee.type === 'MemberExpression' &&
    !node.callee.computed &&
    node.callee.property.type === 'Identifier' &&
    node.callee.property.name === 'length'
  ) {
    return extractFilterPath(node.callee.object, source, errIndex, helpers);
  }
  return null;
}

/**
 * §11.2.4 Validate and lower a filter predicate AST to its verified FilterExpr object
 * (refining dafny/Accessors.dfy#FilterAccessorExpr).
 */
function lowerFilterPredicate(pred, source, errIndex, helpers) {
  if (pred.type === 'Literal' && typeof pred.value === 'boolean') {
    return pred.value ? '{ true: true }' : '{ false: true }';
  }
  if (pred.type === 'UnaryExpression' && pred.operator === '!') {
    return `{ not: ${lowerFilterPredicate(pred.argument, source, errIndex, helpers)} }`;
  }
  if (pred.type === 'LogicalExpression' && (pred.operator === '&&' || pred.operator === '||')) {
    const key = pred.operator === '&&' ? 'and' : 'or';
    const left = lowerFilterPredicate(pred.left, source, errIndex, helpers);
    const right = lowerFilterPredicate(pred.right, source, errIndex, helpers);
    return `{ ${key}: [${left}, ${right}] }`;
  }
  if (
    pred.type === 'CallExpression' &&
    pred.callee.type === 'Identifier' &&
    pred.callee.name === 'hasOwnProperty' &&
    pred.arguments.length === 1
  ) {
    const arg = pred.arguments[0];
    const strVal = extractStringLiteral(arg);
    if (strVal !== null) return `{ hasOwn: ${JSON.stringify(strVal)} }`;
    const intVal = extractIntLiteral(arg);
    if (intVal !== null && intVal >= 0 && intVal < 4294967296) return `{ hasOwn: ${intVal} }`;
    if (arg.type === 'XMLQualifiedIdentifier') {
      return `{ hasOwn: ${emitQualifiedNode(arg, source, errIndex, helpers)} }`;
    }
    syntaxError(CLOSED_FILTER_ERR, source, errIndex);
  }
  if (pred.type === 'BinaryExpression' && FILTER_REL_OPS.has(pred.operator)) {
    let lhs = pred.left;
    let op = pred.operator;

    let rhsStr = extractStringLiteral(pred.right);
    let rhsInt = extractIntLiteral(pred.right);
    if (rhsStr === null && rhsInt === null) {
      const lhsStr = extractStringLiteral(lhs);
      const lhsInt = extractIntLiteral(lhs);
      if (lhsStr !== null || lhsInt !== null) {
        rhsStr = lhsStr;
        rhsInt = lhsInt;
        lhs = pred.right;
        op = flipRelOp(op);
      }
    }

    if (rhsStr !== null && (op === '==' || op === '!=')) {
      const lit = JSON.stringify(rhsStr);
      if (lhs.type === 'Identifier' && lhs.name === 'localName') {
        return op === '==' ? `{ localName: ${lit} }` : `{ not: { localName: ${lit} } }`;
      }
      if (lhs.type === 'Identifier' && lhs.name === 'nodeKind') {
        return op === '==' ? `{ kind: ${lit} }` : `{ not: { kind: ${lit} } }`;
      }
      const path = extractFilterPath(lhs, source, errIndex, helpers);
      if (path) {
        if (op === '==' && path.length === 1 && path[0].kind === 'child' && path[0].plainName !== null) {
          return `{ child: ${JSON.stringify(path[0].plainName)}, equals: ${lit} }`;
        }
        if (op === '==' && path.length === 1 && path[0].kind === 'attr' && path[0].plainAttr !== null) {
          return `{ attr: ${JSON.stringify(path[0].plainAttr)}, equals: ${lit} }`;
        }
        return `{ path: ${formatFilterPath(path)}, op: ${JSON.stringify(op)}, value: ${lit} }`;
      }
    }

    if (rhsInt !== null) {
      const lenPath = extractLengthPath(lhs, source, errIndex, helpers);
      if (lenPath !== null) {
        return `{ path: ${formatFilterPath(lenPath)}, lengthOp: ${JSON.stringify(op)}, value: ${rhsInt} }`;
      }
      const path = extractFilterPath(lhs, source, errIndex, helpers);
      if (path) {
        return `{ path: ${formatFilterPath(path)}, op: ${JSON.stringify(op)}, value: ${rhsInt} }`;
      }
    }
  }
  syntaxError(CLOSED_FILTER_ERR, source, errIndex);
}

/**
 * §11.1.2 Classify a QualifiedIdentifier's namespace expression.
 * Returns `'namespace'` when it must be wrapped in `new Namespace(...)`,
 * `'direct'` when passed straight to `new QName(ns, local)`.
 *
 * Proved shapes (dafny/Identifiers.dfy#QualifiedIdentifier):
 *   - `*::local` → QualAnyName (handled before this helper)
 *   - `null::local` → QualNull ('direct' → new QName(null, local))
 *   - `"uri"::local` → QualString ('namespace' → new QName(new Namespace(s), local))
 *   - `new QName(...)::local` (0 args, string, "*", or 2 args) → QualQName ('namespace')
 *   - `ns::local` (Namespace, QName, or string variable) → 'direct'
 */
function classifyQualNamespace(nsNode, source, errIndex) {
  if (nsNode.type === 'Literal' && nsNode.value === null) {
    return 'direct';
  }
  if (isStringLiteralNode(nsNode) || nsNode.type === 'TemplateLiteral' || nsNode.type === 'XMLQualifiedIdentifier') {
    return 'namespace';
  }
  if (nsNode.type === 'NewExpression' && nsNode.callee.type === 'Identifier' && nsNode.callee.name === 'QName') {
    const args = nsNode.arguments;
    if (args.length === 1) {
      const first = args[0];
      if (first.type === 'Literal' && first.value === null) {
        syntaxError(QUAL_ERR, source, errIndex);
      }
    }
    return 'namespace';
  }
  return 'direct';
}

function visitChildren(node, visit) {
  for (const key of Object.keys(node)) {
    if (SKIP_KEYS.has(key)) continue;
    const child = node[key];
    if (!child || typeof child !== 'object') continue;
    if (Array.isArray(child)) {
      for (const item of child) {
        if (item && typeof item.type === 'string') visit(item);
      }
    } else if (typeof child.type === 'string') {
      visit(child);
    }
  }
}

/**
 * Collect binding counts, existing `@e5x/runtime` named imports, and all
 * identifier names in the module so injected helpers never collide with or get
 * shadowed by user declarations.
 */
function createHelperResolver(ast) {
  const runtimeImports = new Map(); // exportedName -> localName
  const boundCounts = new Map();    // identName -> count of binding sites
  const allIdents = new Set();

  function addBinding(name) {
    boundCounts.set(name, (boundCounts.get(name) || 0) + 1);
    allIdents.add(name);
  }

  function recordPattern(pat) {
    if (!pat) return;
    switch (pat.type) {
      case 'Identifier':
        addBinding(pat.name);
        return;
      case 'RestElement':
        recordPattern(pat.argument);
        return;
      case 'AssignmentPattern':
        recordPattern(pat.left);
        scanNode(pat.right);
        return;
      case 'ArrayPattern':
        for (const el of pat.elements) recordPattern(el);
        return;
      case 'ObjectPattern':
        for (const prop of pat.properties) {
          if (prop.type === 'RestElement') recordPattern(prop.argument);
          else {
            if (prop.computed) scanNode(prop.key);
            recordPattern(prop.value);
          }
        }
        return;
    }
  }

  function scanNode(node) {
    if (!node || typeof node.type !== 'string') return;
    switch (node.type) {
      case 'Identifier':
        allIdents.add(node.name);
        return;
      case 'ImportDeclaration': {
        const isRuntime = node.source && node.source.value === '@e5x/runtime';
        for (const spec of node.specifiers) {
          if (spec.local && spec.local.type === 'Identifier') {
            addBinding(spec.local.name);
          }
          if (isRuntime && spec.type === 'ImportSpecifier') {
            const imported = spec.imported.type === 'Identifier' ? spec.imported.name : spec.imported.value;
            if (!runtimeImports.has(imported)) {
              runtimeImports.set(imported, spec.local.name);
            }
          }
        }
        return;
      }
      case 'VariableDeclarator':
        recordPattern(node.id);
        scanNode(node.init);
        return;
      case 'FunctionDeclaration':
      case 'FunctionExpression':
        if (node.id) addBinding(node.id.name);
        for (const p of node.params) recordPattern(p);
        scanNode(node.body);
        return;
      case 'ArrowFunctionExpression':
        for (const p of node.params) recordPattern(p);
        scanNode(node.body);
        return;
      case 'ClassDeclaration':
      case 'ClassExpression':
        if (node.id) addBinding(node.id.name);
        if (node.superClass) scanNode(node.superClass);
        scanNode(node.body);
        return;
      case 'CatchClause':
        if (node.param) recordPattern(node.param);
        scanNode(node.body);
        return;
      case 'XMLLiteral':
      case 'XMLListLiteral':
        for (const part of node.parts) {
          if (part.type === 'hole') scanNode(part.expression);
        }
        return;
      case 'XMLChildQualifiedExpression':
        if (typeof node.namespace === 'string') allIdents.add(node.namespace);
        scanNode(node.object);
        return;
      case 'XMLDescendantExpression':
      case 'XMLAttributeExpression':
        if (node.qualified && typeof node.qualified.namespace === 'string') {
          allIdents.add(node.qualified.namespace);
        }
        scanNode(node.object);
        return;
      case 'XMLAttributeIdentifier':
        if (node.qualified && typeof node.qualified.namespace === 'string') {
          allIdents.add(node.qualified.namespace);
        }
        return;
      default:
        visitChildren(node, scanNode);
    }
  }

  scanNode(ast);

  const resolved = new Map(); // exportedName -> localName to emit
  const needed = new Map();   // exportedName -> localName to import

  function allocAlias(name) {
    let candidate = `_e5x_${name}`;
    let n = 1;
    while (allIdents.has(candidate)) {
      candidate = `_e5x_${name}${n++}`;
    }
    allIdents.add(candidate);
    return candidate;
  }

  return {
    needed,
    use(name) {
      if (resolved.has(name)) return resolved.get(name);
      // Reuse an existing `@e5x/runtime` import if nothing else in the module shadows it.
      if (runtimeImports.has(name)) {
        const local = runtimeImports.get(name);
        if (boundCounts.get(local) === 1) {
          resolved.set(name, local);
          return local;
        }
      }
      // Use the canonical helper name when no user binding declares/shadows it.
      if (!boundCounts.has(name)) {
        resolved.set(name, name);
        needed.set(name, name);
        return name;
      }
      // Otherwise allocate a hygienic alias so user bindings stay intact.
      const alias = allocAlias(name);
      resolved.set(name, alias);
      needed.set(name, alias);
      return alias;
    }
  };
}

function formatSpecifier(exported, local) {
  return exported === local ? exported : `${exported} as ${local}`;
}

function injectImports(ast, ms, source, needed) {
  const specs = IMPORT_ORDER
    .filter((name) => needed.has(name))
    .map((name) => formatSpecifier(name, needed.get(name)));
  if (specs.length === 0) return;

  for (const stmt of ast.body) {
    if (stmt.type !== 'ImportDeclaration' || stmt.source.value !== '@e5x/runtime') continue;
    const namedSpecs = stmt.specifiers.filter((s) => s.type === 'ImportSpecifier');
    if (namedSpecs.length > 0) {
      const lastSpec = namedSpecs[namedSpecs.length - 1];
      ms.appendLeft(lastSpec.end, `, ${specs.join(', ')}`);
      return;
    }
    const openPos = findTokenOutsideComments(source, '{', stmt.start, stmt.source.start);
    if (openPos >= 0) {
      const closePos = findTokenOutsideComments(source, '}', openPos + 1, stmt.source.start);
      if (closePos > openPos) {
        ms.overwrite(openPos, closePos + 1, `{ ${specs.join(', ')} }`);
        return;
      }
    }
  }

  const line = `import { ${specs.join(', ')} } from '@e5x/runtime';\n`;
  let insertAt = 0;
  if (source.charCodeAt(0) === 0xfeff) insertAt = 1; // preserve UTF-8 BOM
  if (source.startsWith('#!', insertAt)) {
    const nl = source.indexOf('\n', insertAt);
    if (nl < 0) {
      ms.append('\n' + line);
    } else {
      ms.appendLeft(nl + 1, line);
    }
    return;
  }
  if (insertAt === 0) {
    ms.prepend(line);
  } else {
    ms.appendLeft(insertAt, line);
  }
}

/**
 * Core transform returning the `MagicString` instance so `transform()` can skip
 * source-map encoding when only transformed code is requested.
 */
function runTransform(source) {
  const ast = parseE5x(source);
  const ms = new MagicString(source);
  const helpers = createHelperResolver(ast);
  const fnStack = [];

  function visit(node) {
    if (!node || typeof node.type !== 'string') return;

    if (isFunctionNode(node) || node.type === 'StaticBlock') {
      const frame = { hasDirectDefault: false };
      fnStack.push(frame);
      if (node.params) {
        for (const p of node.params) visit(p);
      }
      if (node.type === 'StaticBlock') {
        for (const stmt of node.body) visit(stmt);
      } else if (node.body) {
        visit(node.body);
      }
      fnStack.pop();

      if (frame.hasDirectDefault) {
        const enterFn = helpers.use('enterFunctionContainingDefault');
        const popFn = helpers.use('popScopeFrame');
        if (node.type === 'StaticBlock') {
          const openBrace = findTokenOutsideComments(source, '{', node.start, node.end);
          if (openBrace >= 0) {
            ms.appendRight(openBrace + 1, ` ${enterFn}(); try {`);
            ms.prependLeft(node.end - 1, `} finally { ${popFn}(); } `);
          }
        } else if (node.body && node.body.type === 'BlockStatement') {
          ms.appendRight(node.body.start + 1, ` ${enterFn}(); try {`);
          ms.prependLeft(node.body.end - 1, `} finally { ${popFn}(); } `);
        }
      }
      return;
    }

    switch (node.type) {
      case 'XMLLiteral':
      case 'XMLListLiteral': {
        const tag = helpers.use(node.type === 'XMLListLiteral' ? 'xmlList' : 'xml');
        ms.appendRight(node.start, tag + '`');
        ms.prependLeft(node.end, '`');
        for (const part of node.parts) {
          if (part.type === 'static') {
            const raw = source.slice(part.start, part.end);
            if (/[\\`]|\$\{/.test(raw)) {
              ms.overwrite(part.start, part.end, escapeTemplateStatic(raw), { contentOnly: true });
            }
          } else {
            ms.overwrite(part.start, part.start + 1, '${', { contentOnly: true });
            visit(part.expression);
          }
        }
        return;
      }

      case 'XMLAttributeExpression': {
        visit(node.object);
        let call;
        if (node.qualified) {
          call = `.attribute(${emitQualifiedParts(node.qualified.namespace, node.qualified.local, helpers)})`;
        } else {
          call = node.property === '*'
            ? '.attributes()'
            : `.attribute(${JSON.stringify(node.property)})`;
        }
        ms.overwrite(node.operatorStart, node.end, call, { contentOnly: true });
        return;
      }

      case 'XMLDescendantExpression': {
        visit(node.object);
        const call = node.qualified
          ? `.descendants(${emitQualifiedParts(node.qualified.namespace, node.qualified.local, helpers)})`
          : `.descendants(${JSON.stringify(node.property)})`;
        ms.overwrite(node.operatorStart, node.end, call, { contentOnly: true });
        return;
      }

      case 'XMLChildQualifiedExpression': {
        visit(node.object);
        const call = `.child(${emitQualifiedParts(node.namespace, node.local, helpers)})`;
        ms.overwrite(node.operatorStart, node.end, call, { contentOnly: true });
        return;
      }

      case 'XMLFilterExpression': {
        visit(node.object);
        const lowered = lowerFilterPredicate(node.predicate, source, node.operatorStart, helpers);
        ms.overwrite(node.operatorStart, node.end, `.filter(${lowered})`, { contentOnly: true });
        return;
      }

      case 'XMLQualifiedIdentifier': {
        const localLit = JSON.stringify(node.local);
        if (node.namespace === null) {
          const qn = helpers.use('QName');
          ms.overwrite(node.start, node.end, `new ${qn}(null, ${localLit})`, { contentOnly: true });
          return;
        }
        const mode = classifyQualNamespace(node.namespace, source, node.operatorStart);
        const qn = helpers.use('QName');
        const open = mode === 'namespace'
          ? `new ${qn}(new ${helpers.use('Namespace')}(`
          : `new ${qn}(`;
        const close = mode === 'namespace' ? `), ${localLit})` : `, ${localLit})`;
        let opStart = node.operatorStart;
        while (opStart > node.namespace.end && /[ \t]/.test(source[opStart - 1])) opStart--;
        ms.appendRight(node.start, open);
        visit(node.namespace);
        ms.overwrite(opStart, node.end, close, { contentOnly: true });
        return;
      }

      case 'DefaultXMLNamespaceStatement': {
        if (fnStack.length > 0) {
          fnStack[fnStack.length - 1].hasDirectDefault = true;
        }
        const xmlCls = helpers.use('XML');
        let argStart = typeof node.eqEnd === 'number' ? node.eqEnd : node.expression.start;
        while (argStart < node.expression.start && /[ \t]/.test(source[argStart])) argStart++;
        const argEnd = typeof node.exprEnd === 'number' ? node.exprEnd : node.expression.end;
        ms.overwrite(node.start, argStart, `${xmlCls}.setDefaultNamespace(`, { contentOnly: true });
        ms.prependLeft(argEnd, ')');
        visit(node.expression);
        return;
      }

      case 'ForEachStatement': {
        const fe = helpers.use('forEachValues');
        ms.overwrite(node.forEnd, node.parenStart, ' ', { contentOnly: true });
        if (node.separator !== 'of') {
          ms.overwrite(node.separatorStart, node.separatorEnd, 'of', { contentOnly: true });
        }
        const wrapSeq = node.right.type === 'SequenceExpression';
        ms.appendRight(node.right.start, wrapSeq ? `${fe}((` : `${fe}(`);
        ms.prependLeft(node.right.end, wrapSeq ? '))' : ')');
        visit(node.left);
        visit(node.right);
        visit(node.body);
        return;
      }

      case 'AssignmentExpression': {
        if (node.operator === '+=' && isXmlLiteral(node.right)) {
          const addFn = helpers.use('addXml');
          if (node.left.type === 'MemberExpression' && !isSideEffectFreeLhs(node.left)) {
            visit(node.left.object);
            if (node.left.computed) visit(node.left.property);
            if (node.left.computed) {
              const lbrackIdx = findTokenOutsideComments(source, '[', node.left.object.end, node.left.property.start);
              const rbrackIdx = source.lastIndexOf(']', node.left.end - 1);
              const prefix = `(($o, $k, $v) => ($o[$k] = ${addFn}($o[$k], $v)))(`;
              if (node.start < node.left.start) {
                ms.overwrite(node.start, node.left.start, prefix, { contentOnly: true });
              } else {
                ms.appendRight(node.left.start, prefix);
              }
              ms.overwrite(lbrackIdx, lbrackIdx + 1, ', ', { contentOnly: true });
              ms.overwrite(rbrackIdx, node.right.start, ', ', { contentOnly: true });
            } else {
              const prop = node.left.property.type === 'PrivateIdentifier'
                ? '#' + node.left.property.name
                : node.left.property.name;
              const dotIdx = findTokenOutsideComments(source, '.', node.left.object.end, node.left.property.start);
              const prefix = `(($o, $v) => ($o.${prop} = ${addFn}($o.${prop}, $v)))(`;
              if (node.start < node.left.start) {
                ms.overwrite(node.start, node.left.start, prefix, { contentOnly: true });
              } else {
                ms.appendRight(node.left.start, prefix);
              }
              ms.overwrite(dotIdx, node.right.start, ', ', { contentOnly: true });
            }
            if (node.right.end < node.end) {
              ms.overwrite(node.right.end, node.end, ')', { contentOnly: true });
            } else {
              ms.prependLeft(node.end, ')');
            }
            visit(node.right);
            return;
          }
          visit(node.left);
          const lhsCode = ms.slice(node.left.start, node.left.end);
          const opIdx = findTokenOutsideComments(source, '+=', node.left.end, node.right.start);
          const gap = opIdx >= 0 ? source.slice(node.left.end, opIdx) : ' ';
          ms.overwrite(node.left.end, node.right.start, `${gap}= ${addFn}(${lhsCode}, `, { contentOnly: true });
          if (node.right.end < node.end) {
            // Unwrap outer parentheses around the XML literal, e.g. `x += ((<a/>))`
            ms.overwrite(node.right.end, node.end, ')', { contentOnly: true });
          } else {
            ms.prependLeft(node.end, ')');
          }
          visit(node.right);
          return;
        }
        visit(node.left);
        visit(node.right);
        return;
      }

      default:
        visitChildren(node, visit);
    }
  }

  visit(ast);
  injectImports(ast, ms, source, helpers.needed);
  return ms;
}

/**
 * Transform an E5X module and return `{ code, map }`.
 * @param {string} source
 * @param {string} [filename]
 * @returns {{ code: string, map: import('magic-string').SourceMap }}
 */
export function transformWithMap(source, filename = 'e5x') {
  const ms = runTransform(source);
  return {
    code: ms.toString(),
    map: ms.generateMap({ source: filename, hires: true })
  };
}

/**
 * Transform an E5X module to standard ES2025 JavaScript.
 * @param {string} source
 * @param {string} [filename]
 * @returns {string}
 */
export function transform(source, filename = 'e5x') {
  void filename;
  return runTransform(source).toString();
}
