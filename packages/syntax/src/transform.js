/**
 * @e5x/syntax transform
 *
 * ECMA-357 2nd Edition (December 2005), references/ECMA-357_2nd_edition_december_2005.pdf.
 *
 * Parses `*.e5x.js` with Acorn (`parser.js`) and surgically lowers E4X syntax
 * spans onto the proved runtime with `MagicString`. Nothing else is rewritten.
 *
 *   §11.1.4 / §11.1.5   <order>…</order> and <>…</>  → xml / xmlList templates
 *   §11.1.1             base.@name / base.@*         → attribute / attributes
 *   §11.2.3             base..name / base..*         → descendants("name") / descendants("*")
 *                       A plain name is a proved ToXMLNameString argument.
 *                       The runtime resolves it through the walked uri.
 *                       "*" is the proved wildcard. 1.0, 0x10, and 1e2 stay
 *                       residue and throw.
 *   §11.1.2             ns::local                    → new QName
 *                       A string literal is new QName(new Namespace(s), local)
 *                       (QualString, NamespaceFromUriString). A string
 *                       variable is new QName(variable, local). A null-uri
 *                       QName, new QName(null, "x") and new QName("*"), is
 *                       new QName(new Namespace(qname), local): ToString of
 *                       that null is "null". *::local is new QName(null, local)
 *                       (QualAnyName). null, new QName(), and new QName(name)
 *                       other than "*" stay a syntax error. A bracket operand
 *                       that is not a string stays residue.
 *   §11.2.4             base.(localName == "…")      → filter({ localName })
 *                       base.(nodeKind == "…")       → filter({ kind })
 *                       base.(true) / base.(false)   → FilterTrue / FilterFalse
 *                       base.(item == "Tea")         → filter({ child, equals })
 *                       The name is a child key. [[Get]] must return one
 *                       child, and that child equals the string. The same
 *                       object is the test on a list. Any other predicate
 *                       is a syntax error. The message points at filter's
 *                       closed tests and at for...of.
 *   §11.6.3 / §11.4.1   lhs += <elem/> / <>…</>      → lhs = addXml(lhs, xml`…` / xmlList`…`)
 *                       Parentheses around the literal are unwrapped, matching
 *                       @e5x/babel-plugin. Non-XML right-hand sides, compound
 *                       expressions like `x += <a/> + <b/>`, and other compound
 *                       operators (`*=`, `-=`, …) stay ordinary JS. The
 *                       syntactic left-hand side appears on both sides of `=`,
 *                       so side-effecting base expressions should be bound first.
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
 * A filter outside those tests is a syntax error. The message points
 * at filter's closed tests and at for...of. setName stays as written.
 * new QName("local") stays as written; the constructor walks the chain.
 * The Babel plugin is not used here. Plain .js activations the loader
 * never sees do not get a frame.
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

function isStarStringNode(node) {
  if (isStringLiteralNode(node)) return node.value === '*';
  if (node && node.type === 'TemplateLiteral' && node.expressions.length === 0) {
    return node.quasis[0].value.raw === '*';
  }
  return false;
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

/**
 * §11.2.4 Validate and lower a filter predicate AST to its closed filter object.
 */
function lowerFilterPredicate(pred, source, errIndex) {
  if (pred.type === 'Literal' && typeof pred.value === 'boolean') {
    return pred.value ? '{ true: true }' : '{ false: true }';
  }
  if (pred.type === 'BinaryExpression' && pred.operator === '==' && isStringLiteralNode(pred.right)) {
    const rhs = JSON.stringify(pred.right.value);
    if (pred.left.type === 'Identifier') {
      if (pred.left.name === 'localName') return `{ localName: ${rhs} }`;
      if (pred.left.name === 'nodeKind') return `{ kind: ${rhs} }`;
      return `{ child: ${JSON.stringify(pred.left.name)}, equals: ${rhs} }`;
    }
    if (pred.left.type === 'XMLWildcard') {
      return `{ child: "*", equals: ${rhs} }`;
    }
  }
  syntaxError(CLOSED_FILTER_ERR, source, errIndex);
}

/**
 * §11.1.2 Classify a QualifiedIdentifier's namespace expression.
 * Returns `'namespace'` when it must be wrapped in `new Namespace(...)`,
 * `'direct'` when passed straight to `new QName(ns, local)`.
 */
function classifyQualNamespace(nsNode, source, errIndex) {
  if (nsNode.type === 'Literal' && nsNode.value === null) {
    syntaxError(QUAL_ERR, source, errIndex);
  }
  if (isStringLiteralNode(nsNode) || nsNode.type === 'TemplateLiteral' || nsNode.type === 'XMLQualifiedIdentifier') {
    return 'namespace';
  }
  if (nsNode.type === 'NewExpression' && nsNode.callee.type === 'Identifier' && nsNode.callee.name === 'QName') {
    const args = nsNode.arguments;
    if (args.length === 0) syntaxError(QUAL_ERR, source, errIndex);
    if (args.length === 1) {
      const first = args[0];
      const isNull = first.type === 'Literal' && first.value === null;
      const isNonStarString =
        (isStringLiteralNode(first) || first.type === 'TemplateLiteral') &&
        !isStarStringNode(first);
      if (isNull || isNonStarString) syntaxError(QUAL_ERR, source, errIndex);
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
        const call = node.property === '*'
          ? '.attributes()'
          : `.attribute(${JSON.stringify(node.property)})`;
        ms.overwrite(node.operatorStart, node.end, call, { contentOnly: true });
        return;
      }

      case 'XMLDescendantExpression': {
        visit(node.object);
        ms.overwrite(node.operatorStart, node.end, `.descendants(${JSON.stringify(node.property)})`, { contentOnly: true });
        return;
      }

      case 'XMLFilterExpression': {
        visit(node.object);
        const lowered = lowerFilterPredicate(node.predicate, source, node.operatorStart);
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
