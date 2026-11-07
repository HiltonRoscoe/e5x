'use strict';

/**
 * Transform tests for @e5x/babel-plugin.
 *
 * The plugin aliases imports from @e5x/runtime:
 *   createElement → _e5xEl
 *   createList    → _e5xList
 *
 * Babel's code generator uses double quotes for string literals.
 * Tests are written against the actual generated code, not an idealised form.
 */

const { assert } = require('chai');
const { transformSync } = require('@babel/core');
const plugin = require('../src/index');

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------
function transform(source, opts = {}) {
  return transformSync(source, {
    ast: true,
    babelrc: false,
    configFile: false,
    plugins: [plugin],
    sourceType: opts.sourceType || 'module'
  });
}

function code(source, opts) { return transform(source, opts).code; }
function ast(source, opts)  { return transform(source, opts).ast; }

// ---------------------------------------------------------------------------
// Runtime import injection
// ---------------------------------------------------------------------------
describe('@e5x/babel-plugin — runtime injection', () => {
  it('inserts a named ESM import for module sourceType', () => {
    const result = code('const h = <div/>;');
    // e.g. import { createElement as _e5xEl } from "@e5x/runtime";
    assert.match(result, /import\s*\{/);
    assert.include(result, 'createElement');
    assert.include(result, '@e5x/runtime');
  });

  it('inserts a CJS destructured require for script sourceType', () => {
    const result = code('var h = <div/>;', { sourceType: 'script' });
    // e.g. var { createElement: _e5xEl } = require("@e5x/runtime");
    assert.match(result, /require\("@e5x\/runtime"\)/);
    assert.include(result, 'createElement');
    assert.include(result, '_e5xEl');
  });

  it('does not inject import when file has no JSX', () => {
    const result = code('const x = 1 + 2;');
    assert.notInclude(result, '@e5x/runtime');
  });

  it('does not duplicate import if @e5x/runtime is already present', () => {
    const src = `import { createElement } from "@e5x/runtime";\nconst h = <div/>;`;
    const result = code(src);
    const count = (result.match(/@e5x\/runtime/g) || []).length;
    assert.equal(count, 1, 'should not duplicate the import');
  });

  it('injects createList alias only when fragments are present', () => {
    const withFrag    = code('const f = <><a/></>;');
    const withoutFrag = code('const e = <div/>;');
    assert.include(withFrag,    '_e5xList');
    assert.notInclude(withoutFrag, '_e5xList');
  });
});

// ---------------------------------------------------------------------------
// Basic element transform
// ---------------------------------------------------------------------------
describe('@e5x/babel-plugin — element transform', () => {
  it('transforms a self-closing element to _e5xEl("tag", null)', () => {
    const result = code('const x = <item/>;');
    assert.include(result, '_e5xEl("item", null)');
  });

  it('transforms static string attributes into an object', () => {
    const result = code('const x = <div id="main" class="x"/>;');
    assert.include(result, '"id"');
    assert.include(result, '"main"');
    assert.include(result, '"class"');
    assert.include(result, '"x"');
  });

  it('transforms expression attributes directly (no wrapping)', () => {
    const result = code('const id = "a"; const x = <div id={id}/>;');
    assert.include(result, '"id"');
    assert.include(result, 'id');
    assert.notInclude(result, '{id}'); // must be unwrapped
  });

  it('transforms boolean attributes (no value) to true', () => {
    const result = code('const x = <input required/>;');
    assert.include(result, 'true');
  });

  it('transforms spread attributes to spread elements in the object', () => {
    const result = code('const attrs = {}; const x = <div {...attrs}/>;');
    assert.include(result, '...attrs');
  });

  it('passes null as attrs when no attributes are present', () => {
    const result = code('const x = <div/>;');
    assert.match(result, /_e5xEl\("div",\s*null\)/);
  });

  it('wraps attrs in an object when attributes are present', () => {
    const result = code('const x = <div id="a"/>;');
    // The attrs object may span multiple lines — use [\s\S] to cross newlines
    assert.match(result, /\{[\s\S]*"id"[\s\S]*\}/);
  });
});

// ---------------------------------------------------------------------------
// Children
// ---------------------------------------------------------------------------
describe('@e5x/babel-plugin — children', () => {
  it('transforms text children to string literals', () => {
    // <div>hello</div> → _e5xEl("div", null, "hello")
    const result = code('const x = <div>hello</div>;');
    assert.include(result, '"hello"');
  });

  it('passes expression children through directly', () => {
    const result = code('const name = "Bob"; const x = <div>{name}</div>;');
    assert.include(result, 'name');
  });

  it('transforms nested elements recursively', () => {
    // <div><span>text</span></div>
    // → _e5xEl("div", null, _e5xEl("span", null, "text"))
    const result = code('const x = <div><span>text</span></div>;');
    assert.match(result, /_e5xEl\("div"/);
    assert.match(result, /_e5xEl\("span"/);
    // Span must appear inside the div call (nested)
    const divPos  = result.indexOf('_e5xEl("div"');
    const spanPos = result.indexOf('_e5xEl("span"');
    assert.isAbove(spanPos, divPos, 'span createElement is inside div createElement');
  });

  it('preserves conditional expression children', () => {
    const result = code('const x = <div>{show ? <a/> : null}</div>;');
    assert.include(result, 'show');
    assert.include(result, 'null');
    assert.match(result, /_e5xEl\("a"/);
  });

  it('drops whitespace-only text nodes (indentation between tags)', () => {
    // The newline+indent between the tags should not produce a string child
    const result = code('const x = <div>   \n   </div>;');
    assert.match(result, /_e5xEl\("div",\s*null\)/);
  });
});

// ---------------------------------------------------------------------------
// Fragments
// ---------------------------------------------------------------------------
describe('@e5x/babel-plugin — fragments', () => {
  it('transforms fragment to _e5xList(...children)', () => {
    // <><a/><b/></> → _e5xList(_e5xEl("a", null), _e5xEl("b", null))
    const result = code('const f = <><a/><b/></>;');
    assert.include(result, '_e5xList');
    assert.match(result, /_e5xEl\("a"/);
    assert.match(result, /_e5xEl\("b"/);
  });
});

// ---------------------------------------------------------------------------
// Tag name forms
// ---------------------------------------------------------------------------
describe('@e5x/babel-plugin — tag name forms', () => {
  it('handles namespaced tags (svg:circle)', () => {
    const result = code('const x = <svg:circle/>;');
    assert.include(result, '"svg:circle"');
  });

  it('handles member-expression tags (Foo.Bar)', () => {
    const result = code('const x = <Foo.Bar/>;');
    assert.include(result, '"Foo.Bar"');
  });

  it('handles namespaced attributes (xml:lang)', () => {
    const result = code('const x = <div xml:lang="en"/>;');
    assert.include(result, '"xml:lang"');
  });
});

// ---------------------------------------------------------------------------
// Declaration kind preservation
// ---------------------------------------------------------------------------
describe('@e5x/babel-plugin — declaration kind', () => {
  it('preserves const', () => {
    const result = code('const x = <div/>;');
    assert.match(result, /const\s+x\s*=/);
  });

  it('preserves let', () => {
    const result = code('let x = <div/>;');
    assert.match(result, /let\s+x\s*=/);
  });

  it('preserves var in script mode', () => {
    const result = code('var x = <div/>;', { sourceType: 'script' });
    assert.match(result, /var\s+x\s*=/);
  });
});

// ---------------------------------------------------------------------------
// Append-child (E4X mutation pattern)
// ---------------------------------------------------------------------------
describe('@e5x/babel-plugin — XML += lowers to addXml', () => {
  it('lowers x += <item/> to assignment of addXml', () => {
    const result = code('let x = <list/>; x += <item/>;');
    assert.notInclude(result, 'appendChild');
    assert.notInclude(result, '+=');
    assert.include(result, 'addXml');
    assert.match(result, /x\s*=\s*_e5xAdd\(\s*x\s*,\s*_e5xEl\("item"/);
  });

  it('unwraps parentheses around the literal', () => {
    const result = code('let x = <list/>; x += (<item/>);');
    assert.notInclude(result, '+=');
    assert.match(result, /x\s*=\s*_e5xAdd\(\s*x\s*,\s*_e5xEl\("item"/);
  });

  it('lowers a member += to assignment of addXml', () => {
    const result = code('employees.employee[0] += <title/>;');
    assert.notInclude(result, '+=');
    assert.notInclude(result, 'appendChild');
    assert.match(result, /employees\.employee\[0\]\s*=\s*_e5xAdd\(\s*employees\.employee\[0\]\s*,\s*_e5xEl\("title"/);
  });

  it('adds addXml to the script-mode require', () => {
    const result = code('x += <item/>;', { sourceType: 'script' });
    assert.match(result, /require\("@e5x\/runtime"\)/);
    assert.include(result, 'addXml');
    assert.notInclude(result, '+=');
  });

  it('leaves x = x + <item/> as addition of the element call', () => {
    const result = code('let x = <list/>; x = x + <item/>;');
    assert.notInclude(result, 'appendChild');
    assert.notInclude(result, 'addXml');
    assert.match(result, /x\s*\+\s*_e5xEl\("item"/);
  });

  it('leaves x *= <item/> as ordinary multiplication', () => {
    const result = code('let x = <list/>; x *= <item/>;');
    assert.include(result, '*=');
    assert.notInclude(result, 'addXml');
    assert.notInclude(result, 'appendChild');
  });

  it('leaves x += <a/> + <b/> as ordinary +=', () => {
    const result = code('x += <a/> + <b/>;');
    assert.include(result, '+=');
    assert.notInclude(result, 'addXml');
  });
});

// ---------------------------------------------------------------------------
// String-interpolated attributes (legacy E4X style)
// ---------------------------------------------------------------------------
describe('@e5x/babel-plugin — string-interpolated attributes', () => {
  it('unwraps {expr} from attribute string values', () => {
    // <item type="{t}"/> → { "type": t }  (not the string "{t}")
    const result = code('const t = "peas"; const x = <item type="{t}"/>;');
    assert.notInclude(result, '"{t}"');
  });
});

// ---------------------------------------------------------------------------
// AST output shape
// ---------------------------------------------------------------------------
describe('@e5x/babel-plugin — AST output shape', () => {
  it('first body node of a module file is the runtime ImportDeclaration', () => {
    const program = ast('const h = <div/>;').program;
    const first = program.body[0];
    assert.equal(first.type, 'ImportDeclaration');
    assert.equal(first.source.value, '@e5x/runtime');
  });

  it('createElement call for <div id="x">hello</div> has 3 arguments', () => {
    // createElement("div", { id: "x" }, "hello") — tag, attrs, 1 child
    const program = ast('const h = <div id="x">hello</div>;').program;
    const decl = program.body.find(n => n.type === 'VariableDeclaration');
    const init = decl.declarations[0].init;
    assert.equal(init.type, 'CallExpression');
    assert.equal(init.arguments.length, 3);
  });

  it('createElement call for a no-child no-attr element has 2 arguments', () => {
    // createElement("br", null) — tag, null
    const program = ast('const h = <br/>;').program;
    const decl = program.body.find(n => n.type === 'VariableDeclaration');
    const init = decl.declarations[0].init;
    assert.equal(init.type, 'CallExpression');
    assert.equal(init.arguments.length, 2);
  });
});
