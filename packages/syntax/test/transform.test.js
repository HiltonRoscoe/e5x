/**
 * @e5x/syntax lowering.
 *
 * ECMA-357 2nd Edition (December 2005).
 * Each row of the Phase 5 table, the rejected filter, and `for each`.
 */
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createServer } from 'node:http';
import { existsSync } from 'node:fs';
import { readFile } from 'node:fs/promises';
import { describe, it } from 'node:test';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { transform } from '../src/transform.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.resolve(here, '..', '..', '..');

function code(source) {
  return transform(source);
}

describe('§11.1.4 XML initialiser', () => {
  it('emits an xml template and leaves the hole', () => {
    const out = code('const order = <order id="1"><item>{name}</item></order>');
    assert.match(out, /xml`<order id="1"><item>\$\{name\}<\/item><\/order>`/);
    assert.match(out, /import \{ xml \} from '@e5x\/runtime'/);
  });

  it('keeps an unquoted attribute hole', () => {
    const out = code('const el = <order id={name}/>');
    assert.match(out, /xml`<order id=\$\{name\}\/>`/);
    assert.doesNotMatch(out, /id="\$\{/);
  });

  it('leaves a comparison and a quoted string alone', () => {
    const out = code("const n = a < b;\nconst s = '<order>';\n");
    assert.match(out, /a < b/);
    assert.match(out, /'<order>'/);
    assert.doesNotMatch(out, /xml`/);
  });
});

describe('§11.1.5 XMLList initialiser', () => {
  it('emits an xmlList template', () => {
    const out = code('const list = <>{name}<b/></>');
    assert.match(out, /xmlList`<>\$\{name\}<b\/><\/>`/);
    assert.match(out, /import \{ xmlList \} from '@e5x\/runtime'/);
  });
});

describe('§11.1.1 attribute identifier', () => {
  it('lowers @name and @*', () => {
    const out = code('const id = base.@name;\nconst all = base.@*;\n');
    assert.match(out, /base\.attribute\("name"\)/);
    assert.match(out, /base\.attributes\(\)/);
  });
});

describe('§11.2.3 descendant accessor', () => {
  it('lowers ..name and ..* to descendants calls', () => {
    const out = code('const items = base..name;\nconst all = base..*;\n');
    assert.match(out, /base\.descendants\("name"\)/);
    assert.match(out, /base\.descendants\("\*"\)/);
    assert.doesNotMatch(out, /new QName/);
  });

  it('lowers ..@id to the proved attribute name', () => {
    const out = code('const id = base..@id;\n');
    assert.match(out, /base\.descendants\("@id"\)/);
  });
});

describe('§11.1.2 qualified identifier', () => {
  it('wraps a Namespace in the proved QName constructor', () => {
    const out = code('const q = new Namespace("urn")::item;\n');
    assert.match(out, /new QName\(new Namespace\("urn"\), "item"\)/);
  });

  it('wraps a QName expression that has a uri', () => {
    const out = code('const q = new QName(ns, "soap")::Body;\n');
    assert.match(out, /new QName\(new Namespace\(new QName\(ns, "soap"\)\), "Body"\)/);
  });

  it('passes an identifier namespace to new QName', () => {
    const out = code('const q = ns::local;\n');
    assert.match(out, /new QName\(ns, "local"\)/);
  });

  it('does not rewrite a raw string namespace', () => {
    assert.throws(() => code('const q = "urn"::item;\n'), /not rewritten/);
  });

  it('does not rewrite a null-uri QName', () => {
    assert.throws(() => code('const q = new QName(null, "x")::y;\n'), /not rewritten/);
    assert.throws(() => code('const q = new QName("*")::y;\n'), /not rewritten/);
  });

  it('leaves new QName("local") and setName as written', () => {
    const out = code('new QName("local");\nsetName("a");\n');
    assert.match(out, /new QName\("local"\)/);
    assert.match(out, /setName\("a"\)/);
    assert.doesNotMatch(out, /setDefaultNamespace/);
  });
});

describe('§11.2.4 filtering predicate', () => {
  it('lowers the four closed tests', () => {
    const out = code([
      'base.(localName == "item")',
      'base.(localName == \'item\')',
      'base.(nodeKind == "element")',
      'base.(true)',
      'base.(false)'
    ].join('\n'));
    assert.match(out, /base\.filter\(\{ localName: "item" \}\)/);
    assert.match(out, /base\.filter\(\{ kind: "element" \}\)/);
    assert.match(out, /base\.filter\(\{ true: true \}\)/);
    assert.match(out, /base\.filter\(\{ false: true \}\)/);
  });

  it('rejects any other filter and points at for...of', () => {
    assert.throws(() => code('base.(x > 1)'), (err) => {
      assert.match(err.message, /filter/);
      assert.match(err.message, /for\.\.\.of/);
      return true;
    });
  });
});

describe('§12.1 default xml namespace', () => {
  it('calls XML.setDefaultNamespace', () => {
    const src = "import { xml } from '@e5x/runtime'\ndefault xml namespace = 'urn:order'\n";
    const out = code(src);
    assert.match(out, /XML\.setDefaultNamespace\('urn:order'\)/);
    assert.match(out, /import \{ xml, XML \} from '@e5x\/runtime'/);
  });
});

describe('for each', () => {
  it('is a syntax error with the filter pointer', () => {
    assert.throws(() => code('for each (const x of list) {}'), (err) => {
      assert.match(err.message, /filter/);
      assert.match(err.message, /for\.\.\.of/);
      return true;
    });
  });

  it('does not fire inside a string, a comment, or for...of', () => {
    const out = code("const s = 'for each';\n// for each\nfor (const x of list) {}\n");
    assert.match(out, /for each/);
    assert.match(out, /for \(const x of list\)/);
  });
});

describe('order example', () => {
  it('runs under the Node loader without --experimental-strip-types', () => {
    const run = spawnSync(process.execPath, [
      '--import',
      './packages/syntax/src/register.js',
      './examples/node/order.e5x.js'
    ], { encoding: 'utf8', cwd: repo });
    assert.strictEqual(run.status, 0, run.stderr || run.stdout);
    assert.match(run.stdout, /Tea/);
    assert.match(run.stdout, /urn:order/);
    assert.match(run.stdout, /\n {2}<item>Tea<\/item>\n/);
    assert.match(run.stdout, /John/);
    assert.doesNotMatch(run.stdout, /<title/);
    assert.doesNotMatch(run.stderr, /experimental-strip-types/);
  });
});

const edge = 'C:\\Program Files (x86)\\Microsoft\\Edge\\Application\\msedge.exe';

function buildBrowser() {
  return spawnSync(process.execPath, [
    path.join(repo, 'node_modules', 'vite', 'bin', 'vite.js'),
    'build',
    '--config',
    'examples/browser/vite.config.js'
  ], { encoding: 'utf8', cwd: repo });
}

describe('Vite browser example', () => {
  it('builds examples/browser from an .e5x.js module', () => {
    const built = buildBrowser();
    assert.strictEqual(built.status, 0, built.stderr || built.stdout);
  });

  it('the built page shows Tea', { skip: existsSync(edge) ? false : 'Headless Edge is not installed' }, async () => {
    const built = buildBrowser();
    assert.strictEqual(built.status, 0, built.stderr || built.stdout);

    const dist = path.join(repo, 'examples', 'browser', 'dist');
    const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css' };
    const server = createServer(async (req, res) => {
      try {
        const url = new URL(req.url, 'http://127.0.0.1');
        const rel = decodeURIComponent(url.pathname);
        const file = path.join(dist, rel === '/' ? 'order.html' : rel);
        const body = await readFile(file);
        res.setHeader('Content-Type', types[path.extname(file)] || 'application/octet-stream');
        res.end(body);
      } catch {
        res.statusCode = 404;
        res.end('missing');
      }
    });
    await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
    const { port } = server.address();
    try {
      // spawn, not spawnSync: the server has to answer while Edge loads the page.
      const dump = await new Promise((resolve) => {
        const child = spawn(edge, [
          '--headless=old',
          '--disable-gpu',
          '--dump-dom',
          '--virtual-time-budget=8000',
          `http://127.0.0.1:${port}/order.html`
        ]);
        let stdout = '';
        let stderr = '';
        child.stdout.setEncoding('utf8');
        child.stderr.setEncoding('utf8');
        child.stdout.on('data', (chunk) => { stdout += chunk; });
        child.stderr.on('data', (chunk) => { stderr += chunk; });
        child.on('close', (status) => resolve({ status, stdout, stderr }));
      });
      assert.strictEqual(dump.status, 0, dump.stderr);
      assert.match(dump.stdout, /id="out">Tea</);
      assert.match(dump.stdout, /xmlns="urn:order"/);
      assert.match(dump.stdout, /item&gt;Tea&lt;\/item&gt;/);
    } finally {
      await new Promise((resolve) => server.close(resolve));
    }
  });
});
