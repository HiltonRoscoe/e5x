import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { defineConfig } from 'vite';
import { buildRuntimeEsmSource, runtimeSrcDir } from './lib/runtime-bundle.mjs';

const root = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(root, '..');
const VIRTUAL_RUNTIME_ID = 'virtual:e5x-runtime-esm';
const RESOLVED_VIRTUAL_ID = '\0' + VIRTUAL_RUNTIME_ID;

/**
 * Exposes `@e5x/runtime` as a raw ESM source string so the fiddle can mount it
 * inside a sandboxed iframe import map without external network requests.
 */
function e5xRuntimeVirtualPlugin() {
  return {
    name: 'e5x-fiddle-runtime-virtual',
    resolveId(id) {
      if (id === VIRTUAL_RUNTIME_ID) return RESOLVED_VIRTUAL_ID;
      return null;
    },
    load(id) {
      if (id !== RESOLVED_VIRTUAL_ID) return null;
      return `export default ${JSON.stringify(buildRuntimeEsmSource())};`;
    },
    configureServer(server) {
      const normalizedDir = path.resolve(runtimeSrcDir) + path.sep;
      const invalidate = (file) => {
        if (!path.resolve(file).startsWith(normalizedDir)) return;
        const mod = server.moduleGraph.getModuleById(RESOLVED_VIRTUAL_ID);
        if (mod) {
          server.moduleGraph.invalidateModule(mod);
          server.ws.send({ type: 'full-reload' });
        }
      };
      server.watcher.add(runtimeSrcDir);
      server.watcher.on('change', invalidate);
      server.watcher.on('add', invalidate);
      server.watcher.on('unlink', invalidate);
    }
  };
}

export default defineConfig({
  root,
  base: './',
  plugins: [e5xRuntimeVirtualPlugin()],
  server: {
    fs: {
      allow: [repoRoot]
    }
  },
  build: {
    outDir: 'dist',
    emptyOutDir: true
  }
});
