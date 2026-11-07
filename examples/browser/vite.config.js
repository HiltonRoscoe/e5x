import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { defineConfig } from 'vite';
import { e5x } from '@e5x/syntax/vite';

const root = path.dirname(fileURLToPath(import.meta.url));

export default defineConfig({
  root,
  base: './',
  plugins: [e5x()],
  build: {
    outDir: 'dist',
    emptyOutDir: true,
    // The runtime is CommonJS inside this repo, not under node_modules.
    commonjsOptions: {
      include: [/node_modules/, /packages[\\/]runtime/]
    },
    rollupOptions: {
      input: path.join(root, 'order.html')
    }
  }
});
