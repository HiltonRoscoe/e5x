import js from '@eslint/js';
import globals from 'globals';

export default [
  {
    ignores: [
      '**/node_modules/**',
      '**/dist/**',
      'oracle/e4x-core.js',
      'oracle/node-model.js',
      'examples/browser/e5x.js',
      '**/*.e5x.js'
    ]
  },
  js.configs.recommended,
  {
    files: [
      'packages/runtime/src/**/*.js',
      'packages/runtime/test/**/*.js',
      'packages/babel-plugin/src/**/*.js',
      'packages/babel-plugin/test/**/*.js',
      'oracle/test/**/*.js'
    ],
    languageOptions: {
      ecmaVersion: 2025,
      sourceType: 'commonjs',
      globals: {
        ...globals.node
      }
    }
  },
  {
    files: [
      'packages/runtime/src/**/*.mjs',
      'packages/syntax/src/**/*.js',
      'packages/syntax/bin/**/*.js',
      'packages/syntax/test/**/*.js',
      'fiddle/lib/**/*.mjs',
      'fiddle/test/**/*.js',
      'fiddle/vite.config.js',
      'scripts/**/*.mjs',
      'eslint.config.mjs'
    ],
    languageOptions: {
      ecmaVersion: 2025,
      sourceType: 'module',
      globals: {
        ...globals.node
      }
    }
  },
  {
    files: ['fiddle/src/**/*.js'],
    languageOptions: {
      ecmaVersion: 2025,
      sourceType: 'module',
      globals: {
        ...globals.browser
      }
    }
  },
  {
    rules: {
      'no-unused-vars': ['error', { argsIgnorePattern: '^_', varsIgnorePattern: '^_', caughtErrorsIgnorePattern: '^_' }],
      'no-constant-condition': ['error', { checkLoops: false }],
      // ECMA-357 defines XML.prototype.hasOwnProperty and propertyIsEnumerable as public E4X methods.
      'no-prototype-builtins': 'off'
    }
  }
];
