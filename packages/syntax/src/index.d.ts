export interface TransformSourceMap {
  version: number;
  file?: string;
  sources: string[];
  sourcesContent?: (string | null)[];
  names: string[];
  mappings: string;
  toString(): string;
  toUrl(): string;
}

export interface TransformResult {
  code: string;
  map: TransformSourceMap;
}

export interface E5xVitePlugin {
  name: string;
  enforce?: 'pre' | 'post';
  transform(code: string, id: string): TransformResult | null;
}

export function transform(source: string, filename?: string): string;
export function transformWithMap(source: string, filename?: string): TransformResult;
export function e5x(): E5xVitePlugin;
