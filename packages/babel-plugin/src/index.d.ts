export interface E5xBabelPluginOptions {
  /** Override the runtime module specifier (defaults to "@e5x/runtime"). */
  runtime?: string;
}

declare function e5xPlugin(api: unknown, options?: E5xBabelPluginOptions): unknown;
export = e5xPlugin;
