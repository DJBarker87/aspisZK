// Run the wasm32-wasip1 (+simd128) build of the harness under Node's WASI.
// Usage: node run_wasi.js MODULE.wasm DIR CASES OUT   (CASES and OUT relative to DIR)
'use strict';
const fs = require('fs');
const { WASI } = require('wasi');
const [mod, dir, cases, out] = process.argv.slice(2);
const wasi = new WASI({ version: 'preview1', args: ['simd_diff', '/w/' + cases, '/w/' + out], preopens: { '/w': dir } });
const bytes = fs.readFileSync(mod);
if (!WebAssembly.validate(bytes)) throw new Error('module does not validate');
WebAssembly.instantiate(bytes, wasi.getImportObject ? wasi.getImportObject() : { wasi_snapshot_preview1: wasi.wasiImport })
  .then(({ instance }) => { const code = wasi.start(instance); if (code) process.exit(code); });
