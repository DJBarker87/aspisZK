// node --test test/wasm-sri-v2.test.mjs : Verify W3C Subresource Integrity pinning on all
// browser worker and page wasm fetches (V2-PIN-5R9 / Wrap4).
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

const flowSrc = fs.readFileSync(new URL('../web/flow-worker.js', import.meta.url), 'utf8');
const workerSrc = fs.readFileSync(new URL('../web/worker.js', import.meta.url), 'utf8');
const guardsSrc = fs.readFileSync(new URL('../web/guards-worker.js', import.meta.url), 'utf8');
const pageSrc = fs.readFileSync(new URL('../web/page.js', import.meta.url), 'utf8');
const providerTestSrc = fs.readFileSync(new URL('../web/provider-test.js', import.meta.url), 'utf8');

test('V2-PIN-5R9: worker and page wasm fetches enforce W3C sha256 Subresource Integrity', () => {
  const m = flowSrc.match(/export const WASM_INTEGRITY='(sha256-[A-Za-z0-9+/]{43}=)';/);
  assert.ok(m, 'WASM_INTEGRITY export with canonical sha256 base64 digest must be present');
  const sri = m[1];
  assert.equal(Buffer.from(sri.slice('sha256-'.length), 'base64').length, 32);

  assert.match(
    flowSrc,
    /fetch\('\.\/pkg\/v2_browser_wallet_bg\.wasm',\{integrity:WASM_INTEGRITY\}\)/,
    'flow-worker.js getWasmModule must pass {integrity:WASM_INTEGRITY} to fetch',
  );
  assert.ok(
    !flowSrc.includes('await init();'),
    'flow-worker.js must not call bare await init() bypassing SRI',
  );
  assert.match(
    flowSrc,
    /await init\(\{module_or_path:await getWasmModule\(\)\}\);/,
    'flow-worker.js handleFlow must initialise wasm from SRI-verified getWasmModule()',
  );
  assert.ok(
    !workerSrc.includes('await init();'),
    'worker.js must not call bare await init() bypassing SRI',
  );
  assert.match(
    workerSrc,
    /await init\(\{module_or_path:await getWasmModule\(\)\}\);/,
    'worker.js must initialise wasm from SRI-verified getWasmModule()',
  );
  assert.ok(
    !guardsSrc.includes('await init();'),
    'guards-worker.js must not call bare await init() bypassing SRI',
  );
  assert.match(
    guardsSrc,
    /await init\(\{module_or_path:await getWasmModule\(\)\}\);/,
    'guards-worker.js must initialise wasm from SRI-verified getWasmModule()',
  );
  assert.ok(
    !pageSrc.includes('await init();'),
    'page.js must not call bare await init() bypassing SRI',
  );
  assert.equal(
    (pageSrc.match(/await init\(\{module_or_path:await getWasmModule\(\)\}\);/g) || []).length,
    3,
    'page.js must route all three init calls through SRI-verified getWasmModule()',
  );
  assert.ok(
    !providerTestSrc.includes('await init();'),
    'provider-test.js must not call bare await init() bypassing SRI',
  );
  assert.match(
    providerTestSrc,
    /await init\(\{module_or_path:await getWasmModule\(\)\}\);/,
    'provider-test.js must initialise wasm from SRI-verified getWasmModule()',
  );
});
