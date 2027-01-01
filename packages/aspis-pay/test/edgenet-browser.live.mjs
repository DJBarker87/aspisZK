// Live Edgenet ML-DSA-44 test in headless Chromium (Playwright):
// generates ML-DSA-44 keys in the page, funds the page key via an ML-DSA-44 v2 transfer,
// runs deposit -> private pay -> withdraw to an empty ML-DSA-44 address through
// https://aspis.djbmaths.uk/relay/edgenet, and wire-audits every transaction at version 2.
//
//   ASPIS_EDGENET_PAYER=<key file>  PLAYWRIGHT_MODULE=<path>  node test/edgenet-browser.live.mjs [evidence.json]
import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {MlDsa44Keypair, edgenet, EDGENET_RPC_URL} from '../src/index.js';
import {loadWasm} from '../src/wasm.js';
import {unhex, concat} from '../wallet/ordinary.js';

const rpcUrl = process.env.ASPIS_EDGENET_RPC_URL || EDGENET_RPC_URL;
const payerFile = process.env.ASPIS_EDGENET_PAYER;
if (!payerFile) { console.error('set ASPIS_EDGENET_PAYER'); process.exit(2); }
const pwPath = process.env.PLAYWRIGHT_MODULE || 'playwright';
const {chromium} = await import(pwPath.startsWith('/') ? pathToFileURL(path.join(pwPath, 'index.mjs')).href : pwPath);
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const out = process.argv[2] || null;

async function rpc(method, params = []) {
  for (let i = 0; i < 6; i++) {
    try {
      const j = await (await fetch(rpcUrl, {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({jsonrpc: '2.0', id: 1, method, params})})).json();
      if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`);
      return j.result;
    } catch (e) {
      if (i === 5) throw e;
      await new Promise(r => setTimeout(r, 1000 * (i + 1)));
    }
  }
}

function parseV2Wire(raw) {
  const b = Uint8Array.from(raw);
  if (b[0] !== 0x82) throw new Error(`not Solana v2 tx: 0x${b[0].toString(16)}`);
  const dv = new DataView(b.buffer, b.byteOffset, b.byteLength);
  const numReq = b[1], mask = dv.getUint32(4, true);
  let pos = 40;
  const ixCount = b[pos], keyCount = b[pos + 1];
  pos += 2 + keyCount * 32;
  if ((mask & 0x03) === 0x03) pos += 8;
  if (mask & 0x04) pos += 4;
  if (mask & 0x08) pos += 4;
  if (mask & 0x10) pos += 4;
  const hdrs = [];
  for (let i = 0; i < ixCount; i++) { hdrs.push([b[pos + 1], dv.getUint16(pos + 2, true)]); pos += 4; }
  for (const [acnt, dlen] of hdrs) pos += acnt + dlen;
  const schemes = [];
  for (let i = 0; i < numReq; i++) {
    const sc = b[pos++];
    schemes.push(sc);
    if (sc === 0x00) pos += 64;
    else if (sc === 0x01) pos += 1 + 1312 + 2420;
    else throw new Error(`unknown scheme 0x${sc.toString(16)}`);
  }
  if (pos !== b.length) throw new Error(`v2 wire len mismatch ${pos} != ${b.length}`);
  return {version: 2, wire_bytes: b.length, signer_count: numReq, all_mldsa44: schemes.every(s => s === 0x01), ed25519_signers: schemes.filter(s => s === 0x00).length};
}

async function auditV2Tx(sig) {
  for (let i = 0; i < 40; i++) {
    const txj = await rpc('getTransaction', [sig, {encoding: 'json', commitment: 'confirmed', maxSupportedTransactionVersion: 2}]);
    const txb = await rpc('getTransaction', [sig, {encoding: 'base64', commitment: 'confirmed', maxSupportedTransactionVersion: 2}]);
    if (txj && txb && txj.meta !== null) {
      if (txj.meta.err !== null) throw new Error(`tx ${sig} err: ${JSON.stringify(txj.meta.err)}`);
      if (txj.version !== 2) throw new Error(`tx ${sig} version=${txj.version}`);
      const w = parseV2Wire(Buffer.from(txb.transaction[0], 'base64'));
      if (!w.all_mldsa44 || w.ed25519_signers !== 0) throw new Error(`tx ${sig} not 100% ML-DSA-44`);
      return {signature: sig, slot: txj.slot, cu: txj.meta.computeUnitsConsumed, fee_payer: txj.transaction.message.accountKeys[0], ...w};
    }
    await new Promise(r => setTimeout(r, 1000));
  }
  throw new Error(`tx ${sig} not confirmed`);
}

const types = {'.js': 'text/javascript', '.mjs': 'text/javascript', '.html': 'text/html', '.wasm': 'application/wasm', '.json': 'application/json'};
const srv = http.createServer((req, res) => {
  const u = new URL(req.url, 'http://x');
  const p = path.resolve(root, '.' + (u.pathname === '/' ? '/test/browser/edgenet-live.html' : decodeURIComponent(u.pathname)));
  if (!p.startsWith(root + path.sep) || !fs.existsSync(p) || fs.statSync(p).isDirectory()) { res.writeHead(404); return res.end(); }
  res.writeHead(200, {'Content-Type': types[path.extname(p)] || 'application/octet-stream', 'Cross-Origin-Opener-Policy': 'same-origin', 'Cross-Origin-Embedder-Policy': 'require-corp', 'Cache-Control': 'no-store'});
  fs.createReadStream(p).pipe(res);
});
await new Promise(r => srv.listen(0, '127.0.0.1', r));

const t0 = Date.now();
const payer = await MlDsa44Keypair.fromFile(payerFile);
const wasm = await loadWasm('edgenet');
const browser = await chromium.launch({headless: true, ...(process.env.PLAYWRIGHT_EXECUTABLE_PATH ? {executablePath: process.env.PLAYWRIGHT_EXECUTABLE_PATH} : {})});
const vaultBefore = Number((await rpc('getBalance', [edgenet.sol.vault, {commitment: 'confirmed'}])).value || 0);
const ev = {
  test: 'aspis-pay Edgenet ML-DSA-44 live (headless Chromium)',
  date: new Date().toISOString(),
  browser: 'chromium ' + browser.version(),
  cluster: 'edgenet',
  genesis: edgenet.sol.genesis_hash,
  deployment: {pool: edgenet.sol.pool, pool_account: edgenet.sol.pool_account, verifier: edgenet.sol.verifier, vault: edgenet.sol.vault},
  relayer: 'https://aspis.djbmaths.uk/relay/edgenet',
  vault_lamports_before: vaultBefore,
};
try {
  const page = await browser.newPage();
  const pageErrors = [];
  const wasmRequests = [];
  page.on('request', req => { if (req.url().endsWith('.wasm')) wasmRequests.push(new URL(req.url()).pathname); });
  page.on('console', m => { const t = m.text(); if (t.startsWith('[edge-live]') || m.type() === 'error') console.log(new Date().toISOString().slice(11, 19), t.slice(0, 300)); });
  page.on('pageerror', e => { pageErrors.push(String(e)); console.log('pageerror', String(e).slice(0, 300)); });
  await page.exposeFunction('fundPageUser', async (toAddr, lamports) => {
    const bh = (await rpc('getLatestBlockhash', [{commitment: 'confirmed'}])).value.blockhash;
    const msg = unhex(wasm.self_submit_build_v2_fund_msg(payer.address, toAddr, BigInt(lamports), bh));
    const sig = await payer.signBytes(msg);
    const wire = concat(msg, sig);
    const txid = wasm.bridge_txid(msg);
    await rpc('sendTransaction', [Buffer.from(wire).toString('base64'), {encoding: 'base64', skipPreflight: false, preflightCommitment: 'confirmed'}]);
    return auditV2Tx(txid);
  });
  await page.goto(`http://127.0.0.1:${srv.address().port}/`);
  await page.waitForFunction(() => window.edgenetLiveReady === true);
  page.setDefaultTimeout(1_500_000);
  const r = await page.evaluate(o => window.runEdgenetLive(o), {rpcUrl, deposit: 40, pay: 20, withdraw: 10, payerAddress: payer.address});
  Object.assign(ev, r);
  ev.wasm_requests = [...new Set(wasmRequests)];
  ev.page_exceptions = pageErrors.length;
  ev.steps.deposit.wire_audit = await auditV2Tx(ev.steps.deposit.signature);
  ev.steps.pay.wire_audit = await auditV2Tx(ev.steps.pay.signature);
  ev.steps.withdraw.wire_audit = await auditV2Tx(ev.steps.withdraw.signature);
  ev.sweep_audits = [];
  for (const s of (ev.sweep_txs || [])) ev.sweep_audits.push(await auditV2Tx(s));
  const vaultAfter = Number((await rpc('getBalance', [edgenet.sol.vault, {commitment: 'confirmed'}])).value || 0);
  ev.vault_lamports_after = vaultAfter;
  ev.vault_delta_lamports = vaultAfter - vaultBefore;
  const audits = [ev.steps.fund_user, ev.steps.deposit.wire_audit, ev.steps.pay.wire_audit, ev.steps.withdraw.wire_audit, ...ev.sweep_audits];
  ev.all_v2_mldsa44 = audits.every(a => a.version === 2 && a.all_mldsa44 && a.ed25519_signers === 0);
  ev.only_edgenet_wasm_loaded = ev.wasm_requests.length > 0 && ev.wasm_requests.every(p => p.startsWith('/wallet-edgenet/'));
  ev.passed = ev.all_v2_mldsa44 && ev.page_exceptions === 0 && vaultAfter >= vaultBefore && ev.final_balances_units.alice === 40 - 20 - ev.steps.pay.fee && ev.final_balances_units.bob === 20 - 10 - ev.steps.withdraw.fee;
} catch (e) {
  ev.passed = false; ev.error = String(e?.message || e).slice(0, 2000);
} finally {
  ev.wall_seconds = (Date.now() - t0) / 1000;
  await browser.close(); srv.close();
}
console.log(ev.passed ? 'PASS' : 'FAIL', ev.error || '');
if (out) fs.writeFileSync(out, JSON.stringify(ev, null, 2) + '\n');
process.exitCode = ev.passed ? 0 : 1;
