// Live devnet test in headless Chromium (Playwright): the same flow as devnet.live.mjs, run by the
// SDK inside a browser page (Web Workers, OPFS, synchronous XHR). Not part of `npm test`.
//   ASPIS_DEVNET_RPC_URL=...  ASPIS_DEVNET_PAYER=...  PLAYWRIGHT_MODULE=<path to playwright>  node test/browser.live.mjs [evidence.json]
// The payer key stays in Node.js; the page asks Node to sign each message (as a wallet extension would).
import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {Keypair, devnet} from '../src/index.js';

const rpcUrl = process.env.ASPIS_DEVNET_RPC_URL, payerFile = process.env.ASPIS_DEVNET_PAYER;
if (!rpcUrl || !payerFile) { console.error('set ASPIS_DEVNET_RPC_URL and ASPIS_DEVNET_PAYER'); process.exit(2); }
const pwPath = process.env.PLAYWRIGHT_MODULE || 'playwright';
const {chromium} = await import(pwPath.startsWith('/') ? pathToFileURL(path.join(pwPath, 'index.mjs')).href : pwPath);
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const out = process.argv[2] || null;
const types = {'.js': 'text/javascript', '.mjs': 'text/javascript', '.html': 'text/html', '.wasm': 'application/wasm', '.json': 'application/json'};
const srv = http.createServer((req, res) => {
  const u = new URL(req.url, 'http://x');
  const p = path.resolve(root, '.' + (u.pathname === '/' ? '/test/browser/live.html' : decodeURIComponent(u.pathname)));
  if (!p.startsWith(root + path.sep) || !fs.existsSync(p) || fs.statSync(p).isDirectory()) { res.writeHead(404); return res.end(); }
  res.writeHead(200, {'Content-Type': types[path.extname(p)] || 'application/octet-stream', 'Cross-Origin-Opener-Policy': 'same-origin', 'Cross-Origin-Embedder-Policy': 'require-corp', 'Cache-Control': 'no-store'});
  fs.createReadStream(p).pipe(res);
});
await new Promise(r => srv.listen(0, '127.0.0.1', r));
const t0 = Date.now();
const payer = await Keypair.fromJsonFile(payerFile);
const dest = await Keypair.generate();
const browser = await chromium.launch({headless: true});
const ev = {test: 'aspis-pay devnet live (headless Chromium)', date: new Date().toISOString(), browser: 'chromium ' + browser.version(), deployment: {pool: devnet.sol.pool, pool_account: devnet.sol.pool_account}, relayer: 'https://aspis.djbmaths.uk/relay/devnet'};
try {
  const page = await browser.newPage();
  page.on('console', m => { const t = m.text().replaceAll(rpcUrl, '<rpc>'); if (t.startsWith('[live]') || m.type() === 'error') console.log(new Date().toISOString().slice(11, 19), t.slice(0, 300)); });
  page.on('pageerror', e => console.log('pageerror', String(e).replaceAll(rpcUrl, '<rpc>').slice(0, 300)));
  await page.exposeFunction('nodeSign', async b64 => Buffer.from(await payer.signBytes(Buffer.from(b64, 'base64'))).toString('base64'));
  await page.goto(`http://127.0.0.1:${srv.address().port}/`);
  await page.waitForFunction(() => window.liveReady === true);
  page.setDefaultTimeout(1_500_000);
  const r = await page.evaluate(o => window.runLive(o), {rpcUrl, payerAddress: payer.address, destination: dest.address, deposit: 40, pay: 20, withdraw: 10});
  Object.assign(ev, r);
  const bal = await (await fetch(rpcUrl, {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({jsonrpc: '2.0', id: 1, method: 'getBalance', params: [dest.address, {commitment: 'confirmed'}]})})).json();
  ev.steps.withdraw.destination_lamports_after = bal.result.value;
  ev.passed = bal.result.value === 10 * devnet.sol.unit && ev.final_balances_units.alice === 40 - 20 - ev.steps.pay.fee && ev.final_balances_units.bob === 20 - 10 - ev.steps.withdraw.fee;
} catch (e) {
  ev.passed = false; ev.error = String(e?.message || e).replaceAll(rpcUrl, '<rpc>').slice(0, 2000);
} finally {
  ev.wall_seconds = (Date.now() - t0) / 1000;
  await browser.close(); srv.close();
}
console.log(ev.passed ? 'PASS' : 'FAIL', ev.error || '');
if (out) fs.writeFileSync(out, JSON.stringify(ev, null, 2) + '\n');
process.exitCode = ev.passed ? 0 : 1;
