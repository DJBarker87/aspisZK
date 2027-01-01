// Live headless Chromium test driving the actual examples/checkout.html page with an injected
// Wallet Standard test wallet (standard:connect, solana:signMessage, solana:signTransaction).
// Also checks that only the devnet WebAssembly bundle is fetched (Edgenet WASM is lazily loaded
// and never downloaded on devnet).
//
//   ASPIS_DEVNET_RPC_URL=...  ASPIS_DEVNET_PAYER=...  PLAYWRIGHT_MODULE=...  node test/checkout.live.mjs [evidence.json]
import fs from 'node:fs';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {AspisWallet, Keypair, devnet, parseWire} from '../src/index.js';
import {concat} from '../wallet/ordinary.js';

const rpcUrl = process.env.ASPIS_DEVNET_RPC_URL, payerFile = process.env.ASPIS_DEVNET_PAYER;
if (!rpcUrl || !payerFile) { console.error('set ASPIS_DEVNET_RPC_URL and ASPIS_DEVNET_PAYER'); process.exit(2); }
const pwPath = process.env.PLAYWRIGHT_MODULE || 'playwright';
const {chromium} = await import(pwPath.startsWith('/') ? pathToFileURL(path.join(pwPath, 'index.mjs')).href : pwPath);
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const out = process.argv[2] || null;
const types = {'.js': 'text/javascript', '.mjs': 'text/javascript', '.html': 'text/html', '.wasm': 'application/wasm', '.json': 'application/json'};

const srv = http.createServer(async (req, res) => {
  const u = new URL(req.url, 'http://x');
  if (u.pathname === '/rpc') {
    const chunks = [];
    for await (const c of req) chunks.push(c);
    try {
      const r = await fetch(rpcUrl, {method: req.method, headers: {'Content-Type': req.headers['content-type'] || 'application/json'}, body: chunks.length ? Buffer.concat(chunks) : undefined});
      const buf = Buffer.from(await r.arrayBuffer());
      res.writeHead(r.status, {'Content-Type': r.headers.get('content-type') || 'application/json', 'Cache-Control': 'no-store'});
      return res.end(buf);
    } catch (e) {
      res.writeHead(502, {'Content-Type': 'text/plain'});
      return res.end(String(e));
    }
  }
  const p = path.resolve(root, '.' + decodeURIComponent(u.pathname));
  if (!p.startsWith(root + path.sep) || !fs.existsSync(p) || fs.statSync(p).isDirectory()) { res.writeHead(404); return res.end(); }
  res.writeHead(200, {'Content-Type': types[path.extname(p)] || 'application/octet-stream', 'Cross-Origin-Opener-Policy': 'same-origin', 'Cross-Origin-Embedder-Policy': 'require-corp', 'Cache-Control': 'no-store'});
  fs.createReadStream(p).pipe(res);
});
await new Promise(r => srv.listen(0, '127.0.0.1', r));

const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'aspis-checkout-'));
const t0 = Date.now();
const payer = await Keypair.fromJsonFile(payerFile);
const {wallet: merchant} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'merchant'), deployment: devnet.sol});
const password = await AspisWallet.generatePassword(6);
const browser = await chromium.launch({headless: true, ...(process.env.PLAYWRIGHT_EXECUTABLE_PATH ? {executablePath: process.env.PLAYWRIGHT_EXECUTABLE_PATH} : {})});
const ev = {
  test: 'examples/checkout.html live on devnet with Wallet Standard test wallet (headless Chromium)',
  date: new Date().toISOString(),
  browser: 'chromium ' + browser.version(),
  deployment: {pool: devnet.sol.pool, pool_account: devnet.sol.pool_account},
  relayer: 'https://aspis.djbmaths.uk/relay/devnet',
  merchant_address_prefix: merchant.address().slice(0, 24),
  amount_units: 10,
};
let page;
const pageErrors = [];
try {
  page = await browser.newPage();
  const wasmRequests = [];
  page.on('request', req => { if (req.url().endsWith('.wasm')) wasmRequests.push(new URL(req.url()).pathname); });
  page.on('console', m => { if (m.type() === 'error') console.error('[page console.error]', m.text().replaceAll(rpcUrl, '<rpc>')); });
  page.on('pageerror', e => { const s = String(e).replaceAll(rpcUrl, '<rpc>'); console.error('[pageerror]', s); pageErrors.push(s); });
  page.on('dialog', async d => { await d.accept(password); });

  await page.exposeFunction('wsSignMessage', async b64 => Buffer.from(await payer.signMessage(Buffer.from(b64, 'base64'))).toString('base64'));
  await page.exposeFunction('wsSignTransaction', async b64 => {
    const p = parseWire(Buffer.from(b64, 'base64'));
    const sig = await payer.signBytes(p.message);
    return Buffer.from(concat([1], sig, p.message)).toString('base64');
  });

  // Inject a Wallet Standard test wallet before the page's module script runs.
  await page.addInitScript(({address}) => {
    const toB64 = u => { let s = ''; for (let i = 0; i < u.length; i++) s += String.fromCharCode(u[i]); return btoa(s); };
    const fromB64 = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
    const account = {address, publicKey: new Uint8Array(32), chains: ['solana:devnet'], features: ['solana:signTransaction', 'solana:signMessage']};
    const testWallet = {
      version: '1.0.0',
      name: 'Aspis Test Wallet Standard',
      chains: ['solana:devnet'],
      accounts: [account],
      features: {
        'standard:connect': {version: '1.0.0', async connect() { return {accounts: [account]}; }},
        'solana:signMessage': {
          version: '1.0.0',
          async signMessage({message}) {
            const sig = fromB64(await window.wsSignMessage(toB64(message)));
            return [{signedMessage: message, signature: sig}];
          },
        },
        'solana:signTransaction': {
          version: '1.0.0',
          supportedTransactionVersions: ['legacy', 0],
          async signTransaction({transaction}) {
            const signed = fromB64(await window.wsSignTransaction(toB64(transaction)));
            return [{signedTransaction: signed}];
          },
        },
      },
    };
    const registerWallet = ({register}) => { register(testWallet); };
    window.addEventListener('wallet-standard:app-ready', e => registerWallet(e.detail));
    window.dispatchEvent(new CustomEvent('wallet-standard:register-wallet', {detail: registerWallet}));
  }, {address: payer.address});

  const origin = `http://127.0.0.1:${srv.address().port}`;
  await page.goto(`${origin}/examples/checkout.html`);
  await page.fill('#rpc', `${origin}/rpc`);
  await page.fill('#to', merchant.address());
  await page.fill('#amt', '10');
  await page.click('#connect');
  await page.waitForFunction(() => !document.getElementById('pay').disabled, null, {timeout: 60_000});
  console.log('checkout connected:', (await page.textContent('#log')).trim());
  await page.click('#pay');
  await page.waitForFunction(() => document.getElementById('log').textContent.includes('paid privately:'), null, {timeout: 300_000});
  console.log('checkout log:\n' + (await page.textContent('#log')).trim());

  const logText = await page.textContent('#log');
  const depMatch = logText.match(/deposit ([1-9A-HJ-NP-Za-km-z]{64,90})/);
  const payMatch = logText.match(/paid privately: ([1-9A-HJ-NP-Za-km-z]{64,90})/);
  const merchantBal = await merchant.sync();

  ev.deposit_signature = depMatch ? depMatch[1] : null;
  ev.payment_signature = payMatch ? payMatch[1] : null;
  ev.merchant_units_received = Number(merchantBal.units);
  ev.wasm_requests = [...new Set(wasmRequests)];
  ev.edgenet_wasm_not_loaded = ev.wasm_requests.every(p => !p.includes('wallet-edgenet'));
  ev.page_exceptions = pageErrors.length;
  ev.passed = !!ev.deposit_signature && !!ev.payment_signature && ev.merchant_units_received === 10 && ev.edgenet_wasm_not_loaded && ev.page_exceptions === 0;
} catch (e) {
  ev.passed = false;
  ev.error = String(e?.message || e).replaceAll(rpcUrl, '<rpc>').slice(0, 2000);
  ev.page_log = await page.textContent('#log').catch(() => null);
  ev.page_errors = pageErrors;
} finally {
  ev.wall_seconds = (Date.now() - t0) / 1000;
  await browser.close(); srv.close();
  fs.rmSync(dir, {recursive: true, force: true});
}
console.log(ev.passed ? 'PASS' : 'FAIL', ev.error || '');
if (out) fs.writeFileSync(out, JSON.stringify(ev, null, 2) + '\n');
process.exitCode = ev.passed ? 0 : 1;
