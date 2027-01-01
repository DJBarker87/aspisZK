import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import http from 'node:http';
import {DirectoryHandle, makeLocks, makeSyncHttp, makeXhrClass} from '../src/node/shims.js';
import {openNonces} from '../wallet/nonce.js';
import {loadWasm} from '../src/wasm.js';

const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), 'aspis-pay-shim-'));

test('OPFS surface: sync access handle read, write, truncate, size; 0600 files', async () => {
  const root = new DirectoryHandle(tmp());
  const dir = await root.getDirectoryHandle('aspis-v2-rpc-bridge', {create: true});
  const h = await (await dir.getFileHandle('ledger.jsonl', {create: true})).createSyncAccessHandle();
  assert.equal(h.getSize(), 0);
  assert.equal(h.write(new TextEncoder().encode('hello\n'), {at: 0}), 6);
  h.write(new TextEncoder().encode('world\n'), {at: h.getSize()}); h.flush();
  const buf = new Uint8Array(h.getSize()); h.read(buf, {at: 0});
  assert.equal(new TextDecoder().decode(buf), 'hello\nworld\n');
  h.truncate(6); assert.equal(h.getSize(), 6); h.close();
  assert.equal(fs.statSync(path.join(dir.p, 'ledger.jsonl')).mode & 0o777, 0o600);
  await assert.rejects(dir.getFileHandle('missing'), /NotFound/);
  await assert.rejects(dir.getFileHandle('../escape', {create: true}), /invalid OPFS name/);
});

test("browser wallet nonce store (wallet/nonce.js) runs unchanged on the shim", async () => {
  const w = await loadWasm();
  const crypto = {hash: b => w.bridge_hash(b)};
  const root = new DirectoryHandle(tmp());
  const st = new Uint8Array(32).fill(1), n1 = new Uint8Array(32).fill(2), n2 = new Uint8Array(32).fill(3);
  let s = await openNonces(root, crypto, new Set());
  assert.equal(s.reserve(st, n1), true);
  assert.equal(s.reserve(st, n1), false);
  assert.equal(s.reserve(st, n2), true);
  s.close();
  const seen = new Set();
  s = await openNonces(root, crypto, seen);
  assert.equal(seen.size, 2);
  assert.equal(s.reserve(st, n2), false);
  s.close();
  assert.equal(fs.statSync(path.join(root.p, 'nonces.v2.bin')).size, 160);
});

test('locks: exclusive per storage directory; ifAvailable yields null while held', async () => {
  const dir = tmp();
  const locks = makeLocks(dir);
  await locks.request('aspis-v2-rpc-bridge', {ifAvailable: true}, async l => {
    assert.ok(l);
    // simulate another live process holding it
    const f = path.join(dir, 'aspis-v2-rpc-bridge.lock');
    fs.writeFileSync(f, String(process.ppid));
    await makeLocks(dir).request('aspis-v2-rpc-bridge', {ifAvailable: true}, async l2 => assert.equal(l2, null));
    fs.writeFileSync(f, String(process.pid));
  });
  assert.equal(fs.existsSync(path.join(dir, 'aspis-v2-rpc-bridge.lock')), false);
});

test('synchronous XMLHttpRequest over the helper thread', async () => {
  const srv = http.createServer((req, res) => { let b = ''; req.on('data', d => b += d); req.on('end', () => { res.writeHead(201); res.end(JSON.stringify({m: req.method, b, h: req.headers['x-t']})); }); });
  await new Promise(r => srv.listen(0, '127.0.0.1', r));
  const port = srv.address().port;
  // The server runs on this thread, so the blocking call is made from a worker.
  const {Worker} = await import('node:worker_threads');
  const code = `
    import {makeSyncHttp, makeXhrClass} from ${JSON.stringify(new URL('../src/node/shims.js', import.meta.url).href)};
    import {parentPort, workerData} from 'node:worker_threads';
    const X = makeXhrClass(makeSyncHttp(), 'http://localhost/');
    const x = new X(); x.open('POST', 'http://127.0.0.1:' + workerData + '/p', false); x.setRequestHeader('x-t', 'v'); x.send('body');
    parentPort.postMessage({status: x.status, text: x.responseText});
    process.exit(0);`;
  const w = new Worker(new URL('data:text/javascript,' + encodeURIComponent(code)), {workerData: port});
  const r = await new Promise((res, rej) => { w.on('message', res); w.on('error', rej); });
  srv.close();
  assert.equal(r.status, 201);
  assert.deepEqual(JSON.parse(r.text), {m: 'POST', b: 'body', h: 'v'});
});

test('Node Web Worker shim spawns prove-subworker.js SAB pool for multi-threaded proving', async () => {
  const {Worker} = await import('node:worker_threads');
  const dir = tmp();
  const walletDir = path.resolve(path.dirname(new URL(import.meta.url).pathname), '../wallet');
  const code = `
    import {parentPort, workerData} from 'node:worker_threads';
    import {installNodeShims} from ${JSON.stringify(new URL('../src/node/shims.js', import.meta.url).href)};
    const shims = installNodeShims({storageDir: workerData.dir, walletDir: workerData.walletDir, parentPort});
    const {createSabPool} = await import(${JSON.stringify(new URL('../wallet/flow-worker.js', import.meta.url).href)});
    const pool = await createSabPool(4);
    const numHelpers = pool.numHelpers;
    Atomics.store(pool.ctrl, 0, 99);
    Atomics.add(pool.ctrl, 1, 1);
    Atomics.notify(pool.ctrl, 1, numHelpers);
    await Promise.all(pool.subworkers.map(w => w.terminate()));
    shims.close();
    parentPort.postMessage({ok: true, numHelpers, isolated: globalThis.crossOriginIsolated, hw: navigator.hardwareConcurrency});
    process.exit(0);`;
  const w = new Worker(new URL('data:text/javascript,' + encodeURIComponent(code)), {workerData: {dir, walletDir}});
  const r = await new Promise((res, rej) => { w.on('message', res); w.on('error', rej); });
  assert.equal(r.ok, true);
  assert.equal(r.numHelpers, 3);
  assert.equal(r.isolated, true);
  assert.ok(r.hw >= 1);
});
