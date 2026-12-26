// Dedicated worker (createSyncAccessHandle is worker-only). It drives the wallet's own
// createRpcBridge (v2-browser-wallet/web/rpc_bridge.js) and nonce store (nonce.js) unchanged;
// only the crypto object is a stand-in (SHA-256 for hash, stubs for the signature functions the
// probe never calls).
import {createRpcBridge} from '/v2-browser-wallet/web/rpc_bridge.js';
import {sha256} from './sha256sync.js';
const hex = b => [...b].map(x => x.toString(16).padStart(2, '0')).join('');
const crypto_ = {publicKey: () => '', sign: () => '', verify: () => true, hash: sha256};
async function sizes() {
  const root = await navigator.storage.getDirectory();
  const dir = await root.getDirectoryHandle('aspis-v2-rpc-bridge', {create: true});
  const out = {};
  for await (const [name, h] of dir.entries()) if (h.kind === 'file') out[name] = (await h.getFile()).size;
  return out;
}
self.onmessage = async e => {
  const {id, cmd, pairs = [], data = []} = e.data;
  try {
    const bridge = await createRpcBridge('http://127.0.0.1:9/', crypto_, 'PROBE', 'probe-run', null, null);
    const results = [];
    for (const [s, n] of pairs) {
      const r = JSON.parse(bridge(JSON.stringify({op: 'reserve_nonce', statement: s, nonce: n})));
      results.push(r.error ? 'error:' + r.error : r.ok);
    }
    for (const [k, v] of data) bridge.store(k, v);
    const loaded = data.map(([k]) => bridge.load(k));
    bridge.finish();
    postMessage({id, ok: true, cmd, results, sizes: await sizes(), loaded});
  } catch (err) {
    postMessage({id, ok: false, cmd, error: String(err), sizes: await sizes().catch(() => null)});
  }
};
