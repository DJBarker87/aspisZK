// Minimal JSON-RPC client on the calling thread (no Solana client library needed). The endpoint is
// kept inside the closure and never logged or put into an error message.
import {AspisError} from './errors.js';

export function makeRpc(endpoint, {fetchImpl = globalThis.fetch, timeoutMs = 60_000, retries = 3} = {}) {
  let id = 0;
  return async function rpc(method, params) {
    let last;
    for (let attempt = 0; attempt <= retries; attempt++) {
      const ac = new AbortController();
      const t = setTimeout(() => ac.abort(), timeoutMs);
      try {
        const r = await fetchImpl(endpoint, {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({jsonrpc: '2.0', id: ++id, method, params}), signal: ac.signal});
        if (r.status === 429 || r.status >= 500) { last = new AspisError(`RPC ${method}: HTTP ${r.status}`, 'RPC'); await new Promise(res => setTimeout(res, 500 * (attempt + 1))); continue; }
        if (!r.ok) throw new AspisError(`RPC ${method}: HTTP ${r.status}`, 'RPC');
        const j = await r.json();
        if (j.error) throw new AspisError(`RPC ${method} rejected: ${j.error.message || JSON.stringify(j.error)}`, 'RPC');
        return j.result;
      } catch (e) {
        if (e instanceof AspisError) throw e;
        last = new AspisError(`RPC ${method}: ${e?.name === 'AbortError' ? 'timeout' : 'transport failed'}`, 'RPC');
      } finally { clearTimeout(t); }
    }
    throw last;
  };
}
