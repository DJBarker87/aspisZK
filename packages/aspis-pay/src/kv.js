// Small persistent key-value store for SDK-side state that holds no secrets (relayer list, pool event
// cache, watch-only issue counter). Node.js: <storage>/aspis-pay.json (0600). Browser: localStorage.
// Wallet secrets never go here; they stay in the flow worker's encrypted store.
import {isNode, nodeBuiltin} from './wasm.js';

export async function openKv(storageDir, namespace) {
  if (isNode) {
    const fs = await nodeBuiltin('fs');
    const path = await nodeBuiltin('path');
    fs.mkdirSync(storageDir, {recursive: true, mode: 0o700});
    const file = path.join(storageDir, 'aspis-pay.json');
    const load = () => { try { return JSON.parse(fs.readFileSync(file, 'utf8')); } catch { return {}; } };
    return {
      async get(k) { return load()[k]; },
      async set(k, v) {
        const all = load();
        if (v === undefined || v === null) delete all[k]; else all[k] = v;
        const tmp = file + '.tmp';
        fs.writeFileSync(tmp, JSON.stringify(all), {mode: 0o600});
        fs.renameSync(tmp, file);
      },
    };
  }
  const mem = new Map();
  const ls = typeof localStorage !== 'undefined' ? localStorage : null;
  const key = k => `aspis-pay:${namespace}:${k}`;
  return {
    async get(k) { if (!ls) return mem.get(k); const v = ls.getItem(key(k)); return v === null ? undefined : JSON.parse(v); },
    async set(k, v) {
      if (!ls) { v == null ? mem.delete(k) : mem.set(k, v); return; }
      try { v == null ? ls.removeItem(key(k)) : ls.setItem(key(k), JSON.stringify(v)); } catch { mem.set(k, v); }
    },
  };
}
