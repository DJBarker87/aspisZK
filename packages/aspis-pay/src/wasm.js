// Loads the browser wallet's WebAssembly module lazily per cluster variant on the calling thread
// (key derivation, address checks, signature verification). Devnet (Ed25519) users never download
// or import the Edgenet (ML-DSA-44) artefact. Proving runs in the engine worker, never here.
export const isNode = typeof process !== 'undefined' && !!process.versions?.node && typeof window === 'undefined';
export const nodeBuiltin = m => import(/* @vite-ignore */ `node:${m}`);
const ready = {devnet: null, edgenet: null};

export function loadWasm(variant = 'devnet') {
  const key = variant === 'edgenet' ? 'edgenet' : 'devnet';
  if (!ready[key]) {
    ready[key] = (async () => {
      const mod = key === 'edgenet'
        ? await import('../wallet-edgenet/pkg/v2_browser_wallet.js')
        : await import('../wallet/pkg/v2_browser_wallet.js');
      const wasmUrl = key === 'edgenet'
        ? new URL('../wallet-edgenet/pkg/v2_browser_wallet_bg.wasm', import.meta.url)
        : new URL('../wallet/pkg/v2_browser_wallet_bg.wasm', import.meta.url);
      let bytes;
      if (isNode) {
        const fs = await nodeBuiltin('fs');
        bytes = fs.readFileSync(wasmUrl);
      } else {
        const r = await fetch(wasmUrl);
        if (!r.ok) throw Error(`WebAssembly fetch ${r.status}`);
        bytes = await r.arrayBuffer();
      }
      await mod.default({module_or_path: bytes});
      return mod;
    })();
  }
  return ready[key];
}
