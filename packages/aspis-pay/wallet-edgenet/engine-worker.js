// Worker entry of aspis-pay. Runs the browser wallet's flow worker (flow-worker.js, patched only as
// recorded in VENDOR.json) in a Web Worker, or in a Node.js worker_threads Worker after installing the
// Node environment from ../src/node/shims.js. One flow call per worker, as in the browser wallet page.
const isNode = typeof process !== 'undefined' && !!process.versions?.node && typeof WorkerGlobalScope === 'undefined';

if (isNode) {
  const {parentPort, workerData} = await import('node:worker_threads');
  const {fileURLToPath} = await import('node:url');
  const path = await import('node:path');
  const {installNodeShims} = await import('../src/node/shims.js');
  installNodeShims({storageDir: workerData.storageDir, walletDir: path.dirname(fileURLToPath(import.meta.url)), parentPort});
} else {
  // The demo server's receipt and checkpoint-warming endpoints do not exist for SDK users: answer
  // 404 (which the flow worker accepts) instead of posting to the hosting origin.
  const realFetch = globalThis.fetch.bind(globalThis);
  globalThis.fetch = (input, init) => {
    const u = typeof input === 'string' ? input : input?.url ?? String(input);
    const name = u.replace(/^\.\//, '').split('?')[0];
    if (name === 'flow-receipt' || name === 'warm-checkpoint') return Promise.resolve(new Response('', {status: 404}));
    if (name === 'pkg/v2_browser_wallet_bg.wasm') return realFetch(new URL('./pkg/v2_browser_wallet_bg.wasm', import.meta.url), init);
    return realFetch(input, init);
  };
}

const {handleFlow} = await import('./flow-worker.js');
let active = false;
globalThis.onmessage = async ({data}) => {
  if (data?.op === 'flow' || (active && data?.op === 'signed-approval')) {
    active = true;
    await handleFlow(data);
  }
};
postMessage({engine_ready: true});
