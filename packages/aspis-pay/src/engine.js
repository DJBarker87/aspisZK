// Runs one flow-worker step in a fresh worker and relays its messages:
//   {ui}, {phase}, {balance_progress}  -> onEvent (progress)
//   {approval}                         -> onApproval (signing), answered with {op:'signed-approval'}
//   anything else                      -> the step's result (rejected when it carries `error`)
import {isNode, nodeBuiltin} from './wasm.js';
import {AspisError} from './errors.js';

const ENGINE_URL = new URL('../wallet/engine-worker.js', import.meta.url);
const EDGENET_ENGINE_URL = new URL('../wallet-edgenet/engine-worker.js', import.meta.url);

async function spawn(storageDir, variant) {
  const url = variant === 'edgenet' ? EDGENET_ENGINE_URL : ENGINE_URL;
  if (isNode) {
    const {Worker} = await nodeBuiltin('worker_threads');
    if (!storageDir) throw new AspisError('storage directory required in Node.js', 'CONFIG');
    const w = new Worker(url, {workerData: {storageDir}});
    return {
      post: m => w.postMessage(m),
      on: fn => { w.on('message', fn); w.on('error', e => fn({error: String(e?.message || e)})); w.on('exit', c => { if (c !== 0) fn({error: `engine exited with code ${c}`}); }); },
      kill: () => w.terminate(),
    };
  }
  const w = new Worker(url, {type: 'module'});
  return {
    post: m => w.postMessage(m),
    on: fn => { w.onmessage = e => fn(e.data); w.onerror = e => fn({error: e.message || 'engine error'}); },
    kill: () => w.terminate(),
  };
}

export async function runStep(data, {storageDir, variant = 'devnet', onEvent, onApproval, onBgCleanup} = {}) {
  const w = await spawn(storageDir, variant);
  return await new Promise((resolve, reject) => {
    let done = false, started = false;
    const finish = (fn, v) => { if (done) return; done = true; try { w.kill(); } catch {} fn(v); };
    w.on(async msg => {
      if (done || !msg) return;
      if (msg.engine_ready) { if (!started) { started = true; w.post({op: 'flow', ...data}); } return; }
      if (msg.ui || msg.phase || msg.balance_progress) { try { onEvent?.(msg); } catch {} return; }
      if (msg.approval) {
        try { w.post({op: 'signed-approval', ...(await onApproval(msg.approval))}); }
        catch (e) { w.post({op: 'signed-approval', error: String(e?.message || e)}); }
        return;
      }
      const bgCleanup = msg._bg_cleanup;
      if (Object.hasOwn(msg, '_bg_cleanup')) delete msg._bg_cleanup;
      if (msg.error) finish(reject, new AspisError(String(msg.error), 'FLOW', {adapterError: msg.adapter_error || null, result: msg}));
      else {
        finish(resolve, msg);
        if (bgCleanup) {
          if (bgCleanup.kind === 'kora-close' && bgCleanup.relay && bgCleanup.wire_b64) {
            fetch(bgCleanup.relay, {
              method: 'POST',
              headers: {'Content-Type': 'application/json'},
              body: JSON.stringify({jsonrpc: '2.0', id: 1, method: 'signAndSendTransaction', params: {transaction: bgCleanup.wire_b64, signer_key: bgCleanup.kora_signer, respond_after: 'confirmed'}}),
            }).catch(() => {});
          } else if (typeof onBgCleanup === 'function') {
            try { onBgCleanup(bgCleanup); } catch {}
          }
        }
      }
    });
  });
}
