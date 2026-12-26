import init, {
  c1_subtrees_range,
  c2_subtrees_range,
  folded_subtrees_range,
} from './pkg/v2_browser_wallet.js';

const CTRL_PHASE = 0;
const CTRL_GEN = 1;
const CTRL_NEXT = 2;
const CTRL_TOTAL = 3;
const CTRL_CHUNK = 4;
const CTRL_DONE = 5;
const CTRL_ERR = 6;
const CTRL_JOB_LEN = 7;

const SALT_OFFSET = 64;
const OUT_OFFSET = 96;
const TOP_LEAVES_BYTES = 8192 * 32; // 262,144
const JOB_OFFSET = OUT_OFFSET + TOP_LEAVES_BYTES; // 262,240

let started = false;

self.onmessage = async ({ data }) => {
  if (started || data?.op !== 'init') return;
  started = true;
  const { module, sab } = data;
  const ctrl = new Int32Array(sab, 0, 16);
  const saltView = new Uint8Array(sab, SALT_OFFSET, 32);
  const outView = new Uint8Array(sab, OUT_OFFSET, TOP_LEAVES_BYTES);
  try {
    await init({ module_or_path: module });
    postMessage({ ready: true });
  } catch (err) {
    Atomics.store(ctrl, CTRL_ERR, 1);
    Atomics.add(ctrl, CTRL_DONE, 1);
    Atomics.notify(ctrl, CTRL_DONE, 1);
    postMessage({ error: String(err) });
    return;
  }

  let seenGen = Atomics.load(ctrl, CTRL_GEN);
  while (true) {
    while (Atomics.load(ctrl, CTRL_GEN) === seenGen) {
      if (Atomics.load(ctrl, CTRL_PHASE) === 99) return;
      Atomics.wait(ctrl, CTRL_GEN, seenGen);
    }
    seenGen = Atomics.load(ctrl, CTRL_GEN);
    const phase = Atomics.load(ctrl, CTRL_PHASE);
    if (phase === 99) return;
    try {
      const total = Atomics.load(ctrl, CTRL_TOTAL);
      const chunk = Atomics.load(ctrl, CTRL_CHUNK);
      const jobLen = Atomics.load(ctrl, CTRL_JOB_LEN);
      const salt = saltView.slice();
      const job = new Uint8Array(sab, JOB_OFFSET, jobLen).slice();
      while (true) {
        const start = Atomics.add(ctrl, CTRL_NEXT, chunk);
        if (start >= total) break;
        const end = Math.min(start + chunk, total);
        if (phase === 1) {
          const res = c1_subtrees_range(job, salt, start, end);
          outView.set(res, start * 4 * 32);
        } else if (phase === 2) {
          const res = c2_subtrees_range(job, salt, start, end);
          outView.set(res, start * 4 * 32);
        } else if (phase === 3) {
          const res = folded_subtrees_range(job, salt, start, end);
          outView.set(res, start * 32);
        } else {
          throw new Error(`unknown prover phase ${phase}`);
        }
      }
    } catch (_err) {
      Atomics.store(ctrl, CTRL_ERR, 1);
    } finally {
      Atomics.add(ctrl, CTRL_DONE, 1);
      Atomics.notify(ctrl, CTRL_DONE, 1);
    }
  }
};
