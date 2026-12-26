import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';

const workerPath = process.env.FLOW_WORKER_JS
  ? path.resolve(process.env.FLOW_WORKER_JS)
  : path.resolve('v2-browser-wallet/web/flow-worker.js');

const FORBIDDEN = [
  'attempt',
  'proof_seconds',
  'step_seconds',
  'phase_ms',
  'c1_ms',
  'c2_ms',
  'folded_ms',
  'change_salt',
  'nullifier_key',
  'xwing_seed',
  'change_key',
  'refund_destination',
  'verify_sig',
  'nullifier',
  'request',
];

test('flow-receipt payload excludes attempt index and durations while local UI keeps them', () => {
  const src = fs.readFileSync(workerPath, 'utf8');
  const start = src.indexOf('const receiptOutcome={');
  assert.ok(start >= 0, 'receiptOutcome block missing');
  const end = src.indexOf('};', start);
  assert.ok(end > start, 'receiptOutcome terminator missing');
  const block = src.slice(start, end + 2);
  for (const key of FORBIDDEN) {
    const re = new RegExp(`\\b${key}\\b`);
    assert.equal(re.test(block), false, `receiptOutcome must not contain ${key}:\n${block}`);
  }
  // Confirm the fetch('flow-receipt', ...) body only transmits run, role, step, outcome, journal.
  const fetchIdx = src.indexOf("fetch('flow-receipt'");
  assert.ok(fetchIdx >= 0, 'flow-receipt fetch missing');
  const fetchBlock = src.slice(fetchIdx, src.indexOf('});', fetchIdx) + 3);
  assert.ok(
    fetchBlock.includes("JSON.stringify({run:data.run,role:data.role,step:data.step,outcome:receiptOutcome,journal:''})"),
    `unexpected flow-receipt fetch body:\n${fetchBlock}`,
  );
  // Confirm local UI and postMessage still expose attempt and durations on-device.
  assert.ok(src.includes("ui({t:'stage',id:'prove',state:'done',seconds:proof_seconds});"));
  assert.ok(src.includes('postMessage({...publicOutcome,'));
  assert.ok(src.includes('step_seconds,'));
  assert.ok(src.includes('attempt,'));
  assert.ok(src.includes('proof_seconds,'));
});
