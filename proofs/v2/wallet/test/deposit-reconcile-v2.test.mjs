// node --test test/deposit-reconcile-v2.test.mjs : Defect F1 regression tests for
// synchronous send-failure cleanup, ambiguous transport retention, and blockhash-expiry
// reconciliation (getBlockHeight / lastValidBlockHeight and isBlockhashValid).
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

const src = fs.readFileSync(new URL('../web/deposit-reconcile.js', import.meta.url));
const { shouldClearDepositOnError, reconcilePendingDeposit, clearPendingDepositRecords } =
  await import('data:text/javascript;base64,' + src.toString('base64'));

function makeMemoryBridges(rpcHandler) {
  const pub = new Map();
  const sec = new Map();
  const bridge = {
    load: k => pub.get(k),
    store: (k, v) => pub.set(k, v),
    balanceRpc: (method, params) => rpcHandler(method, params),
  };
  const secretBridge = {
    load: k => sec.get(k),
    store: (k, v) => sec.set(k, v),
  };
  return { bridge, secretBridge, pub, sec };
}

test('F1: shouldClearDepositOnError classifies pre-broadcast and finalized-fail errors vs ambiguous transport', () => {
  assert.equal(shouldClearDepositOnError(Error('simulation rejected: {"err":"Custom"}')), true);
  assert.equal(
    shouldClearDepositOnError(Error('RPC sendTransaction rejected: {"code":-32002,"message":"Custom(1095966778)"}')),
    true
  );
  assert.equal(shouldClearDepositOnError(Error('finalized transaction rejected; retain keys')), true);
  assert.equal(shouldClearDepositOnError(Error('RPC simulateTransaction transport failed')), true);
  assert.equal(shouldClearDepositOnError(Error('deposit signature mismatch')), true);
  assert.equal(shouldClearDepositOnError(Error('sponsored deposit signature invalid')), true);
  assert.equal(shouldClearDepositOnError(Error('wallet changed the deposit: blockhash')), true);

  // Ambiguous post-submission / send-transport errors MUST stay pending until finality or blockhash expiry.
  assert.equal(shouldClearDepositOnError(Error('RPC sendTransaction transport failed')), false);
  assert.equal(shouldClearDepositOnError(Error('unknown transaction outcome; retain keys')), false);
  assert.equal(shouldClearDepositOnError(Error('signature mismatch; retain keys')), false);
});

test('F1: reconcilePendingDeposit keeps blocking before lastValidBlockHeight, then clears after expiry', () => {
  const key = 'v2-r1-pool';
  const skey = 'v2-r1-pool-owner';
  let height = 200;
  const { bridge, secretBridge, pub, sec } = makeMemoryBridges(method => {
    if (method === 'getSignatureStatuses') return { value: [null] };
    if (method === 'getBlockHeight') return height;
    throw Error('unexpected rpc ' + method);
  });
  let heldNotes = [];
  const held = () => heldNotes;
  const setHeld = h => { heldNotes = h; };
  const nid = n => n.commitment;

  pub.set(key + '-deposit-submitted', 'sigDrop1');
  pub.set(key + '-deposit-pending', { sig: 'sigDrop1', blockhash: 'bh1', lastValidBlockHeight: 200 });
  sec.set(skey + '-notes', { input: { commitment: 'cm1', value: 400 } });

  // Exactly at lastValidBlockHeight -> still valid, must refuse retry.
  assert.throws(
    () => reconcilePendingDeposit({ bridge, secretBridge, key, skey, held, setHeld, nid }),
    /^Error: previous shield not yet confirmed; wait and retry$/
  );
  assert.equal(pub.get(key + '-deposit-submitted'), 'sigDrop1');
  assert.deepEqual(heldNotes, []);

  // Block height advances past lastValidBlockHeight -> clear durably and allow retry.
  height = 201;
  const res = reconcilePendingDeposit({ bridge, secretBridge, key, skey, held, setHeld, nid });
  assert.deepEqual(res, { cleared: true, reason: 'blockhash_expired' });
  assert.equal(pub.get(key + '-deposit-submitted'), null);
  assert.equal(pub.get(key + '-deposit-pending'), null);
  assert.equal(sec.get(skey + '-notes'), null);
  assert.deepEqual(heldNotes, []);
});

test('F1: reconcilePendingDeposit falls back to isBlockhashValid when lastValidBlockHeight is absent', () => {
  const key = 'v2-r2-pool';
  const skey = 'v2-r2-pool-owner';
  let valid = true;
  const { bridge, secretBridge, pub, sec } = makeMemoryBridges(method => {
    if (method === 'getSignatureStatuses') return { value: [null] };
    if (method === 'isBlockhashValid') return { value: valid };
    throw Error('unexpected rpc ' + method);
  });
  pub.set(key + '-deposit-submitted', 'sigDrop2');
  pub.set(key + '-deposit-pending', { sig: 'sigDrop2', blockhash: 'bh2', lastValidBlockHeight: null });
  sec.set(skey + '-notes', { input: { commitment: 'cm2', value: 250 } });

  assert.throws(
    () => reconcilePendingDeposit({ bridge, secretBridge, key, skey, held: () => [], setHeld: () => {}, nid: n => n.commitment }),
    /^Error: previous shield not yet confirmed; wait and retry$/
  );
  valid = false;
  const res = reconcilePendingDeposit({ bridge, secretBridge, key, skey, held: () => [], setHeld: () => {}, nid: n => n.commitment });
  assert.deepEqual(res, { cleared: true, reason: 'blockhash_invalid' });
  assert.equal(pub.get(key + '-deposit-submitted'), null);
  assert.equal(pub.get(key + '-deposit-pending'), null);
  assert.equal(sec.get(skey + '-notes'), null);
});

test('F1: finalized success credits held even after lastValidBlockHeight; finalized error clears without crediting', () => {
  const key = 'v2-r3-pool';
  const skey = 'v2-r3-pool-owner';
  let statusObj = { err: null, confirmationStatus: 'finalized' };
  const { bridge, secretBridge, pub, sec } = makeMemoryBridges(method => {
    if (method === 'getSignatureStatuses') return { value: [statusObj] };
    if (method === 'getBlockHeight') return 9999;
    throw Error('unexpected rpc ' + method);
  });
  let heldNotes = [];
  const held = () => heldNotes;
  const setHeld = h => { heldNotes = h; };
  const nid = n => n.commitment;

  pub.set(key + '-deposit-submitted', 'sigOk');
  pub.set(key + '-deposit-pending', { sig: 'sigOk', blockhash: 'bh3', lastValidBlockHeight: 100 });
  sec.set(skey + '-held', []);
  sec.set(skey + '-notes', { input: { commitment: 'cmOk', value: 500 } });

  const r1 = reconcilePendingDeposit({ bridge, secretBridge, key, skey, held, setHeld, nid });
  assert.deepEqual(r1, { cleared: true, reason: 'finalized' });
  assert.deepEqual(heldNotes, [{ commitment: 'cmOk', value: 500 }]);
  assert.equal(pub.get(key + '-deposit-submitted'), null);

  // Finalized on-chain failure clears without crediting notes.
  heldNotes = [];
  statusObj = { err: { InstructionError: [1, { Custom: 1095966778 }] }, confirmationStatus: 'finalized' };
  pub.set(key + '-deposit-submitted', 'sigFail');
  pub.set(key + '-deposit-pending', { sig: 'sigFail', blockhash: 'bh4', lastValidBlockHeight: 100 });
  sec.set(skey + '-notes', { input: { commitment: 'cmFail', value: 400 } });
  const r2 = reconcilePendingDeposit({ bridge, secretBridge, key, skey, held, setHeld, nid });
  assert.deepEqual(r2, { cleared: true, reason: 'failed_on_chain' });
  assert.deepEqual(heldNotes, []);
  assert.equal(pub.get(key + '-deposit-submitted'), null);
  assert.equal(pub.get(key + '-deposit-pending'), null);
  assert.equal(sec.get(skey + '-notes'), null);

  // Legacy record with missing deposit-pending fails closed (never drops unknown tx blindly).
  statusObj = null;
  pub.set(key + '-deposit-submitted', 'sigLegacy');
  assert.throws(
    () => reconcilePendingDeposit({ bridge, secretBridge, key, skey, held, setHeld, nid }),
    /^Error: previous shield not yet confirmed; wait and retry$/
  );
  clearPendingDepositRecords({ bridge, secretBridge, key, skey });
  assert.equal(pub.get(key + '-deposit-submitted'), null);
});
