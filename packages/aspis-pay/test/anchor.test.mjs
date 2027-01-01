import test from 'node:test';
import assert from 'node:assert/strict';
import {checkpointState, txEvents, PoolAnchor} from '../src/anchor.js';
import {base58, un58} from '../wallet/ordinary.js';
import {CheckpointPendingError} from '../src/errors.js';

const MASTER = '9CFPBaMvnLsZwaThsAH44PMZ39RCJqGmTSF5jXvqpxJG', POOL = 'HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4';
const putU64 = (b, at, v) => new DataView(b.buffer).setBigUint64(at, BigInt(v), true);
function master(next, has, last) {
  const b = new Uint8Array(384); b.set([0x41, 0x53, 0x4d, 0x38, 5]); putU64(b, 40, next); b[49] = has ? 1 : 0;
  last.forEach((v, i) => putU64(b, 320 + 8 * i, v)); return b;
}
function lane(i, seq, m = MASTER) {
  const b = new Uint8Array(928); b.set(new TextEncoder().encode('ASPF24L1')); b[8] = 3; b[9] = i; b.set(un58(m), 40); putU64(b, 80, seq); return b;
}

test('checkpoint ready only when every lane equals its checkpointed sequence', () => {
  const last = [3, 0, 1, 0, 0, 2, 0, 0];
  const s = checkpointState(master(7, true, last), last.map((v, i) => lane(i, v)), MASTER);
  assert.deepEqual([s.ready, s.checkpoint, s.covered], [true, 6, 6]);
  const s2 = checkpointState(master(7, true, last), last.map((v, i) => lane(i, i === 5 ? 3 : v)), MASTER);
  assert.equal(s2.ready, false);
  assert.equal(checkpointState(master(0, false, last), last.map((v, i) => lane(i, v)), MASTER).ready, false);
});

test('layout checks refuse a foreign lane or a bad master', () => {
  const last = [0, 0, 0, 0, 0, 0, 0, 0];
  assert.throws(() => checkpointState(master(1, true, last), last.map((v, i) => lane(i, v, POOL)), MASTER), /lane 0/);
  const bad = master(1, true, last); bad[4] = 4;
  assert.throws(() => checkpointState(bad, last.map((v, i) => lane(i, v)), MASTER), /master/);
});

test('txEvents takes AS2D and 433-byte ASQ24V01 Pool instructions on the master, in order', () => {
  const as2d = new Uint8Array(40); as2d.set([0x41, 0x53, 0x32, 0x44]);
  const asq = new Uint8Array(433); asq.set(new TextEncoder().encode('ASQ24V01'));
  const other = new Uint8Array(10); other.set([0x41, 0x53, 0x32, 0x43]);
  const tx = {meta: {err: null, loadedAddresses: {writable: [], readonly: []}}, transaction: {message: {accountKeys: [POOL, MASTER, 'noop'], instructions: [
    {programIdIndex: 2, accounts: [1], data: base58(as2d)},
    {programIdIndex: 0, accounts: [1], data: base58(asq)},
    {programIdIndex: 0, accounts: [1], data: base58(other)},
    {programIdIndex: 0, accounts: [1], data: base58(as2d)},
  ]}}};
  const ev = txEvents(tx, POOL, MASTER);
  assert.equal(ev.length, 2);
  assert.ok(ev[0].startsWith('41535132')); // 'ASQ2'
  assert.ok(ev[1].startsWith('41533244'));
  assert.deepEqual(txEvents({...tx, meta: {...tx.meta, err: {x: 1}}}, POOL, MASTER), []);
});

test('waitForCheckpoint gives up with CheckpointPendingError after the wait', async () => {
  const a = new PoolAnchor({rpc: null, deployment: {}, cache: null});
  a.state = async () => ({ready: false, live: [], last: []});
  await assert.rejects(a.waitForCheckpoint({waitMs: 30, intervalMs: 10}), CheckpointPendingError);
  let n = 0; a.state = async () => ({ready: ++n >= 3, checkpoint: 4, covered: 5});
  const s = await a.waitForCheckpoint({waitMs: 1000, intervalMs: 5});
  assert.equal(s.checkpoint, 4);
});

test('waitForCheckpoint with notePosition proceeds past newer uncheckpointed notes', async () => {
  const a = new PoolAnchor({rpc: null, deployment: {}, cache: null});
  const last = [3, 0, 1, 0, 0, 2, 0, 0];
  const live = [3, 1, 1, 0, 0, 5, 0, 0];
  a.state = async () => ({
    ready: false,
    has: true,
    checkpoint: 9,
    covered: 6,
    coveredLive: 10,
    live,
    last,
    covers: (lane, idx) => last[lane] > idx,
  });
  // Note at (lane 5, index 1) is covered even though lane 5 has live=5 and lane 1 has live=1.
  const ok = await a.waitForCheckpoint({waitMs: 50, intervalMs: 10, notePosition: {lane: 5, index: 1}});
  assert.equal(ok.checkpoint, 9);
  assert.equal(ok.coveredLive, 10);
  // Note at (lane 5, index 2) is NOT covered yet -> CheckpointPendingError after timeout.
  await assert.rejects(
    a.waitForCheckpoint({waitMs: 30, intervalMs: 10, notePosition: {lane: 5, index: 2}}),
    CheckpointPendingError,
  );
});

test('events are fetched oldest first and cached', async () => {
  const as2d = n => { const d = new Uint8Array(12); d.set([0x41, 0x53, 0x32, 0x44, n]); return base58(d); };
  const txs = {s1: as2d(1), s2: as2d(2), s3: as2d(3)};
  let calls = 0;
  const rpc = async (m, p) => {
    calls++;
    if (m === 'getSignaturesForAddress') return (p[1].until ? [] : [{signature: 's3', err: null}, {signature: 'sx', err: {e: 1}}, {signature: 's2', err: null}, {signature: 's1', err: null}]);
    return {meta: {err: null}, transaction: {message: {accountKeys: [POOL, MASTER], instructions: [{programIdIndex: 0, accounts: [1], data: txs[p[0]]}]}}};
  };
  const store = new Map();
  const cache = {get: async k => store.get(k), set: async (k, v) => store.set(k, v)};
  const a = new PoolAnchor({rpc, deployment: {pool: POOL, pool_account: MASTER}, cache});
  const ev = await a.events(3);
  assert.deepEqual(ev.map(e => e.slice(8, 10)), ['01', '02', '03']);
  const before = calls;
  assert.equal((await a.events(2)).length, 2);
  assert.equal(calls, before);
});
