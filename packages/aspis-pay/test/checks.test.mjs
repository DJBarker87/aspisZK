import test from 'node:test';
import assert from 'node:assert/strict';
import {checkDestinationPaysDelta, WASM_DEST_PAYS_TOLERANCE, balanceDelta, verifyDestinationPays} from '../src/checks.js';
import {SettlementCheckError} from '../src/errors.js';

const before = 600_000_000, credited = 25_000_000, expected = before + credited;

test('WebAssembly tolerance is 5,000,000 lamports (v2-browser-wallet/src/local_payment_v2.rs)', () => assert.equal(WASM_DEST_PAYS_TOLERANCE, 5_000_000));

test('unknown cost: both sides of the 5,000,000-lamport bound', () => {
  assert.equal(checkDestinationPaysDelta({before, after: expected - 5_000_000, credited}).ok, true);
  assert.equal(checkDestinationPaysDelta({before, after: expected - 5_000_001, credited}).ok, false);
  assert.equal(checkDestinationPaysDelta({before, after: expected, credited}).ok, true);
  assert.equal(checkDestinationPaysDelta({before, after: expected + 1, credited}).ok, false);
});

test('known cost requires exact match to measured cost (devnet R17 case: 573,200 lamports)', () => {
  const cost = 573_200;
  assert.equal(checkDestinationPaysDelta({before, after: expected - cost, credited, cost}).ok, true);
  assert.equal(checkDestinationPaysDelta({before, after: expected - cost - 1, credited, cost}).ok, false);
  assert.equal(checkDestinationPaysDelta({before, after: expected - cost + 1, credited, cost}).ok, false);
  // a shortfall the WebAssembly check would accept is refused once the cost is known
  assert.equal(checkDestinationPaysDelta({before, after: expected - 4_000_000, credited}).ok, true);
  assert.equal(checkDestinationPaysDelta({before, after: expected - 4_000_000, credited, cost}).ok, false);
  assert.equal(checkDestinationPaysDelta({before, after: expected + 1, credited, cost}).ok, false);
});

test('inputs are validated', () => {
  assert.throws(() => checkDestinationPaysDelta({before: -1, after: 0, credited: 0}));
  assert.throws(() => checkDestinationPaysDelta({before: 0, after: 0, credited: 0, cost: 1.5}));
});

const tx = (keys, pre, post) => ({transaction: {message: {accountKeys: keys}}, meta: {preBalances: pre, postBalances: post, loadedAddresses: {writable: [], readonly: []}}});

test('balanceDelta reads post - pre for the address', () => {
  assert.equal(balanceDelta(tx(['A', 'D'], [10, 100], [5, 70]), 'D'), -30);
  assert.equal(balanceDelta(tx(['A'], [10], [5]), 'D'), 0);
});

test('verifyDestinationPays: exact credit and measured cost', async () => {
  const D = 'Dest';
  const txs = {
    fund: tx(['Dest', 'Sess'], [before, 0], [before - 480_005_000, 480_000_000]),
    verify: tx(['Sess', 'Dest'], [480_000_000, before - 480_005_000], [479_000_000, before - 480_005_000 + credited]),
    sweep: tx(['Sess', 'Dest'], [479_431_800, before - 480_005_000 + credited], [0, before - 480_005_000 + credited + 479_431_800]),
  };
  const getTx = async s => txs[s];
  const after = before - 480_005_000 + credited + 479_431_800;
  const r = await verifyDestinationPays({destination: D, amountLamports: credited, before, after, outcome: {fund_sig: 'fund', verify_sig: 'verify', sweep_sig: 'sweep'}, getTx});
  assert.equal(r.ok, true);
  assert.equal(r.cost, 573_200);
  await assert.rejects(verifyDestinationPays({destination: D, amountLamports: credited, before, after: after - 1, outcome: {fund_sig: 'fund', verify_sig: 'verify', sweep_sig: 'sweep'}, getTx}), SettlementCheckError);
  await assert.rejects(verifyDestinationPays({destination: D, amountLamports: credited + 1, before, after, outcome: {fund_sig: 'fund', verify_sig: 'verify', sweep_sig: 'sweep'}, getTx}), /settlement credited/);
});
