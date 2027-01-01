import test from 'node:test';
import assert from 'node:assert/strict';
import {selectRelayer, chooseRelayer, DEFAULT_MAX_RELAYER_FEE, checkMaxRelayerFee} from '../src/relayers.js';
import {RelayerFeeTooHighError, NoRelayerError} from '../src/errors.js';

const r = (index, transfer, withdrawal, base = `https://r${index}.example`) => ({index, base, transfer, withdrawal, protocol: 'kora', payout: 'P'});

test('default cap is 50 units', () => assert.equal(DEFAULT_MAX_RELAYER_FEE, 50));

test('cheapest relayer within the cap is chosen; ties by list order', () => {
  const res = {responsive: [r(0, 30, 30), r(1, 12, 40), r(2, 12, 5)]};
  assert.equal(selectRelayer(res, {kind: 'payment', maxRelayerFee: 25}).relay.index, 1);
  assert.equal(selectRelayer(res, {kind: 'withdrawal', maxRelayerFee: 25}).relay.index, 2);
});

test('a relayer exactly at the cap qualifies, one unit above does not', () => {
  assert.equal(selectRelayer({responsive: [r(0, 25, 25)]}, {maxRelayerFee: 25}).relay.index, 0);
  const e = selectRelayer({responsive: [r(0, 26, 26)]}, {maxRelayerFee: 25}).error;
  assert.ok(e instanceof RelayerFeeTooHighError);
  assert.equal(e.code, 'RELAYER_FEE_TOO_HIGH');
  assert.deepEqual(e.offers, [{base: 'https://r0.example', fee: 26}]);
});

test('the only responsive relayer cannot set an arbitrary fee', () => {
  const e = selectRelayer({responsive: [r(0, 1_000_000, 1_000_000)]}, {maxRelayerFee: DEFAULT_MAX_RELAYER_FEE}).error;
  assert.ok(e instanceof RelayerFeeTooHighError);
});

test('no responsive relayer gives NoRelayerError; Infinity disables the cap', () => {
  assert.ok(selectRelayer({responsive: [], tried: [{base: 'x', ok: false}]}).error instanceof NoRelayerError);
  assert.equal(selectRelayer({responsive: [r(0, 10 ** 9, 0)]}, {maxRelayerFee: Infinity}).relay.index, 0);
});

test('cap must be a non-negative integer or Infinity', () => {
  assert.throws(() => checkMaxRelayerFee(-1));
  assert.throws(() => checkMaxRelayerFee(1.5));
  assert.equal(checkMaxRelayerFee(0), 0);
});

test('chooseRelayer probes /fees through the browser wallet resolver and applies the cap', async () => {
  const fees = {
    'https://a.example/fees': {payout_account: 'PA', fee_table: [[1, 40, 40]], protocol: 'kora', kora_signer: 'KA'},
    'https://b.example/fees': {payout_account: 'PB', fee_table: [[1, 10, 10]], protocol: 'kora', kora_signer: 'KB'},
    'https://c.example/fees': null,
  };
  const fetchImpl = async url => (fees[url] ? {ok: true, status: 200, json: async () => fees[url]} : {ok: false, status: 503});
  const c = await chooseRelayer({relayers: ['https://a.example', 'https://b.example', 'https://c.example'], kind: 'payment', assetId: 1, maxRelayerFee: 25, fetchImpl});
  assert.equal(c.relay.base, 'https://b.example');
  assert.equal(c.relay.protocol, 'kora');
  const c2 = await chooseRelayer({relayers: ['https://a.example'], kind: 'withdrawal', assetId: 1, maxRelayerFee: 25, fetchImpl});
  assert.ok(c2.error instanceof RelayerFeeTooHighError);
  const c3 = await chooseRelayer({relayers: ['https://c.example'], kind: 'payment', assetId: 1, maxRelayerFee: 25, fetchImpl});
  assert.ok(c3.error instanceof NoRelayerError);
});
