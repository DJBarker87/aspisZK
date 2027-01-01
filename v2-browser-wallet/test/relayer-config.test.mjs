import assert from 'node:assert/strict';
import test from 'node:test';
import {
  DEFAULT_MAX_RELAYER_FEE,
  DEFAULT_RELAYERS_BY_CLUSTER,
  DEVNET_GENESIS,
  EDGENET_GENESIS,
  MAINNET_GENESIS,
  PRIVACY_SELF_SUBMIT_NOTE,
  WITHDRAWAL_LINKAGE_WARNING,
  defaultRelayersForConfig,
  detectClusterKey,
  loadLinkedAddresses,
  loadRelayerPrefs,
  normalizeRelayerUrl,
  parseRelayerList,
  recordLinkedAddress,
  resolveSubmissionTarget,
  saveRelayerPrefs,
  shouldShowWithdrawalLinkageWarning,
} from '../web/relayer-config.js';

function memStorage() {
  const m = new Map();
  return {
    getItem: k => (m.has(k) ? m.get(k) : null),
    setItem: (k, v) => { m.set(k, String(v)); },
    removeItem: k => { m.delete(k); },
  };
}

test('normalizeRelayerUrl allows HTTPS, loopback HTTP, and same-origin paths only', () => {
  assert.equal(normalizeRelayerUrl('https://aspis.djbmaths.uk/relay/devnet/'), 'https://aspis.djbmaths.uk/relay/devnet');
  assert.equal(normalizeRelayerUrl('http://127.0.0.1:29611/'), 'http://127.0.0.1:29611');
  assert.equal(normalizeRelayerUrl('http://localhost:8080'), 'http://localhost:8080');
  assert.equal(normalizeRelayerUrl('/relay/'), '/relay');
  assert.equal(normalizeRelayerUrl('http://example.org/relay'), null);
  assert.equal(normalizeRelayerUrl('//evil.example'), null);
  assert.equal(normalizeRelayerUrl('javascript:alert(1)'), null);
});

test('parseRelayerList deduplicates and reports invalid entries', () => {
  const r = parseRelayerList('# comment\nhttps://a.example.org/\nhttp://127.0.0.1:29611, https://a.example.org\nhttp://insecure.example');
  assert.deepEqual(r.urls, ['https://a.example.org', 'http://127.0.0.1:29611']);
  assert.deepEqual(r.invalid, ['http://insecure.example']);
});

test('built-in relayer defaults populate devnet and Edgenet Kora endpoints and leave mainnet empty', () => {
  assert.equal(detectClusterKey({ deployment: { genesis_hash: DEVNET_GENESIS } }), 'devnet');
  assert.equal(detectClusterKey({ deployment: { genesis_hash: EDGENET_GENESIS } }), 'edgenet');
  assert.equal(detectClusterKey({ deployment: { genesis_hash: MAINNET_GENESIS } }), 'mainnet');
  assert.deepEqual(defaultRelayersForConfig({ cluster: 'devnet' }), ['https://aspis.djbmaths.uk/relay/devnet']);
  assert.deepEqual(defaultRelayersForConfig({ cluster: 'edgenet' }), ['https://aspis.djbmaths.uk/relay/edgenet']);
  assert.deepEqual(defaultRelayersForConfig({ cluster: 'mainnet' }), []);
  assert.deepEqual(defaultRelayersForConfig({ deployment: { genesis_hash: MAINNET_GENESIS } }), []);
  assert.deepEqual(DEFAULT_RELAYERS_BY_CLUSTER.mainnet, []);
  assert.match(PRIVACY_SELF_SUBMIT_NOTE, /paying address is visible on chain/i);
  assert.match(WITHDRAWAL_LINKAGE_WARNING, /publicly linked to the address you withdraw to/i);
});

test('loadRelayerPrefs defaults to Automatic mode and honours user storage and query overrides', () => {
  const st = memStorage();
  const devPref = loadRelayerPrefs(st, { cluster: 'devnet' }, null);
  assert.deepEqual(devPref.urls, ['https://aspis.djbmaths.uk/relay/devnet']);
  assert.equal(devPref.mode, 'auto');
  assert.equal(devPref.withdrawalFeeChoice, 'relayer');

  const mainPref = loadRelayerPrefs(st, { cluster: 'mainnet' }, null);
  assert.deepEqual(mainPref.urls, []);
  assert.equal(mainPref.mode, 'auto');

  saveRelayerPrefs(st, { urls: ['https://r1.example.org', 'https://r2.example.org'], mode: 'auto', withdrawalFeeChoice: 'destination' });
  const loaded = loadRelayerPrefs(st, { cluster: 'devnet' }, null);
  assert.deepEqual(loaded.urls, ['https://r1.example.org', 'https://r2.example.org']);
  assert.equal(loaded.withdrawalFeeChoice, 'destination');

  const qOverride = loadRelayerPrefs(st, { cluster: 'devnet' }, new URLSearchParams('relayers=&relayer=1'));
  assert.deepEqual(qOverride.urls, []);
  assert.equal(qOverride.mode, 'auto');
});

test('withdrawal linkage warning appears only for depositing or known linked addresses', () => {
  const st = memStorage();
  recordLinkedAddress(st, 'DepositorWalletA');
  const linked = loadLinkedAddresses(st);
  assert.deepEqual(linked, ['DepositorWalletA']);
  assert.equal(shouldShowWithdrawalLinkageWarning({ feePayer: 'DepositorWalletA', knownLinkedAddresses: linked }), true);
  assert.equal(shouldShowWithdrawalLinkageWarning({ feePayer: 'UnrelatedDestB', knownLinkedAddresses: linked }), false);
  assert.equal(shouldShowWithdrawalLinkageWarning({ feePayer: 'UnrelatedPayerC', knownLinkedAddresses: linked }), false);
});

test('resolveSubmissionTarget picks the cheapest responsive relayer and detects Kora vs relayer_v2', async () => {
  const mockFetch = async url => {
    if (url.startsWith('https://dead.example.org')) throw new Error('ECONNREFUSED');
    if (url.startsWith('https://expensive.example.org')) {
      return {
        ok: true,
        status: 200,
        json: async () => ({
          payout_account: 'ExpensivePayout1111111111111111111111111111',
          fee_table: [[1, 25, 30]],
        }),
      };
    }
    if (url.startsWith('https://kora-cheap.example.org')) {
      return {
        ok: true,
        status: 200,
        json: async () => ({
          payout_account: 'KoraPayout111111111111111111111111111111111',
          kora_signer: 'KoraSigner111111111111111111111111111111111',
          mode: 'kora-paid',
          protocol: 'kora',
          tx_version: 1,
          fee_table: [[1, 10, 12]],
        }),
      };
    }
    if (url.startsWith('https://cheap-wd.example.org')) {
      return {
        ok: true,
        status: 200,
        json: async () => ({
          payout_account: 'CheapWdPayout111111111111111111111111111111',
          kora_signer: 'CheapWdSigner111111111111111111111111111111',
          protocol: 'kora',
          fee_table: [[1, 15, 8]],
        }),
      };
    }
    return { ok: false, status: 503 };
  };

  const res = await resolveSubmissionTarget({
    relayers: [
      'https://dead.example.org',
      'https://expensive.example.org',
      'https://kora-cheap.example.org',
      'https://cheap-wd.example.org',
    ],
    mode: 'auto',
    assetId: 1,
    kind: 'payment',
    fetchImpl: mockFetch,
  });
  assert.equal(res.mode, 'relayer');
  assert.equal(res.fallback, false);
  assert.equal(res.relay.base, 'https://kora-cheap.example.org');
  assert.equal(res.relay.protocol, 'kora');
  assert.equal(res.relay.transfer, 10);
  assert.equal(res.cheapestWithdrawal.base, 'https://cheap-wd.example.org');
  assert.equal(res.cheapestWithdrawal.withdrawal, 8);
  assert.equal(res.responsive.length, 3);
  assert.equal(res.tried.length, 4);
});

test('resolveSubmissionTarget falls back to self-submission when all relayers fail', async () => {
  const res = await resolveSubmissionTarget({
    relayers: ['https://r1.example.org', 'https://r2.example.org'],
    mode: 'auto',
    assetId: 1,
    fetchImpl: async () => ({ ok: false, status: 502 }),
  });
  assert.equal(res.mode, 'self');
  assert.equal(res.relay, null);
  assert.equal(res.fallback, true);
  assert.equal(res.tried.length, 2);
});

test('resolveSubmissionTarget enforces default 50-unit relayer fee cap', async () => {
  assert.equal(DEFAULT_MAX_RELAYER_FEE, 50);
  const mockFetch = async url => ({
    ok: true,
    status: 200,
    json: async () => ({
      payout_account: 'ExpensivePayout1111111111111111111111111111',
      fee_table: [[1, url.includes('over') ? 51 : 50, url.includes('over') ? 51 : 50]],
    }),
  });
  const over = await resolveSubmissionTarget({
    relayers: ['https://over.example.org'],
    mode: 'auto',
    assetId: 1,
    kind: 'payment',
    fetchImpl: mockFetch,
  });
  assert.equal(over.mode, 'self');
  assert.equal(over.fallback, true);
  assert.equal(over.feeCapExceeded, true);
  assert.equal(over.cap, 50);
  assert.equal(over.relay, null);
  assert.equal(over.responsive.length, 1);

  const atCap = await resolveSubmissionTarget({
    relayers: ['https://over.example.org', 'https://exact.example.org'],
    mode: 'auto',
    assetId: 1,
    kind: 'payment',
    fetchImpl: mockFetch,
  });
  assert.equal(atCap.mode, 'relayer');
  assert.equal(atCap.feeCapExceeded, false);
  assert.equal(atCap.relay.base, 'https://exact.example.org');
  assert.equal(atCap.relay.transfer, 50);
});
