import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {AspisWallet, Keypair, MlDsa44Keypair, devnet, edgenet} from '../src/index.js';
import {check} from '../scripts/vendor.mjs';
import {sdkStep, NEW_ADDRESS_LOOKAHEAD} from '../wallet/sdk-steps.js';
import {loadWasm} from '../src/wasm.js';

const rpcUrl = 'https://rpc.invalid/';
const storage = () => fs.mkdtempSync(path.join(os.tmpdir(), 'aspis-pay-w-'));
const make = seed => AspisWallet.create({rpcUrl, storage: storage(), seed});

test('vendored browser wallet files match their sources (byte copies; flow-worker.js = source + recorded patches)', () => {
  const r = check();
  assert.deepEqual(r.problems, []);
  assert.equal(r.ok, true);
});

test('flow-worker stores the session seed before the funding signature is requested', () => {
  const src = fs.readFileSync(new URL('../wallet/flow-worker.js', import.meta.url), 'utf8');
  const persist = src.indexOf("secretBridge.store(skey+'-self-session',{seed:sessionSeedHex");
  const fund = src.indexOf("await signature({kind:'self-submit-fund'");
  const clear = src.indexOf("secretBridge.store(skey+'-self-session',null)", fund);
  assert.ok(persist > 0 && fund > persist && clear > fund);
});

test('random wallet: 24-word phrase; restore, FVK and IVK watch-only wallets show the same address', async () => {
  const {wallet, backupPhrase} = await make({mode: 'random'});
  assert.equal(backupPhrase.split(' ').length, 24);
  assert.ok(wallet.address().startsWith('aspis1'));
  const restored = await AspisWallet.restore({rpcUrl, storage: storage(), seed: {mode: 'phrase', phrase: backupPhrase}});
  assert.equal(restored.address(), wallet.address());
  const fvk = await wallet.exportFullViewingKey(), ivk = await wallet.exportIncomingViewingKey();
  assert.ok(fvk.startsWith('aspisfvk2:') && ivk.startsWith('aspisivk2:'));
  for (const key of [fvk, ivk]) {
    const watch = (await make({mode: 'viewingKey', key})).wallet;
    assert.equal(watch.watchOnly, true);
    assert.equal(watch.address(), wallet.address());
    await assert.rejects(watch.deposit({amount: 1, signer: await Keypair.generate()}), e => e.code === 'WATCH_ONLY');
    await assert.rejects(watch.exportFullViewingKey(), e => e.code === 'WATCH_ONLY');
  }
  const watch = (await make({mode: 'viewingKey', key: fvk})).wallet;
  const a0 = await watch.newAddress(), a1 = await watch.newAddress();
  assert.deepEqual([a0.index, a1.index], [0, 1]);
  assert.notEqual(a0.address, a1.address);
});

test('password mode: deterministic signer + password gives the same wallet; weak passwords refused', async () => {
  const kp = await Keypair.fromSeed(new Uint8Array(32).fill(5));
  const password = await AspisWallet.generatePassword(6);
  const a = (await make({mode: 'password', signer: kp, password})).wallet;
  const b = (await make({mode: 'password', signer: kp, password})).wallet;
  assert.equal(a.address(), b.address());
  const other = (await make({mode: 'password', signer: await Keypair.fromSeed(new Uint8Array(32).fill(6)), password})).wallet;
  assert.notEqual(other.address(), a.address());
  await assert.rejects(make({mode: 'password', signer: kp, password: 'hunter2'}), e => e.code === 'PASSWORD');
});

test('configuration checks', async () => {
  await assert.rejects(AspisWallet.create({rpcUrl: 'http://rpc.example/', storage: storage()}), e => e.code === 'CONFIG');
  await assert.rejects(AspisWallet.create({rpcUrl}), e => e.code === 'CONFIG');
  await assert.rejects(AspisWallet.create({rpcUrl, storage: storage(), maxRelayerFee: -3}), e => e.code === 'CONFIG');
  await assert.rejects(AspisWallet.create({rpcUrl, storage: storage(), deployment: edgenet.sol, seed: {mode: 'password', signer: await Keypair.generate(), password: 'abandon ability able about above absent'}}), e => e.code === 'CONFIG');
});

test('Edgenet wallet: random + phrase restore, default relayer, FVK, and ML-DSA-44 keypair', async () => {
  const {wallet, backupPhrase} = await AspisWallet.create({rpcUrl, storage: storage(), deployment: edgenet.sol});
  assert.equal(wallet.cluster, 'edgenet');
  assert.equal(backupPhrase.split(' ').length, 24);
  assert.ok(wallet.address().startsWith('aspis1'));
  assert.deepEqual(await wallet.relayers(), ['https://aspis.djbmaths.uk/relay/edgenet']);
  const restored = await AspisWallet.restore({rpcUrl, storage: storage(), deployment: edgenet.sol, seed: {mode: 'phrase', phrase: backupPhrase}});
  assert.equal(restored.address(), wallet.address());
  const fvk = await wallet.exportFullViewingKey();
  assert.ok(fvk.startsWith('aspisfvk2:'));
  const kp = await MlDsa44Keypair.fromSeed(new Uint8Array(32).fill(11));
  assert.equal(kp.scheme, 'ml-dsa-44');
  assert.ok(kp.address.length >= 32);
  assert.deepEqual(kp.toSeedArray().length, 32);
});

test('withdraw modes: payFromWallet needs acknowledgeLinkage; destinationPays needs the destination as signer', async () => {
  const {wallet} = await make({mode: 'random'});
  const payer = await Keypair.generate(), dest = await Keypair.generate();
  await assert.rejects(wallet.withdraw({to: dest.address, amount: 5, mode: 'payFromWallet', signer: payer}), e => e.code === 'LINKAGE_NOT_ACKNOWLEDGED');
  await assert.rejects(wallet.withdraw({to: dest.address, amount: 5, mode: 'payFromWallet', signer: payer, acknowledgeLinkage: 'yes'}), e => e.code === 'LINKAGE_NOT_ACKNOWLEDGED');
  await assert.rejects(wallet.withdraw({to: dest.address, amount: 5, mode: 'destinationPays', signer: payer}), e => e.code === 'SIGNER_INVALID');
  await assert.rejects(wallet.withdraw({to: dest.address, amount: 5, mode: 'bogus'}), e => e.code === 'CONFIG');
  await assert.rejects(wallet.withdraw({to: dest.address, amount: 0}), e => e.code === 'AMOUNT');
  await assert.rejects(wallet.pay({to: dest.address, amount: 5}), e => e.code === 'ADDRESS');
  await assert.rejects(wallet.pay({to: wallet.address(), amount: 2 ** 30}), e => e.code === 'AMOUNT');
  const {wallet: splW} = await AspisWallet.create({rpcUrl, storage: storage(), deployment: devnet.spl});
  await assert.rejects(splW.deposit({amount: 5, signer: payer, sourceTokenAccount: dest.address}), e => e.code === 'SPL');
  await assert.rejects(splW.deposit({amount: 5, signer: payer, feePayer: payer, sourceTokenAccount: dest.address}), e => e.code === 'SPL');
});

test('relayer list: defaults per cluster, set, reset', async () => {
  const {wallet} = await make({mode: 'random'});
  assert.deepEqual(await wallet.relayers(), ['https://aspis.djbmaths.uk/relay/devnet']);
  assert.deepEqual(await wallet.setRelayers(['https://r.example/', 'https://r.example']), ['https://r.example']);
  await assert.rejects(wallet.setRelayers(['http://plain.example']), e => e.code === 'CONFIG');
  assert.deepEqual(await wallet.resetDefaultRelayers(), ['https://aspis.djbmaths.uk/relay/devnet']);
});

test('worker step new-address: shares the deposit counter and stops inside the scan window', async () => {
  const w = await loadWasm();
  const master = w.keys_account_master(w.keys_new_master(), 0);
  const store = new Map();
  const ctx = {
    identity: {master}, splitPool: devnet.sol.pool_account, splitDom: devnet.sol.domain, skey: 'k',
    secretBridge: {load: k => store.get(k), store: (k, v) => store.set(k, v)},
    nextAddress: () => Number(store.get('k-next-address')) || 1,
    scanSaved: () => ({high_water: 0}),
  };
  const first = await sdkStep.run('new-address', ctx);
  assert.equal(first.index, 1);
  assert.equal(first.address, JSON.parse(w.keys_identity_split(master, devnet.sol.pool_account, devnet.sol.domain, 1)).address);
  for (let i = 2; i <= NEW_ADDRESS_LOOKAHEAD; i++) assert.equal((await sdkStep.run('new-address', ctx)).index, i);
  await assert.rejects(sdkStep.run('new-address', ctx), /unused/);
  assert.equal((await sdkStep.run('recover-session', ctx)).recovered, false);
});
