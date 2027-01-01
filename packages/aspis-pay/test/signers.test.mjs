import test from 'node:test';
import assert from 'node:assert/strict';
import {Keypair, MlDsa44Keypair, ML_DSA_44_TYPED_SIG_LEN, normalizeSigner, parseWire, messageSigners, signedView} from '../src/signers.js';
import {loadWasm} from '../src/wasm.js';
import {transferMessage, checkedSigned, checkedDeposit, concat, unhex} from '../wallet/ordinary.js';

const BH = '11111111111111111111111111111111';

async function setup() {
  const w = await loadWasm();
  const kp = await Keypair.fromSeed(new Uint8Array(32).fill(7));
  const msg = transferMessage(kp.address, (await Keypair.fromSeed(new Uint8Array(32).fill(8))).address, 1000, BH);
  return {w, kp, msg};
}

async function roundTrip(signer, kp, msg, w) {
  const s = normalizeSigner(signer);
  assert.equal(s.address, kp.address);
  const out = await s.sign(msg);
  return {kind: s.kind, ...checkedSigned(signedView(out.message, out.signatures), msg, kp.address, w.bridge_verify)};
}

test('Keypair: seed, 64-byte secret key, address', async () => {
  const {kp} = await setup();
  const again = await Keypair.fromSecretKey(kp.toSecretKeyArray());
  assert.equal(again.address, kp.address);
  await assert.rejects(Keypair.fromSecretKey([...kp.toSecretKeyArray().slice(0, 32), ...new Array(32).fill(1)]));
  assert.equal(JSON.stringify(kp), JSON.stringify({address: kp.address}));
});

test('message parsing', async () => {
  const {kp, msg} = await setup();
  assert.deepEqual(messageSigners(msg), [kp.address]);
  const wire = concat([1], new Uint8Array(64).fill(9), msg);
  const p = parseWire(wire);
  assert.equal(p.signatures.length, 1);
  assert.deepEqual(p.message, msg);
});

test('@solana/kit TransactionPartialSigner shape (Keypair itself)', async () => {
  const {w, kp, msg} = await setup();
  const r = await roundTrip(kp, kp, msg, w);
  assert.equal(r.kind, 'kit-partial');
});

test('@solana/kit TransactionModifyingSigner shape', async () => {
  const {w, kp, msg} = await setup();
  const signer = {address: kp.address, async modifyAndSignTransactions(txs) { return Promise.all(txs.map(async t => ({...t, signatures: {...t.signatures, [kp.address]: await kp.signBytes(t.messageBytes)}}))); }};
  assert.equal((await roundTrip(signer, kp, msg, w)).kind, 'kit-modifying');
});

test('Wallet Standard solana:signTransaction shape', async () => {
  const {w, kp, msg} = await setup();
  const wallet = {features: {'solana:signTransaction': {async signTransaction({account, transaction}) {
    assert.equal(account.address, kp.address);
    const p = parseWire(transaction);
    assert.ok(p.signatures[0].every(b => b === 0));
    return [{signedTransaction: concat([1], await kp.signBytes(p.message), p.message)}];
  }}}};
  assert.equal((await roundTrip({wallet, account: {address: kp.address}}, kp, msg, w)).kind, 'wallet-standard');
});

test('wallet-adapter shape (publicKey + signTransaction(tx))', async () => {
  const {w, kp, msg} = await setup();
  const adapter = {publicKey: {toBase58: () => kp.address}, async signTransaction(tx) {
    tx.signatures[0] = await kp.signBytes(tx.message.serialize()); return tx;
  }};
  assert.equal((await roundTrip(adapter, kp, msg, w)).kind, 'wallet-adapter');
});

test('byte signer shape ({address, signTransaction(wire)})', async () => {
  const {w, kp, msg} = await setup();
  const bytes = {address: kp.address, async signTransaction(wire) { const p = parseWire(wire); return concat([1], await kp.signBytes(p.message), p.message); }};
  assert.equal((await roundTrip(bytes, kp, msg, w)).kind, 'bytes');
});

test('a signer that changes the message or signs with another key is refused', async () => {
  const {w, kp, msg} = await setup();
  const other = await Keypair.fromSeed(new Uint8Array(32).fill(9));
  const wrongKey = {address: kp.address, signTransactions: async txs => [{[kp.address]: await other.signBytes(txs[0].messageBytes)}]};
  await assert.rejects(roundTrip(wrongKey, kp, msg, w), /signature invalid/);
  const changed = {address: kp.address, async signTransaction(wire) { const p = parseWire(wire); const m = p.message.slice(); m[m.length - 2] ^= 1; return concat([1], await kp.signBytes(m), m); }};
  await assert.rejects(roundTrip(changed, kp, msg, w), /changed the approved message/);
  assert.throws(() => normalizeSigner({}), /no address/);
  assert.throws(() => normalizeSigner(null), /signer is required/);
});

test('checkedDeposit accepts an unchanged deposit-shaped message from a kit signer', async () => {
  const {w, kp, msg} = await setup();
  const s = normalizeSigner(kp);
  const out = await s.sign(msg);
  const r = checkedDeposit(signedView(out.message, out.signatures), msg, kp.address, w.bridge_verify);
  assert.equal(r.signature.length > 80, true);
});

test('signMessage: injected providers returning {signature} are unwrapped', async () => {
  const kp = await Keypair.fromSeed(new Uint8Array(32).fill(7));
  const injected = {publicKey: {toBase58: () => kp.address}, signTransaction: async t => t, signMessage: async m => ({signature: await kp.signBytes(m), publicKey: {}})};
  const sig = await normalizeSigner(injected).signMessage(new Uint8Array([1, 2]));
  assert.deepEqual(Uint8Array.from(sig), await kp.signBytes(new Uint8Array([1, 2])));
});

test('Edgenet ML-DSA-44 v2 message parsing, signing and checkedSigned round-trip', async () => {
  const ew = await loadWasm('edgenet');
  const eord = await import('../wallet-edgenet/ordinary.js');
  const kp = await MlDsa44Keypair.fromSeed(new Uint8Array(32).fill(42));
  const to = await MlDsa44Keypair.fromSeed(new Uint8Array(32).fill(43));
  const msg = unhex(ew.self_submit_build_v2_fund_msg(kp.address, to.address, 1_000_000n, BH));
  assert.equal(msg[0], 0x82);
  assert.deepEqual(messageSigners(msg), [kp.address]);
  const s = normalizeSigner(kp);
  const out = await s.sign(msg);
  assert.equal(out.signatures[0].length, ML_DSA_44_TYPED_SIG_LEN);
  assert.equal(out.signatures[0][0], 0x01);
  const view = signedView(out.message, out.signatures);
  const wire = view.serialize();
  const parsed = parseWire(wire);
  assert.deepEqual(parsed.message, msg);
  assert.equal(parsed.signatures[0].length, ML_DSA_44_TYPED_SIG_LEN);
  const chk = eord.checkedSigned(view, msg, kp.address, ew.bridge_verify, ew.bridge_txid);
  assert.equal(chk.signature, ew.bridge_txid(msg));
  assert.equal(chk.wire_bytes, wire.length);
});
