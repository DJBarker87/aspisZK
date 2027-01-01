// External signers. The SDK never needs a raw Solana secret key: deposits and self-submitted
// payments ask a signer to sign one transaction message (v0 Ed25519 on devnet, v2 ML-DSA-44 on
// Edgenet). Accepted shapes (detected in this order):
//
//  1. @solana/kit TransactionModifyingSigner   {address, modifyAndSignTransactions(txs)}
//  2. @solana/kit TransactionPartialSigner     {address, signTransactions(txs)}
//       txs = [{messageBytes, signatures: {[address]: null}}] -> [{[address]: Uint8Array}]
//  3. Wallet Standard wallet                   {wallet, account} with the 'solana:signTransaction' feature
//       (transaction = wire bytes with empty signature slots) -> signedTransaction wire bytes
//  4. wallet-adapter / injected provider       {publicKey, signTransaction(tx), signAllTransactions?}
//       tx is the browser wallet's VersionedTransaction-compatible object ({version, message.serialize(),
//       signatures, serialize()}); the returned transaction is read through serialize()
//  5. byte signer                              {address, signTransaction(wire: Uint8Array) -> Promise<Uint8Array>}
//
// A wallet may change the message only as the browser wallet allows (one bounded priority-fee
// instruction, reordered non-signer keys): sameDeposit/checkedSigned in wallet/ordinary.js decide.
import {base58, concat, transaction as legacyTransaction, un58} from '../wallet/ordinary.js';
import {loadWasm, isNode, nodeBuiltin} from './wasm.js';
import {AspisError} from './errors.js';

export const ML_DSA_44_TYPED_SIG_LEN = 3734;
const TX_VERSION_V2 = 0x82;
const enc = s => new TextEncoder().encode(s);

export function shortvec(n) { const out = []; do { let b = n & 0x7f; n >>= 7; if (n) b |= 0x80; out.push(b); } while (n); return out; }
export function readShortvec(b, at) { let v = 0, s = 0, i = at; for (;;) { const x = b[i++]; v |= (x & 0x7f) << s; if (!(x & 0x80)) break; s += 7; } return [v, i]; }

function v2MessageLen(w) {
  const dv = new DataView(w.buffer, w.byteOffset, w.byteLength);
  const mask = dv.getUint32(4, true);
  let pos = 40;
  const ixCount = w[pos], keyCount = w[pos + 1];
  pos += 2 + keyCount * 32;
  if ((mask & 0x03) === 0x03) pos += 8;
  if (mask & 0x04) pos += 4;
  if (mask & 0x08) pos += 4;
  if (mask & 0x10) pos += 4;
  const hdrs = [];
  for (let i = 0; i < ixCount; i++) {
    hdrs.push([w[pos + 1], dv.getUint16(pos + 2, true)]);
    pos += 4;
  }
  for (const [acnt, dlen] of hdrs) pos += acnt + dlen;
  return pos;
}

/** Split a serialized transaction (legacy, v0, or Solana v2 split layout) into signatures and message bytes. */
export function parseWire(wire) {
  const w = wire instanceof Uint8Array ? wire : Uint8Array.from(wire);
  if (w[0] === TX_VERSION_V2) {
    const numReq = w[1];
    const msgLen = v2MessageLen(w);
    const message = w.slice(0, msgLen);
    const sigs = [];
    let pos = msgLen;
    for (let i = 0; i < numReq; i++) {
      const sc = w[pos];
      if (sc === 0x00) { sigs.push(w.slice(pos, pos + 65)); pos += 65; }
      else if (sc === 0x01) { sigs.push(w.slice(pos, pos + ML_DSA_44_TYPED_SIG_LEN)); pos += ML_DSA_44_TYPED_SIG_LEN; }
      else throw new AspisError(`unknown v2 signature scheme 0x${sc?.toString(16)}`, 'SIGNER_INVALID');
    }
    if (pos !== w.length) throw new AspisError(`v2 wire length mismatch (${pos} != ${w.length})`, 'SIGNER_INVALID');
    return {signatures: sigs, message};
  }
  const [n, at] = readShortvec(w, 0);
  const sigs = [];
  for (let i = 0; i < n; i++) sigs.push(w.slice(at + 64 * i, at + 64 * (i + 1)));
  return {signatures: sigs, message: w.slice(at + 64 * n)};
}

/** Signer public keys of a (legacy, v0 or v2) message, in signature-slot order. */
export function messageSigners(message) {
  if (message[0] === TX_VERSION_V2) {
    const numSig = message[1];
    const keyCount = message[41];
    const keys = [];
    for (let i = 0; i < Math.min(keyCount, numSig); i++) keys.push(base58(message.slice(42 + 32 * i, 42 + 32 * (i + 1))));
    return keys;
  }
  const v0 = message[0] & 0x80;
  let at = v0 ? 1 : 0;
  const numSig = message[at];
  at += 3;
  const [count, p] = readShortvec(message, at);
  const keys = [];
  for (let i = 0; i < Math.min(count, numSig); i++) keys.push(base58(message.slice(p + 32 * i, p + 32 * (i + 1))));
  return keys;
}

const emptyWire = message => {
  const n = messageSigners(message).length;
  if (message[0] === TX_VERSION_V2) return concat(message, new Uint8Array(ML_DSA_44_TYPED_SIG_LEN * n));
  return concat(shortvec(n), new Uint8Array(64 * n), message);
};

function txObject(message) {
  if (message[0] === TX_VERSION_V2) {
    const bytes = message.slice();
    return {
      version: 2,
      message: {version: 2, serialize: () => bytes.slice()},
      signatures: Array.from({length: bytes[1]}, () => new Uint8Array(ML_DSA_44_TYPED_SIG_LEN)),
      serialize() { return concat(this.message.serialize(), ...this.signatures); },
    };
  }
  return legacyTransaction(message);
}

/** Object with the surface wallet/ordinary.js checkedSigned / checkedDeposit read. */
export function signedView(message, signatures) {
  if (message[0] === TX_VERSION_V2) {
    return {
      version: 2,
      message: {version: 2, serialize: () => message.slice()},
      signatures: signatures.map(s => s ?? new Uint8Array(ML_DSA_44_TYPED_SIG_LEN)),
      serialize() { return concat(message, ...this.signatures); },
    };
  }
  return {
    message: {serialize: () => message.slice()},
    signatures: signatures.map(s => s ?? new Uint8Array(64)),
    serialize() { return concat(shortvec(this.signatures.length), ...this.signatures, message); },
  };
}

function addressOf(s) {
  if (typeof s?.address === 'string') return s.address;
  if (typeof s?.account?.address === 'string') return s.account.address;
  const pk = s?.publicKey;
  if (pk) return typeof pk === 'string' ? pk : pk.toBase58?.() ?? pk.toString();
  return null;
}

/**
 * Normalise any supported signer to {address, kind, sign(message) -> {message, signatures[]}}.
 * `signatures` is aligned with the signer slots of the returned message.
 */
export function normalizeSigner(s) {
  if (!s) throw new AspisError('a signer is required for this operation', 'SIGNER_REQUIRED');
  if (s.__aspisSigner) return s;
  const address = addressOf(s);
  if (!address) throw new AspisError('signer has no address or publicKey', 'SIGNER_INVALID');
  const slots = (message, sigOf) => messageSigners(message).map(k => sigOf(k) ?? null);
  let kind, sign;
  if (typeof s.modifyAndSignTransactions === 'function') {
    kind = 'kit-modifying';
    sign = async message => {
      const [tx] = await s.modifyAndSignTransactions([{messageBytes: message, signatures: Object.fromEntries(messageSigners(message).map(k => [k, null]))}]);
      const m = Uint8Array.from(tx.messageBytes);
      return {message: m, signatures: slots(m, k => tx.signatures?.[k])};
    };
  } else if (typeof s.signTransactions === 'function') {
    kind = 'kit-partial';
    sign = async message => {
      const [dict] = await s.signTransactions([{messageBytes: message, signatures: Object.fromEntries(messageSigners(message).map(k => [k, null]))}]);
      return {message, signatures: slots(message, k => dict?.[k])};
    };
  } else if (s.wallet && s.account) {
    const f = s.wallet.features?.['solana:signTransaction'];
    if (!f?.signTransaction) throw new AspisError('wallet lacks the solana:signTransaction feature', 'SIGNER_INVALID');
    kind = 'wallet-standard';
    sign = async message => {
      const [out] = await f.signTransaction({account: s.account, transaction: emptyWire(message), ...(s.chain ? {chain: s.chain} : {})});
      const p = parseWire(out.signedTransaction);
      return {message: p.message, signatures: p.signatures};
    };
  } else if (s.publicKey && typeof s.signTransaction === 'function') {
    kind = 'wallet-adapter';
    sign = async message => {
      const tx = txObject(message);
      const out = await s.signTransaction(tx);
      const p = parseWire(out.serialize());
      return {message: p.message, signatures: p.signatures};
    };
  } else if (typeof s.signTransaction === 'function') {
    kind = 'bytes';
    sign = async message => {
      const out = await s.signTransaction(emptyWire(message));
      const p = parseWire(out instanceof Uint8Array ? out : Uint8Array.from(out));
      return {message: p.message, signatures: p.signatures};
    };
  } else {
    throw new AspisError('unsupported signer: expected a @solana/kit signer, a Wallet Standard {wallet, account}, a wallet adapter or {address, signTransaction}', 'SIGNER_INVALID');
  }
  return {__aspisSigner: true, address, kind, sign, signMessage: s.signMessage ? (async m => { const r = await s.signMessage(m); return r?.signature ?? r; }) : (s.account && s.wallet?.features?.['solana:signMessage'] ? (async m => (await s.wallet.features['solana:signMessage'].signMessage({account: s.account, message: m}))[0].signature) : null)};
}

/** Ed25519 key held in memory, for Node.js scripts and tests. It is itself a @solana/kit-style signer. */
export class Keypair {
  #seed;
  constructor(seed, address) { this.#seed = seed; this.address = address; }
  static async fromSeed(seed) {
    const w = await loadWasm('devnet');
    const s = Uint8Array.from(seed);
    if (s.length !== 32) throw new AspisError('seed must be 32 bytes', 'KEY_INVALID');
    return new Keypair(s, w.bridge_public(s));
  }
  static async generate() { return Keypair.fromSeed(crypto.getRandomValues(new Uint8Array(32))); }
  /** 64-byte Solana secret key (seed followed by public key), as in `solana-keygen` JSON files. */
  static async fromSecretKey(bytes) {
    const b = Uint8Array.from(bytes);
    if (b.length !== 64) throw new AspisError('secret key must be 64 bytes', 'KEY_INVALID');
    const kp = await Keypair.fromSeed(b.slice(0, 32));
    if (kp.address !== base58(b.slice(32))) throw new AspisError('secret key does not match its public key', 'KEY_INVALID');
    return kp;
  }
  static async fromJsonFile(file) {
    if (!isNode) throw new AspisError('fromJsonFile is for Node.js', 'CONFIG');
    const fs = await nodeBuiltin('fs');
    return Keypair.fromSecretKey(JSON.parse(fs.readFileSync(file, 'utf8')));
  }
  get publicKeyBytes() { return un58(this.address); }
  async signBytes(message) { return (await loadWasm('devnet')).bridge_sign(this.#seed, message); }
  async signMessage(message) { return this.signBytes(message); }
  async signTransactions(txs) {
    const out = [];
    for (const tx of txs) out.push({[this.address]: await this.signBytes(tx.messageBytes)});
    return out;
  }
  /** Solana JSON secret-key array (handle with care). */
  toSecretKeyArray() { return [...this.#seed, ...un58(this.address)]; }
  toJSON() { return {address: this.address}; }
}

/**
 * FIPS 204 ML-DSA-44 typed signer (SIMD-0759 scheme 0x01) for Edgenet. Works in browsers (keys
 * generated in the page) and Node.js. Loads the Edgenet WebAssembly module lazily on first use.
 */
export class MlDsa44Keypair {
  #seed;
  constructor(seed, address) { this.#seed = seed; this.address = address; this.scheme = 'ml-dsa-44'; }
  static async fromSeed(seed) {
    const w = await loadWasm('edgenet');
    const s = Uint8Array.from(seed);
    if (s.length !== 32) throw new AspisError('seed must be 32 bytes', 'KEY_INVALID');
    return new MlDsa44Keypair(s, w.bridge_public(s));
  }
  static async generate() { return MlDsa44Keypair.fromSeed(crypto.getRandomValues(new Uint8Array(32))); }
  /** Load a 32-byte raw seed file or a JSON byte array (32 or 64 bytes, first 32 bytes = seed). */
  static async fromFile(file) {
    if (!isNode) throw new AspisError('fromFile is for Node.js', 'CONFIG');
    const fs = await nodeBuiltin('fs');
    const raw = fs.readFileSync(file);
    if (raw.length === 32) return MlDsa44Keypair.fromSeed(raw);
    const arr = JSON.parse(raw.toString('utf8'));
    if (!Array.isArray(arr) || arr.length < 32) throw new AspisError('ML-DSA-44 key file must be 32 raw bytes or a JSON byte array of at least 32 bytes', 'KEY_INVALID');
    return MlDsa44Keypair.fromSeed(arr.slice(0, 32));
  }
  get publicKeyBytes() { return un58(this.address); }
  /** Produce a 3,734-byte SIMD-0759 typed ML-DSA-44 signature [0x01, bump, pk(1312), sig(2420)]. */
  async signBytes(message) { return (await loadWasm('edgenet')).bridge_sign(this.#seed, message); }
  async signTransactions(txs) {
    const out = [];
    for (const tx of txs) out.push({[this.address]: await this.signBytes(tx.messageBytes)});
    return out;
  }
  toSeedArray() { return [...this.#seed]; }
  toJSON() { return {address: this.address, scheme: 'ml-dsa-44'}; }
}

export {enc};
