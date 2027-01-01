// Live Edgenet ML-DSA-44 test (Node.js, not part of `npm test`):
// deposit -> private pay -> withdraw to a brand-new empty ML-DSA-44 address through the public
// Edgenet Kora relayer (https://aspis.djbmaths.uk/relay/edgenet) and always-on keeper.
// Wire-audits every transaction at maxSupportedTransactionVersion: 2, confirming version == 2,
// 100% ML-DSA-44 (scheme 0x01), zero Ed25519 signers, and pool vault balance non-decreasing.
//
//   ASPIS_EDGENET_PAYER=<32B seed or JSON key file>  node test/edgenet.live.mjs [evidence.json]
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {AspisWallet, MlDsa44Keypair, edgenet, EDGENET_RPC_URL} from '../src/index.js';
import {loadWasm} from '../src/wasm.js';
import {unhex, concat} from '../wallet/ordinary.js';

const rpcUrl = process.env.ASPIS_EDGENET_RPC_URL || EDGENET_RPC_URL;
const payerFile = process.env.ASPIS_EDGENET_PAYER;
if (!payerFile) { console.error('set ASPIS_EDGENET_PAYER'); process.exit(2); }
const out = process.argv[2] || null;
const DEPOSIT = 40, PAY = 20, WITHDRAW = 10;

const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'aspis-pay-edge-'));
const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);

async function rpc(method, params = []) {
  for (let i = 0; i < 6; i++) {
    try {
      const r = await fetch(rpcUrl, {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({jsonrpc: '2.0', id: 1, method, params})});
      const j = await r.json();
      if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`);
      return j.result;
    } catch (e) {
      if (i === 5) throw e;
      await new Promise(r => setTimeout(r, 1000 * (i + 1)));
    }
  }
}

export function parseV2Wire(raw) {
  const b = raw instanceof Uint8Array ? raw : Uint8Array.from(raw);
  if (b[0] !== 0x82) throw new Error(`not Solana v2 tx: 0x${b[0].toString(16)}`);
  const dv = new DataView(b.buffer, b.byteOffset, b.byteLength);
  const numReq = b[1], mask = dv.getUint32(4, true);
  let pos = 40;
  const ixCount = b[pos], keyCount = b[pos + 1];
  pos += 2 + keyCount * 32;
  if ((mask & 0x03) === 0x03) pos += 8;
  if (mask & 0x04) pos += 4;
  if (mask & 0x08) pos += 4;
  if (mask & 0x10) pos += 4;
  const hdrs = [];
  for (let i = 0; i < ixCount; i++) { hdrs.push([b[pos + 1], dv.getUint16(pos + 2, true)]); pos += 4; }
  for (const [acnt, dlen] of hdrs) pos += acnt + dlen;
  const msgLen = pos;
  const schemes = [];
  for (let i = 0; i < numReq; i++) {
    const sc = b[pos++];
    schemes.push(sc);
    if (sc === 0x00) pos += 64;
    else if (sc === 0x01) pos += 1 + 1312 + 2420;
    else throw new Error(`unknown scheme 0x${sc.toString(16)}`);
  }
  if (pos !== b.length) throw new Error(`v2 wire len mismatch ${pos} != ${b.length}`);
  return {version: 2, wire_bytes: b.length, message_bytes: msgLen, signer_count: numReq, all_mldsa44: schemes.every(s => s === 0x01), ed25519_signers: schemes.filter(s => s === 0x00).length};
}

async function auditV2Tx(sig) {
  for (let i = 0; i < 40; i++) {
    const txj = await rpc('getTransaction', [sig, {encoding: 'json', commitment: 'confirmed', maxSupportedTransactionVersion: 2}]);
    const txb = await rpc('getTransaction', [sig, {encoding: 'base64', commitment: 'confirmed', maxSupportedTransactionVersion: 2}]);
    if (txj && txb && txj.meta !== null) {
      if (txj.meta.err !== null) throw new Error(`tx ${sig} err: ${JSON.stringify(txj.meta.err)}`);
      if (txj.version !== 2) throw new Error(`tx ${sig} version=${txj.version}`);
      const w = parseV2Wire(Buffer.from(txb.transaction[0], 'base64'));
      if (!w.all_mldsa44 || w.ed25519_signers !== 0) throw new Error(`tx ${sig} not 100% ML-DSA-44: ${JSON.stringify(w)}`);
      return {signature: sig, slot: txj.slot, version: 2, cu: txj.meta.computeUnitsConsumed, fee_payer: txj.transaction.message.accountKeys[0], ...w};
    }
    await new Promise(r => setTimeout(r, 1000));
  }
  throw new Error(`tx ${sig} not confirmed`);
}

async function sendV2Transfer(from, toAddr, lamports) {
  const w = await loadWasm('edgenet');
  const bh = (await rpc('getLatestBlockhash', [{commitment: 'confirmed'}])).value.blockhash;
  const msgHex = w.self_submit_build_v2_fund_msg(from.address, toAddr, BigInt(lamports), bh);
  const msg = unhex(msgHex);
  const sig = await from.signBytes(msg);
  const wire = concat(msg, sig);
  const txid = w.bridge_txid(msg);
  await rpc('sendTransaction', [Buffer.from(wire).toString('base64'), {encoding: 'base64', skipPreflight: false, preflightCommitment: 'confirmed'}]);
  return auditV2Tx(txid);
}

const bal = async a => Number((await rpc('getBalance', [a, {commitment: 'confirmed'}])).value || 0);

const t0 = Date.now();
const ev = {
  test: 'aspis-pay Edgenet ML-DSA-44 live (Node.js)',
  date: new Date().toISOString(),
  node: process.version,
  cluster: 'edgenet',
  genesis: edgenet.sol.genesis_hash,
  deployment: {pool: edgenet.sol.pool, pool_account: edgenet.sol.pool_account, verifier: edgenet.sol.verifier, vault: edgenet.sol.vault},
  relayer: 'https://aspis.djbmaths.uk/relay/edgenet',
  steps: {},
};

let dest = null, payer = null;
try {
  payer = await MlDsa44Keypair.fromFile(payerFile);
  const vaultBefore = await bal(edgenet.sol.vault);
  ev.vault_lamports_before = vaultBefore;

  const {wallet: alice} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'alice'), deployment: edgenet.sol});
  const {wallet: bob} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'bob'), deployment: edgenet.sol});
  log('edgenet payer', payer.address, 'alice', alice.address().slice(0, 24));

  let t = Date.now();
  const dep = await alice.deposit({amount: DEPOSIT, signer: payer});
  const depAudit = await auditV2Tx(dep.signature);
  ev.steps.deposit = {units: DEPOSIT, signature: dep.signature, compute_units: dep.computeUnits, lane: dep.lane, seconds: (Date.now() - t) / 1000, wire_audit: depAudit};
  log('deposit', dep.signature.slice(0, 16), depAudit.cu, 'CU', depAudit.wire_bytes, 'B ML-DSA-44');

  t = Date.now();
  const pay = await alice.pay({to: bob.address(), amount: PAY});
  const p = pay.parts[0];
  const payAudit = await auditV2Tx(p.signature);
  ev.steps.pay = {units: PAY, fee: p.fee, signature: p.signature, compute_units: p.computeUnits, proof_bytes: p.proofBytes, proof_seconds: p.proofSeconds, prover_threads: p.proverThreads, checkpoint_wait_seconds: p.checkpointWaitMs / 1000, submitted_by: p.submittedBy, seconds: (Date.now() - t) / 1000, wire_audit: payAudit};
  log('pay', p.signature.slice(0, 16), payAudit.cu, 'CU', 'proof', p.proofSeconds.toFixed(2), 's', p.proverThreads, 'threads');

  t = Date.now();
  const bb = await bob.sync();
  ev.steps.bob_sync = {units: Number(bb.units), notes: bb.notes.length, seconds: (Date.now() - t) / 1000};
  log('bob sync', bb.units);

  dest = await MlDsa44Keypair.generate();
  const pre = (await rpc('getAccountInfo', [dest.address, {commitment: 'confirmed'}])).value;
  t = Date.now();
  const wd = await bob.withdraw({to: dest.address, amount: WITHDRAW});
  const w = wd.parts[0];
  const wdAudit = await auditV2Tx(w.signature);
  const destLamports = await bal(dest.address);
  ev.steps.withdraw = {units: WITHDRAW, fee: w.fee, destination: dest.address, destination_existed_before: !!pre, destination_lamports_after: destLamports, signature: w.signature, compute_units: w.computeUnits, proof_seconds: w.proofSeconds, prover_threads: w.proverThreads, checkpoint_wait_seconds: w.checkpointWaitMs / 1000, submitted_by: w.submittedBy, seconds: (Date.now() - t) / 1000, wire_audit: wdAudit};
  log('withdraw', w.signature.slice(0, 16), wdAudit.cu, 'CU', destLamports, 'lamports at new ML-DSA-44 addr');

  // Sweep withdrawn lamports back to payer so test SOL is not stranded; pool already has net +10 units (+0.010 SOL)
  if (destLamports > 5000) {
    ev.steps.sweep_dest = await sendV2Transfer(dest, payer.address, destLamports - 5000);
  }
  const vaultAfter = await bal(edgenet.sol.vault);
  ev.vault_lamports_after = vaultAfter;
  ev.vault_delta_lamports = vaultAfter - vaultBefore;

  const ab = await alice.sync(), bb2 = await bob.sync();
  ev.final_balances_units = {alice: Number(ab.units), bob: Number(bb2.units)};
  const audits = [depAudit, payAudit, wdAudit, ...(ev.steps.sweep_dest ? [ev.steps.sweep_dest] : [])];
  ev.all_v2_mldsa44 = audits.every(a => a.version === 2 && a.all_mldsa44 && a.ed25519_signers === 0);
  ev.passed = ev.all_v2_mldsa44 && destLamports === WITHDRAW * edgenet.sol.unit && vaultAfter >= vaultBefore && Number(ab.units) === DEPOSIT - PAY - p.fee && Number(bb2.units) === PAY - WITHDRAW - w.fee;
  ev.wall_seconds = (Date.now() - t0) / 1000;
  ev.peak_rss_mib = Math.round(process.resourceUsage().maxRSS / 1024);
  log(ev.passed ? 'PASS' : 'FAIL', JSON.stringify(ev.final_balances_units), 'vault delta', ev.vault_delta_lamports);
  if (out) fs.writeFileSync(out, JSON.stringify(ev, null, 2) + '\n');
  process.exitCode = ev.passed ? 0 : 1;
} catch (e) {
  ev.passed = false; ev.error = String(e?.message || e); ev.wall_seconds = (Date.now() - t0) / 1000;
  if (out) fs.writeFileSync(out, JSON.stringify(ev, null, 2) + '\n');
  console.error('FAIL', e?.code || '', ev.error);
  process.exitCode = 1;
} finally {
  fs.rmSync(dir, {recursive: true, force: true});
}
