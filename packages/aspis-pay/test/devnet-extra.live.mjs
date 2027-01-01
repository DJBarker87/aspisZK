// Live devnet test of previously untested paths (Node.js, multi-threaded proving):
//  1. Split payment: deposit two notes (25 + 25 units) into devnet.sol, then pay 30 units (larger
//     than any single note) through the public relayer with allowSplit: true -> 2 settled parts.
//     Also records multi-threaded Node.js prover_threads and proof_seconds.
//  2. SPL deposit + private pay on devnet.spl (asset_id 77): probes public devnet relayer /fees
//     (which serves only asset_id 1 / native SOL), confirms it refuses asset 77, and completes the
//     SPL deposit + private pay via self-submission (submission: 'self').
//
//   ASPIS_DEVNET_RPC_URL=...  ASPIS_DEVNET_PAYER=<SOL+SPL key JSON>  node test/devnet-extra.live.mjs [evidence.json]
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {execSync} from 'node:child_process';
import {AspisWallet, Keypair, devnet} from '../src/index.js';
import {transferMessage, concat} from '../wallet/ordinary.js';

const rpcUrl = process.env.ASPIS_DEVNET_RPC_URL, payerFile = process.env.ASPIS_DEVNET_PAYER;
if (!rpcUrl || !payerFile) { console.error('set ASPIS_DEVNET_RPC_URL and ASPIS_DEVNET_PAYER'); process.exit(2); }
const out = process.argv[2] || null;
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'aspis-pay-extra-'));
const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);
const t0 = Date.now();

const ev = {
  test: 'aspis-pay devnet live: split payment, multi-threaded Node proving, and SPL deposit + pay',
  date: new Date().toISOString(),
  node: process.version,
  hardware_concurrency: os.availableParallelism(),
  split_payment: {},
  spl_payment: {},
};

try {
  const payer = await Keypair.fromJsonFile(payerFile);

  // ---- 1. Split payment on devnet.sol (two notes of 25 units -> pay 30 units across 2 parts) ----
  const {wallet: alice} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'alice-sol'), deployment: devnet.sol});
  const {wallet: bob} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'bob-sol'), deployment: devnet.sol});
  log('split: depositing 25 + 25 units into devnet.sol');
  const d1 = await alice.deposit({amount: 25, signer: payer});
  const d2 = await alice.deposit({amount: 25, signer: payer});
  const preSync = await alice.sync();
  log('split: alice synced', preSync.units, 'units across', preSync.notes.length, 'notes');
  const tSplit = Date.now();
  const splitRes = await alice.pay({to: bob.address(), amount: 30, allowSplit: true});
  const bobAfter = await bob.sync();
  const aliceAfter = await alice.sync();
  ev.split_payment = {
    deployment: {pool: devnet.sol.pool, pool_account: devnet.sol.pool_account},
    deposits: [
      {units: 25, signature: d1.signature, compute_units: d1.computeUnits, lane: d1.lane},
      {units: 25, signature: d2.signature, compute_units: d2.computeUnits, lane: d2.lane},
    ],
    requested_units: 30,
    parts_count: splitRes.parts.length,
    parts: splitRes.parts.map(p => ({
      amount: p.amount, fee: p.fee, signature: p.signature, compute_units: p.computeUnits,
      proof_bytes: p.proofBytes, proof_seconds: p.proofSeconds, prover_threads: p.proverThreads,
      checkpoint_wait_seconds: p.checkpointWaitMs / 1000, seconds: p.seconds,
      submitted_by: p.submittedBy, split: p.split,
    })),
    alice_units_after: Number(aliceAfter.units),
    bob_units_after: Number(bobAfter.units),
    bob_notes_after: bobAfter.notes.length,
    wall_seconds: (Date.now() - tSplit) / 1000,
    passed: splitRes.parts.length === 2 && Number(bobAfter.units) === 30 && splitRes.parts.every(p => p.proverThreads > 1),
  };
  log('split PASS?', ev.split_payment.passed, 'parts:', splitRes.parts.length, 'threads:', splitRes.parts.map(p => p.proverThreads), 'proof_s:', splitRes.parts.map(p => p.proofSeconds.toFixed(2)));

  // ---- 2. SPL deposit + pay on devnet.spl (asset 77) ----
  const feesResp = await (await fetch('https://aspis.djbmaths.uk/relay/devnet/fees')).json();
  const relayerServesSpl = Array.isArray(feesResp.fee_table) && feesResp.fee_table.some(row => Number(row[0]) === devnet.spl.asset_id);
  ev.spl_payment.public_relayer_fee_table = feesResp.fee_table;
  ev.spl_payment.public_relayer_serves_asset_77 = relayerServesSpl;

  const {wallet: splAlice} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'alice-spl'), deployment: devnet.spl});
  const {wallet: splBob} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'bob-spl'), deployment: devnet.spl});
  const splPayerFile = process.env.ASPIS_DEVNET_SPL_PAYER || payerFile;
  const splPayer = await Keypair.fromJsonFile(splPayerFile);

  // Confirm automatic mode rejects when public relayer does not serve asset 77
  if (!relayerServesSpl) {
    try {
      await splAlice.pay({to: splBob.address(), amount: 5, submission: 'automatic'});
      ev.spl_payment.automatic_refused_as_expected = false;
    } catch (e) {
      ev.spl_payment.automatic_refused_as_expected = e.code === 'NO_RELAYER';
      ev.spl_payment.automatic_refusal_code = e.code;
    }
  }

  log('spl: funding separate feePayer and depositing 20 units into devnet.spl (asset 77)');
  const rpc = async (method, params) => { const j = await (await fetch(rpcUrl, {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({jsonrpc: '2.0', id: 1, method, params})})).json(); if (j.error) throw new Error(j.error.message); return j.result; };
  const sendSol = async (from, to, lamports) => {
    const bh = (await rpc('getLatestBlockhash', [{commitment: 'confirmed'}])).value.blockhash;
    const m = transferMessage(from.address, to, lamports, bh);
    const sig = await rpc('sendTransaction', [Buffer.from(concat([1], await from.signBytes(m), m)).toString('base64'), {encoding: 'base64'}]);
    for (let i = 0; i < 60; i++) { const s = (await rpc('getSignatureStatuses', [[sig]])).value[0]; if (s?.confirmationStatus === 'confirmed' || s?.confirmationStatus === 'finalized') return sig; await new Promise(r => setTimeout(r, 1000)); }
    throw new Error('transfer not confirmed');
  };
  const splFeePayer = await Keypair.generate();
  await sendSol(splPayer, splFeePayer.address, 20_000_000);
  let t = Date.now();
  const sd = await splAlice.deposit({amount: 20, signer: splPayer, feePayer: splFeePayer});
  ev.spl_payment.deployment = {pool: devnet.spl.pool, pool_account: devnet.spl.pool_account, mint: devnet.spl.mint, asset_id: devnet.spl.asset_id};
  ev.spl_payment.deposit = {units: 20, signature: sd.signature, compute_units: sd.computeUnits, lane: sd.lane, seconds: (Date.now() - t) / 1000};
  log('spl deposit', sd.signature, sd.computeUnits, 'CU');
  const remFp = (await rpc('getBalance', [splFeePayer.address, {commitment: 'confirmed'}])).value;
  if (remFp > 5000) await sendSol(splFeePayer, splPayer.address, remFp - 5000);
  if (process.env.ASPIS_SPL_CHECKPOINT_CMD) {
    log('spl: triggering one-shot keeper checkpoint for devnet.spl');
    execSync(process.env.ASPIS_SPL_CHECKPOINT_CMD, {stdio: 'inherit'});
  }

  t = Date.now();
  const sp = (await splAlice.pay({to: splBob.address(), amount: 8, submission: relayerServesSpl ? 'automatic' : 'self', signer: splPayer})).parts[0];
  const splBobBal = await splBob.sync();
  const splAliceBal = await splAlice.sync();
  ev.spl_payment.pay = {
    units: 8, fee: sp.fee, signature: sp.signature, compute_units: sp.computeUnits,
    proof_bytes: sp.proofBytes, proof_seconds: sp.proofSeconds, prover_threads: sp.proverThreads,
    checkpoint_wait_seconds: sp.checkpointWaitMs / 1000, seconds: (Date.now() - t) / 1000,
    submitted_by: sp.submittedBy,
  };
  ev.spl_payment.alice_units_after = Number(splAliceBal.units);
  ev.spl_payment.bob_units_after = Number(splBobBal.units);
  ev.spl_payment.passed = Number(splBobBal.units) === 8 && Number(splAliceBal.units) === 20 - 8 - sp.fee && sp.computeUnits < 1_300_000;
  log('spl pay', sp.signature, sp.computeUnits, 'CU', 'bob:', splBobBal.units, 'alice:', splAliceBal.units);

  ev.passed = ev.split_payment.passed && ev.spl_payment.passed;
} catch (e) {
  ev.passed = false; ev.error = String(e?.message || e).replaceAll(rpcUrl, '<rpc>');
  console.error('FAIL', e?.code || '', ev.error);
} finally {
  ev.wall_seconds = (Date.now() - t0) / 1000;
  ev.peak_rss_mib = Math.round(process.resourceUsage().maxRSS / 1024);
  fs.rmSync(dir, {recursive: true, force: true});
}
log(ev.passed ? 'PASS' : 'FAIL');
if (out) fs.writeFileSync(out, JSON.stringify(ev, null, 2) + '\n');
process.exitCode = ev.passed ? 0 : 1;
