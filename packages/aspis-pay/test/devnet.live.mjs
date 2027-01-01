// Live devnet test (not part of `npm test`): deposit, private payment and withdrawal to a brand-new
// empty address through the public demo relayer, all from Node.js.
//
//   ASPIS_DEVNET_RPC_URL=<https endpoint>  ASPIS_DEVNET_PAYER=<solana-keygen JSON>  node test/devnet.live.mjs [evidence.json]
//
// The RPC URL is read from the environment and never printed or written.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {AspisWallet, Keypair, devnet} from '../src/index.js';

const rpcUrl = process.env.ASPIS_DEVNET_RPC_URL;
const payerFile = process.env.ASPIS_DEVNET_PAYER;
if (!rpcUrl || !payerFile) { console.error('set ASPIS_DEVNET_RPC_URL and ASPIS_DEVNET_PAYER'); process.exit(2); }
const out = process.argv[2] || null;
const DEPOSIT = Number(process.env.ASPIS_DEPOSIT_UNITS || 40), PAY = 20, WITHDRAW = 10;

const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'aspis-pay-live-'));
const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);
const rpc = async (method, params) => (await (await fetch(rpcUrl, {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({jsonrpc: '2.0', id: 1, method, params})})).json()).result;
const progress = name => e => { if (e.stage === 'checkpoint-wait') log(name, 'waiting for checkpoint', Math.round(e.waitedMs / 1000), 's'); else if (e.stage === 'upload' && e.uploaded === e.total) log(name, 'uploaded', e.total); else if (['proving', 'settling'].includes(e.stage)) log(name, e.stage); };

const t0 = Date.now();
const ev = {test: 'aspis-pay devnet live (Node.js)', date: new Date().toISOString(), node: process.version, deployment: {pool: devnet.sol.pool, pool_account: devnet.sol.pool_account, verifier: devnet.sol.verifier}, relayer: 'https://aspis.djbmaths.uk/relay/devnet', steps: {}};
try {
  const payer = await Keypair.fromJsonFile(payerFile);
  const {wallet: alice} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'alice'), deployment: devnet.sol});
  const {wallet: bob} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'bob'), deployment: devnet.sol});
  log('alice', alice.address().slice(0, 24), 'bob', bob.address().slice(0, 24));

  let t = Date.now();
  const dep = await alice.deposit({amount: DEPOSIT, signer: payer, onProgress: progress('deposit')});
  ev.steps.deposit = {units: DEPOSIT, signature: dep.signature, compute_units: dep.computeUnits, lane: dep.lane, seconds: (Date.now() - t) / 1000, signer_kind: 'Keypair (@solana/kit TransactionPartialSigner shape)'};
  log('deposit', dep.signature, dep.computeUnits, 'CU');

  t = Date.now();
  const pay = await alice.pay({to: bob.address(), amount: PAY, onProgress: progress('pay')});
  const p = pay.parts[0];
  ev.steps.pay = {units: PAY, fee: p.fee, signature: p.signature, compute_units: p.computeUnits, proof_bytes: p.proofBytes, proof_seconds: p.proofSeconds, prover_threads: p.proverThreads, checkpoint_wait_seconds: p.checkpointWaitMs / 1000, submitted_by: p.submittedBy, seconds: (Date.now() - t) / 1000};
  log('pay', p.signature, p.computeUnits, 'CU', 'checkpoint wait', p.checkpointWaitMs / 1000, 's');

  t = Date.now();
  const bb = await bob.sync();
  ev.steps.bob_sync = {units: Number(bb.units), notes: bb.notes.length, seconds: (Date.now() - t) / 1000};
  log('bob balance', bb.units);

  const dest = await Keypair.generate();
  const pre = (await rpc('getAccountInfo', [dest.address, {commitment: 'confirmed'}])).value;
  t = Date.now();
  const wd = await bob.withdraw({to: dest.address, amount: WITHDRAW, onProgress: progress('withdraw')});
  const w = wd.parts[0];
  const destLamports = (await rpc('getBalance', [dest.address, {commitment: 'confirmed'}])).value;
  ev.steps.withdraw = {units: WITHDRAW, fee: w.fee, destination: dest.address, destination_existed_before: !!pre, destination_lamports_after: destLamports, signature: w.signature, compute_units: w.computeUnits, proof_seconds: w.proofSeconds, checkpoint_wait_seconds: w.checkpointWaitMs / 1000, submitted_by: w.submittedBy, seconds: (Date.now() - t) / 1000};
  log('withdraw', w.signature, w.computeUnits, 'CU', destLamports, 'lamports at the new address');

  const ab = await alice.sync(), bb2 = await bob.sync();
  ev.final_balances_units = {alice: Number(ab.units), bob: Number(bb2.units)};
  const ok = destLamports === WITHDRAW * devnet.sol.unit && Number(ab.units) === DEPOSIT - PAY - p.fee && Number(bb2.units) === PAY - WITHDRAW - w.fee;
  ev.passed = ok;
  ev.wall_seconds = (Date.now() - t0) / 1000;
  ev.peak_rss_mib = Math.round(process.resourceUsage().maxRSS / 1024);
  log(ok ? 'PASS' : 'FAIL', JSON.stringify(ev.final_balances_units));
  if (out) fs.writeFileSync(out, JSON.stringify(ev, null, 2) + '\n');
  process.exitCode = ok ? 0 : 1;
} catch (e) {
  ev.passed = false; ev.error = String(e?.message || e); ev.wall_seconds = (Date.now() - t0) / 1000;
  if (out) fs.writeFileSync(out, JSON.stringify(ev, null, 2) + '\n');
  console.error('FAIL', e?.code || '', String(e?.message || e).replaceAll(rpcUrl, '<rpc>'));
  process.exitCode = 1;
} finally {
  fs.rmSync(dir, {recursive: true, force: true});
}
