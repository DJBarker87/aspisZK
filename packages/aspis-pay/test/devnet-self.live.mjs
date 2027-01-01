// Live devnet test of the self-submitted withdrawal modes (not part of `npm test`):
//  1. payFromWallet: the payer signs one funding transfer; withdrawal to a brand-new empty address.
//  2. destinationPays: the destination (funded beforehand by a plain transfer) signs and pays;
//     the SDK's tightened settlement check runs.
//   ASPIS_DEVNET_RPC_URL=...  ASPIS_DEVNET_PAYER=...  node test/devnet-self.live.mjs [evidence.json]
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {AspisWallet, Keypair, devnet} from '../src/index.js';
import {transferMessage, concat} from '../wallet/ordinary.js';

const rpcUrl = process.env.ASPIS_DEVNET_RPC_URL, payerFile = process.env.ASPIS_DEVNET_PAYER;
if (!rpcUrl || !payerFile) { console.error('set ASPIS_DEVNET_RPC_URL and ASPIS_DEVNET_PAYER'); process.exit(2); }
const out = process.argv[2] || null;
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'aspis-pay-self-'));
const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);
const rpc = async (method, params) => { const j = await (await fetch(rpcUrl, {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({jsonrpc: '2.0', id: 1, method, params})})).json(); if (j.error) throw new Error(j.error.message); return j.result; };
const bal = async a => (await rpc('getBalance', [a, {commitment: 'confirmed'}])).value;
async function transfer(from, to, lamports) {
  const bh = (await rpc('getLatestBlockhash', [{commitment: 'confirmed'}])).value.blockhash;
  const m = transferMessage(from.address, to, lamports, bh);
  const sig = await rpc('sendTransaction', [Buffer.from(concat([1], await from.signBytes(m), m)).toString('base64'), {encoding: 'base64'}]);
  for (let i = 0; i < 60; i++) { const s = (await rpc('getSignatureStatuses', [[sig]])).value[0]; if (s?.confirmationStatus === 'confirmed' || s?.confirmationStatus === 'finalized') return sig; await new Promise(r => setTimeout(r, 1000)); }
  throw new Error('transfer not confirmed');
}
const part = (p, t) => ({amount: p.amount, signature: p.signature, compute_units: p.computeUnits, proof_seconds: p.proofSeconds, checkpoint_wait_seconds: p.checkpointWaitMs / 1000, submitted_by: p.submittedBy, seconds: (Date.now() - t) / 1000});

const t0 = Date.now();
const ev = {test: 'aspis-pay devnet live, self-submitted withdrawals (Node.js)', date: new Date().toISOString(), node: process.version, deployment: {pool: devnet.sol.pool, pool_account: devnet.sol.pool_account}, steps: {}};
try {
  const payer = await Keypair.fromJsonFile(payerFile);
  const {wallet} = await AspisWallet.create({rpcUrl, storage: path.join(dir, 'w'), deployment: devnet.sol});
  let t = Date.now();
  const dep = await wallet.deposit({amount: 40, signer: payer});
  ev.steps.deposit = {units: 40, signature: dep.signature, compute_units: dep.computeUnits, seconds: (Date.now() - t) / 1000};
  log('deposit', dep.signature);

  const empty = await Keypair.generate();
  const payerBefore = await bal(payer.address);
  t = Date.now();
  const a = await wallet.withdraw({to: empty.address, amount: 10, mode: 'payFromWallet', signer: payer, acknowledgeLinkage: true});
  ev.steps.pay_from_wallet = {...part(a.parts[0], t), destination: empty.address, destination_lamports_after: await bal(empty.address), payer_net_cost_lamports: payerBefore - await bal(payer.address), session_record_cleared: (await wallet.recoverSessions()).recovered === false};
  log('payFromWallet', a.parts[0].signature, a.parts[0].computeUnits, 'CU');

  const dest = await Keypair.generate();
  ev.steps.destination_funding = {signature: await transfer(payer, dest.address, 700_000_000), lamports: 700_000_000};
  t = Date.now();
  const b = await wallet.withdraw({to: dest.address, amount: 10, mode: 'destinationPays', signer: dest});
  ev.steps.destination_pays = {...part(b.parts[0], t), destination: dest.address, check: b.destinationCheck};
  log('destinationPays', b.parts[0].signature, b.parts[0].computeUnits, 'CU', JSON.stringify(b.destinationCheck));
  ev.steps.return_to_payer = {signature: await transfer(dest, payer.address, (await bal(dest.address)) - 5000)};

  ev.final_balance_units = Number((await wallet.sync()).units);
  ev.passed = ev.steps.pay_from_wallet.destination_lamports_after === 10 * devnet.sol.unit && ev.steps.pay_from_wallet.session_record_cleared && b.destinationCheck?.ok === true && ev.final_balance_units === 20;
} catch (e) {
  ev.passed = false; ev.error = String(e?.message || e).replaceAll(rpcUrl, '<rpc>');
  console.error('FAIL', e?.code || '', ev.error);
} finally {
  ev.wall_seconds = (Date.now() - t0) / 1000;
  fs.rmSync(dir, {recursive: true, force: true});
}
log(ev.passed ? 'PASS' : 'FAIL');
if (out) fs.writeFileSync(out, JSON.stringify(ev, null, 2) + '\n');
process.exitCode = ev.passed ? 0 : 1;
