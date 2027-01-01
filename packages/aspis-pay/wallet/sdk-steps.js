// SDK-only steps that run inside the flow worker (aspis-pay; not part of the browser wallet).
// They are dispatched by the `sdk-steps` patch of flow-worker.js, after the encrypted store is open.
//
//  new-address      next unused deposit-index receiving address (the counter deposits use, so the two
//                   never hand out the same address), kept inside the scan window.
//  recover-session  closes the staging accounts and sweeps the lamports of a self-submission session
//                   whose seed was stored by the `persist-session-key` patch but never cleared (the
//                   process stopped between funding and sweeping).
import {keys_identity_split,self_submit_build_close,self_submit_build_sweep} from './pkg/v2_browser_wallet.js';
import {unhex} from './ordinary.js';

// The scan resolves deposit addresses up to high_water + 21 (keys_v2::GAP_LIMIT + 1). New addresses stop
// at high_water + 15 so that a few deposits made before the next sync still land inside the window.
export const NEW_ADDRESS_LOOKAHEAD = 15;
const sleep = ms => new Promise(r => setTimeout(r, ms));

async function confirm(rpc, sig, ms = 90_000) {
  const end = Date.now() + ms;
  while (Date.now() < end) {
    const r = rpc('getSignatureStatuses', [[sig], {searchTransactionHistory: true}]).value[0];
    if (r && r.err !== null) throw Error(`tx ${sig} failed: ${JSON.stringify(r.err)}`);
    if (r && (r.confirmationStatus === 'confirmed' || r.confirmationStatus === 'finalized')) return sig;
    await sleep(100);
  }
  throw Error('tx confirm timeout ' + sig);
}

const steps = {
  async 'new-address'(c) {
    const hw = c.scanSaved().high_water || 0;
    const d = Math.max(1, c.nextAddress(), hw + 1);
    if (d > hw + NEW_ADDRESS_LOOKAHEAD)
      throw Error(`${NEW_ADDRESS_LOOKAHEAD} receiving addresses are unused; sync after a payment arrives at one of them, or reuse one`);
    c.secretBridge.store(c.skey + '-next-address', d + 1);
    const id = JSON.parse(keys_identity_split(c.identity.master, c.splitPool, c.splitDom, d));
    return {index: d, address: id.address, fingerprint: id.fingerprint};
  },

  async 'recover-session'(c) {
    const rec = c.secretBridge.load(c.skey + '-self-session');
    if (!rec) return {recovered: false};
    const rpc = (m, p) => c.bridge.selfSubmitRpc(m, p);
    const st = JSON.parse(rec.state);
    const body = unhex(rec.body);
    const bh = () => rpc('getLatestBlockhash', [{commitment: 'confirmed'}]).value.blockhash;
    const exists = a => !!rpc('getAccountInfo', [a, {encoding: 'base64', commitment: 'confirmed'}]).value;
    const send = w => rpc('sendTransaction', [w, {encoding: 'base64', skipPreflight: false, preflightCommitment: 'confirmed', maxRetries: 5}]);
    let close_sig = null, sweep_sig = null, returned = 0;
    const cp = exists(st.proof_pk), cv = exists(st.vcheck_pk);
    if (cp || cv) {
      const b = JSON.parse(self_submit_build_close(body, rec.state, rec.seed, bh(), cp, cv));
      if (!b.noop) { send(b.wire_b64); close_sig = await confirm(rpc, b.sig); }
    }
    const rem = Number(rpc('getBalance', [st.session_pk, {commitment: 'confirmed'}]).value || 0);
    if (rem > 5000) {
      const b = JSON.parse(self_submit_build_sweep(body, rec.state, rec.seed, bh(), rec.funding_payer, BigInt(rem - 5000)));
      send(b.wire_b64); sweep_sig = await confirm(rpc, b.sig); returned = rem - 5000;
    }
    c.secretBridge.store(c.skey + '-self-session', null);
    return {recovered: true, session: st.session_pk, refund_to: rec.funding_payer, close_sig, sweep_sig, lamports_returned: returned};
  },
};

export const sdkStep = {
  has: s => Object.prototype.hasOwnProperty.call(steps, s),
  run: (s, ctx) => steps[s](ctx),
};
