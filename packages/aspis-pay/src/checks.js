// Settlement checks the SDK adds after the browser wallet's own checks.
//
// Destination-pays withdrawals of native SOL: the WebAssembly settlement check
// (verify_settlement_24 in v2-browser-wallet/src/local_payment_v2.rs, unchanged here) accepts any
// destination balance in [expected - 5,000,000, expected] lamports, where expected = before +
// amount * unit. The SDK narrows the bound to the destination's measured cost: what it sent to the
// session account in the funding transaction minus what the sweep returned, both read from the
// finalized transaction metadata. It also requires the settlement transaction itself to credit the
// destination with exactly amount * unit.
import {SettlementCheckError} from './errors.js';

/** The WebAssembly check's tolerance for destination-pays native withdrawals, in lamports. */
export const WASM_DEST_PAYS_TOLERANCE = 5_000_000;

/**
 * Pure bound check. `cost` = the destination's known spend on fees and rent (lamports); when it is
 * unknown (null) the WebAssembly tolerance applies. Accepts iff expected - bound <= after <= expected.
 */
export function checkDestinationPaysDelta({before, after, credited, cost = null}) {
  for (const [k, v] of Object.entries({before, after, credited})) if (!Number.isSafeInteger(v) || v < 0) throw new TypeError(`${k} must be a non-negative safe integer`);
  if (cost !== null && (!Number.isSafeInteger(cost) || cost < 0)) throw new TypeError('cost must be a non-negative safe integer or null');
  const expected = before + credited;
  const bound = cost === null ? WASM_DEST_PAYS_TOLERANCE : cost;
  const ok = cost === null ? (after <= expected && after >= expected - bound) : (after === expected - cost);
  return {ok, expected, bound, shortfall: expected - after, exact: cost !== null};
}

/** Lamport change of `address` in a transaction (post - pre), from its metadata. */
export function balanceDelta(tx, address) {
  const m = tx?.transaction?.message;
  if (!m || !tx.meta) return null;
  const keys = [...m.accountKeys, ...(tx.meta.loadedAddresses?.writable || []), ...(tx.meta.loadedAddresses?.readonly || [])];
  const i = keys.indexOf(address);
  if (i < 0) return 0;
  return tx.meta.postBalances[i] - tx.meta.preBalances[i];
}

/**
 * Verify a settled destination-pays SOL withdrawal from chain data.
 * `outcome` is the flow result (fund_sig, sweep_sig, verify_sig); `getTx(sig)` returns finalized metadata.
 */
export async function verifyDestinationPays({destination, amountLamports, before, after, outcome, getTx}) {
  const settle = outcome.verify_sig ? await getTx(outcome.verify_sig) : null;
  const credit = settle ? balanceDelta(settle, destination) : null;
  if (credit !== null && credit !== amountLamports)
    throw new SettlementCheckError(`settlement credited ${credit} lamports to the destination, expected ${amountLamports}`, {credit, amountLamports});
  let cost = null;
  const fund = outcome.fund_sig ? await getTx(outcome.fund_sig) : null;
  if (fund) {
    const sweep = outcome.sweep_sig ? await getTx(outcome.sweep_sig) : null;
    const spent = -balanceDelta(fund, destination);
    const back = sweep ? balanceDelta(sweep, destination) : 0;
    if (spent !== null && back !== null) cost = Math.max(0, spent - back);
  }
  const r = checkDestinationPaysDelta({before, after, credited: amountLamports, cost});
  if (!r.ok) throw new SettlementCheckError(`destination balance ${after} outside [${r.expected - r.bound}, ${r.expected}] lamports`, r);
  return {...r, cost, settlement_credit: credit};
}
