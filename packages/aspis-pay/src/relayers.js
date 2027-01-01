// Relayer selection for the SDK. Probing, Kora detection and the cheapest-relayer rule are the
// browser wallet's (wallet/relayer-config.js, unchanged). The SDK adds a fee cap: a relayer whose
// fee for the operation exceeds `maxRelayerFee` (pool units) is never chosen. The browser wallet has
// no such cap, so a single responsive relayer could otherwise charge any fee the note covers.
import {DEFAULT_MAX_RELAYER_FEE, DEFAULT_RELAYERS_BY_CLUSTER, parseRelayerList, pickCheapestRelayer, resolveSubmissionTarget} from '../wallet/relayer-config.js';
import {NoRelayerError, RelayerFeeTooHighError, AspisError} from './errors.js';

/** Default fee cap in pool units (50 units = 0.050 SOL on the SOL pool; matches Rust and browser wallet). */
export {DEFAULT_MAX_RELAYER_FEE};

export function defaultRelayers(cluster) {
  return [...(DEFAULT_RELAYERS_BY_CLUSTER[cluster] || [])];
}

export function checkMaxRelayerFee(v) {
  if (v === Infinity) return v;
  if (!Number.isSafeInteger(v) || v < 0) throw new AspisError('maxRelayerFee must be a whole number of units, 0 or more, or Infinity', 'CONFIG');
  return v;
}

/**
 * Pure selection step: among responsive relayers, those whose fee for `kind` is at most the cap;
 * the cheapest of them (ties by list order). Returns {relay} or {error} (typed).
 */
export function selectRelayer(resolution, {kind = 'payment', maxRelayerFee = DEFAULT_MAX_RELAYER_FEE} = {}) {
  const field = kind === 'withdrawal' ? 'withdrawal' : 'transfer';
  const responsive = resolution?.responsive || [];
  if (!responsive.length) return {error: new NoRelayerError(resolution?.tried || [])};
  const within = responsive.filter(r => r[field] <= maxRelayerFee);
  if (!within.length) return {error: new RelayerFeeTooHighError(maxRelayerFee, responsive.map(r => ({base: r.base, fee: r[field]})))};
  return {relay: pickCheapestRelayer(within, kind)};
}

/** Probe `relayers` and choose one for `kind` under the fee cap. */
export async function chooseRelayer({relayers, kind, assetId, maxRelayerFee, fetchImpl, timeoutMs}) {
  const list = parseRelayerList(relayers).urls;
  const resolution = await resolveSubmissionTarget({relayers: list, mode: 'auto', assetId, kind, maxRelayerFee: Infinity, fetchImpl, timeoutMs});
  return {...selectRelayer(resolution, {kind, maxRelayerFee}), resolution};
}

export {parseRelayerList};
