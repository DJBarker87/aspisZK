// Relayer endpoint configuration, Automatic cheapest-relayer selection, Kora gateway
// auto-detection, withdrawal linkage checks, and self-submission fallback (Client R17).

export const RELAYER_LIST_STORAGE_KEY = 'aspis-v2-relayers';
export const SUBMIT_MODE_STORAGE_KEY = 'aspis-v2-submit-mode';
export const WITHDRAWAL_FEE_CHOICE_STORAGE_KEY = 'aspis-v2-withdrawal-fee-choice';
export const LINKED_ADDRESSES_STORAGE_KEY = 'aspis-v2-linked-addresses';

export const DEFAULT_MAX_RELAYER_FEE = 50;

export const PRIVACY_SELF_SUBMIT_NOTE =
  'Your Solana paying address is visible on chain when you submit a payment yourself.';
export const WITHDRAWAL_LINKAGE_WARNING =
  'The wallet paying the fee will be publicly linked to the address you withdraw to; use a relayer to avoid this.';
export const WITHDRAWAL_DEST_PAYS_NOTE =
  'The destination address pays its own Solana fee and temporary rent (private if its SOL came from an unrelated source).';

export const DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
export const EDGENET_GENESIS = 'AE5oKD8UMTERYvmqBFaUepp6YFXUHzaeZfsxm4swKqFC';
export const MAINNET_GENESIS = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d';

// Built-in test relayer lists (Kora + Aspis gateway endpoints) for devnet and Edgenet.
// Mainnet ships empty by design: operators and users configure their own relayer list.
export const DEFAULT_RELAYERS_BY_CLUSTER = Object.freeze({
  devnet: Object.freeze(['https://aspis.djbmaths.uk/relay/devnet']),
  edgenet: Object.freeze(['https://aspis.djbmaths.uk/relay/edgenet']),
  mainnet: Object.freeze([]),
});

/**
 * Identify the Solana cluster key (`'devnet' | 'edgenet' | 'mainnet' | 'localnet'`)
 * from runtime wallet configuration.
 */
export function detectClusterKey(config) {
  const genesis = config?.deployment?.genesis_hash || config?.genesis_hash || '';
  if (genesis === DEVNET_GENESIS) return 'devnet';
  if (genesis === EDGENET_GENESIS) return 'edgenet';
  if (genesis === MAINNET_GENESIS) return 'mainnet';
  const name = String(config?.cluster || '').trim().toLowerCase();
  if (name === 'devnet') return 'devnet';
  if (name === 'edgenet' || name === 'edgenet-pq') return 'edgenet';
  if (name === 'mainnet' || name === 'mainnet-beta') return 'mainnet';
  return 'localnet';
}

/**
 * Return the built-in default relayer list for the active cluster.
 * Devnet and Edgenet include the public Kora demo endpoints; mainnet and localnet are empty.
 */
export function defaultRelayersForConfig(config) {
  const key = detectClusterKey(config);
  const builtIn = DEFAULT_RELAYERS_BY_CLUSTER[key];
  return builtIn ? [...builtIn] : [];
}

/**
 * Validate and normalise a single relayer endpoint URL.
 * Accepts same-origin paths (starting with '/'), HTTPS URLs, and loopback HTTP URLs for local testing.
 * Rejects plain HTTP to non-loopback hosts and unknown schemes.
 */
export function normalizeRelayerUrl(raw) {
  if (typeof raw !== 'string') return null;
  const s = raw.trim();
  if (!s) return null;
  if (s.startsWith('/')) {
    if (s.startsWith('//')) return null;
    return s.replace(/\/+$/, '') || '/';
  }
  let u;
  try {
    u = new URL(s);
  } catch {
    return null;
  }
  if (u.protocol === 'https:') {
    return u.href.replace(/\/+$/, '');
  }
  if (u.protocol === 'http:') {
    const h = u.hostname;
    if (h === '127.0.0.1' || h === 'localhost' || h === '[::1]') {
      return u.href.replace(/\/+$/, '');
    }
    return null;
  }
  return null;
}

/**
 * Parse a user-editable list of relayer endpoints (array or newline/comma-separated string).
 * Returns `{ urls, invalid }` with deduplicated valid URLs in order.
 */
export function parseRelayerList(input) {
  const rawItems = Array.isArray(input)
    ? input
    : typeof input === 'string'
      ? input.split(/[\r\n,]+/)
      : [];
  const urls = [];
  const invalid = [];
  const seen = new Set();
  for (const item of rawItems) {
    const trimmed = String(item ?? '').trim();
    if (!trimmed || trimmed.startsWith('#')) continue;
    const norm = normalizeRelayerUrl(trimmed);
    if (!norm) {
      invalid.push(trimmed);
      continue;
    }
    if (!seen.has(norm)) {
      seen.add(norm);
      urls.push(norm);
    }
  }
  return { urls, invalid };
}

/**
 * Load known addresses linked to the user's depositing wallet(s).
 */
export function loadLinkedAddresses(storage) {
  if (!storage) return [];
  try {
    const raw = storage.getItem(LINKED_ADDRESSES_STORAGE_KEY);
    if (!raw) return [];
    const parsed = JSON.parse(raw);
    if (!Array.isArray(parsed)) return [];
    return [...new Set(parsed.filter(x => typeof x === 'string' && x.trim().length > 0))];
  } catch {
    return [];
  }
}

export function recordLinkedAddress(storage, address) {
  if (!storage || typeof address !== 'string' || !address.trim()) return [];
  const current = loadLinkedAddresses(storage);
  if (!current.includes(address.trim())) {
    current.push(address.trim());
    try {
      storage.setItem(LINKED_ADDRESSES_STORAGE_KEY, JSON.stringify(current));
    } catch {
      // Storage may be unavailable in restricted contexts.
    }
  }
  return current;
}

/**
 * Return true only when the chosen withdrawal fee payer is the depositing wallet
 * or another address the wallet knows is linked to it.
 */
export function shouldShowWithdrawalLinkageWarning({ feePayer, knownLinkedAddresses }) {
  if (!feePayer || typeof feePayer !== 'string') return false;
  const set = knownLinkedAddresses instanceof Set
    ? knownLinkedAddresses
    : new Set(Array.isArray(knownLinkedAddresses) ? knownLinkedAddresses : []);
  return set.has(feePayer.trim());
}

/**
 * Load relayer list and submission preferences from storage, seeded from runtime config
 * or cluster defaults if the user has not saved a custom list yet.
 * Default mode is `'auto'` (Automatic) and default withdrawal fee choice is `'relayer'`.
 */
export function loadRelayerPrefs(storage, config, params) {
  let configList;
  if (Array.isArray(config?.relayers)) {
    configList = config.relayers;
  } else if (typeof config?.relayer === 'string' && config.relayer.trim()) {
    configList = [config.relayer];
  } else {
    configList = defaultRelayersForConfig(config);
  }
  let urls = parseRelayerList(configList).urls;
  let mode = 'auto';
  let withdrawalFeeChoice = 'relayer'; // 'relayer' | 'destination' | 'connected'

  if (storage) {
    try {
      const savedList = storage.getItem(RELAYER_LIST_STORAGE_KEY);
      if (savedList !== null) {
        const parsed = JSON.parse(savedList);
        if (Array.isArray(parsed)) urls = parseRelayerList(parsed).urls;
      }
      const savedMode = storage.getItem(SUBMIT_MODE_STORAGE_KEY);
      if (savedMode === 'self' || savedMode === 'auto') mode = savedMode;
      const savedWd = storage.getItem(WITHDRAWAL_FEE_CHOICE_STORAGE_KEY);
      if (savedWd === 'relayer' || savedWd === 'destination' || savedWd === 'connected') {
        withdrawalFeeChoice = savedWd;
      }
    } catch {
      // Ignore corrupt storage entries and keep defaults.
    }
  }

  if (params && typeof params.get === 'function') {
    const qRelayers = params.get('relayers');
    if (qRelayers !== null) {
      urls = parseRelayerList(qRelayers).urls;
    }
    if (params.get('relayer') === '0') {
      mode = 'self';
    } else if (params.get('relayer') === '1') {
      mode = 'auto';
    }
    const qWd = params.get('withdrawal_fee');
    if (qWd === 'relayer' || qWd === 'destination' || qWd === 'connected') {
      withdrawalFeeChoice = qWd;
    }
  }

  return { urls, mode, withdrawalFeeChoice };
}

export function saveRelayerPrefs(storage, { urls, mode, withdrawalFeeChoice }) {
  if (!storage) return;
  try {
    storage.setItem(RELAYER_LIST_STORAGE_KEY, JSON.stringify(parseRelayerList(urls).urls));
    storage.setItem(SUBMIT_MODE_STORAGE_KEY, mode === 'self' ? 'self' : 'auto');
    if (withdrawalFeeChoice === 'relayer' || withdrawalFeeChoice === 'destination' || withdrawalFeeChoice === 'connected') {
      storage.setItem(WITHDRAWAL_FEE_CHOICE_STORAGE_KEY, withdrawalFeeChoice);
    }
  } catch {
    // Storage may be unavailable in restricted contexts.
  }
}

async function fetchWithTimeout(fetchImpl, url, opts, timeoutMs) {
  if (typeof AbortController !== 'function' || !timeoutMs) {
    return await fetchImpl(url, opts);
  }
  const ac = new AbortController();
  const timer = setTimeout(() => ac.abort(), timeoutMs);
  try {
    return await fetchImpl(url, { ...opts, signal: ac.signal });
  } finally {
    clearTimeout(timer);
  }
}

/**
 * Pick the cheapest responsive relayer for a given operation (`'payment'` or `'withdrawal'`).
 * Ties break by the relayer's position in the configured list.
 */
export function pickCheapestRelayer(responsive, kind = 'payment') {
  if (!Array.isArray(responsive) || responsive.length === 0) return null;
  const field = kind === 'withdrawal' ? 'withdrawal' : 'transfer';
  let best = responsive[0];
  for (let i = 1; i < responsive.length; i++) {
    const cand = responsive[i];
    if (cand[field] < best[field] || (cand[field] === best[field] && cand.index < best.index)) {
      best = cand;
    }
  }
  return best;
}

/**
 * Probe all configured relayers and resolve the active submission target:
 * - If `mode === 'self'`, returns `{ mode: 'self', relay: null, fallback: false, tried: [], responsive: [] }`.
 * - If `relayers` is empty, returns `{ mode: 'self', relay: null, fallback: false, tried: [], responsive: [] }`.
 * - Otherwise probes `GET <base>/fees` on every endpoint concurrently, detects whether each
 *   endpoint is a Kora gateway (`protocol: 'kora'`) or `relayer_v2`, and selects the cheapest
 *   responsive relayer for `kind` (breaking ties by list order).
 * - If every configured relayer fails, returns `mode: 'self'` with `fallback: true`.
 */
export async function resolveSubmissionTarget({
  relayers,
  mode = 'auto',
  assetId = 1,
  kind = 'payment',
  maxRelayerFee = DEFAULT_MAX_RELAYER_FEE,
  fetchImpl = globalThis.fetch,
  timeoutMs = 5000,
}) {
  const cap = maxRelayerFee === Infinity ? Infinity : (Number.isSafeInteger(maxRelayerFee) && maxRelayerFee >= 0 ? maxRelayerFee : DEFAULT_MAX_RELAYER_FEE);
  if (mode === 'self') {
    return {
      mode: 'self',
      relay: null,
      cheapestTransfer: null,
      cheapestWithdrawal: null,
      responsive: [],
      fallback: false,
      feeCapExceeded: false,
      cap,
      tried: [],
    };
  }
  const list = parseRelayerList(relayers).urls;
  if (list.length === 0) {
    return {
      mode: 'self',
      relay: null,
      cheapestTransfer: null,
      cheapestWithdrawal: null,
      responsive: [],
      fallback: false,
      feeCapExceeded: false,
      cap,
      tried: [],
    };
  }
  const probes = await Promise.all(
    list.map(async (base, index) => {
      try {
        const resp = await fetchWithTimeout(fetchImpl, `${base}/fees`, { cache: 'no-store' }, timeoutMs);
        if (!resp || !resp.ok) {
          return { ok: false, tried: { base, ok: false, error: `HTTP ${resp ? resp.status : 'error'}` } };
        }
        const f = await resp.json();
        const row = Array.isArray(f?.fee_table)
          ? f.fee_table.find(r => Array.isArray(r) && Number(r[0]) === Number(assetId))
          : null;
        if (!f || typeof f.payout_account !== 'string' || !f.payout_account || !row) {
          return { ok: false, tried: { base, ok: false, error: 'missing fee table row for asset' } };
        }
        const transfer = Number(row[1]);
        const withdrawal = Number(row[2]);
        if (!Number.isSafeInteger(transfer) || transfer < 0 || !Number.isSafeInteger(withdrawal) || withdrawal < 0) {
          return { ok: false, tried: { base, ok: false, error: 'invalid fee values' } };
        }
        const isKora = f.protocol === 'kora' || f.mode === 'kora-paid' || (typeof f.kora_signer === 'string' && f.kora_signer.length > 0);
        const txVersion = Number(f.tx_version) === 2 ? 2 : 1;
        const entry = {
          index,
          base,
          protocol: isKora ? 'kora' : 'relayer_v2',
          paid_gateway: isKora,
          kora_signer: typeof f.kora_signer === 'string' ? f.kora_signer : null,
          tx_version: txVersion,
          signature_scheme: typeof f.signature_scheme === 'string' ? f.signature_scheme : (txVersion === 2 ? 'ml-dsa-44' : 'ed25519'),
          carrier_program: typeof f.carrier_program === 'string' ? f.carrier_program : null,
          payout: f.payout_account,
          transfer,
          withdrawal,
          deposit_sponsor: f.deposit_sponsor || null,
        };
        return {
          ok: true,
          entry,
          tried: { base, ok: true, protocol: entry.protocol, transfer, withdrawal },
        };
      } catch (err) {
        return { ok: false, tried: { base, ok: false, error: String(err?.message || err) } };
      }
    }),
  );

  const tried = probes.map(p => p.tried);
  const responsive = probes.filter(p => p.ok).map(p => p.entry);
  if (responsive.length === 0) {
    return {
      mode: 'self',
      relay: null,
      cheapestTransfer: null,
      cheapestWithdrawal: null,
      responsive: [],
      fallback: true,
      feeCapExceeded: false,
      cap,
      tried,
    };
  }
  const transferWithin = responsive.filter(r => r.transfer <= cap);
  const withdrawalWithin = responsive.filter(r => r.withdrawal <= cap);
  const cheapestTransfer = pickCheapestRelayer(transferWithin, 'payment');
  const cheapestWithdrawal = pickCheapestRelayer(withdrawalWithin, 'withdrawal');
  const relay = kind === 'withdrawal' ? cheapestWithdrawal : cheapestTransfer;
  if (!relay) {
    return {
      mode: 'self',
      relay: null,
      cheapestTransfer,
      cheapestWithdrawal,
      responsive,
      fallback: true,
      feeCapExceeded: true,
      cap,
      tried,
    };
  }
  return {
    mode: 'relayer',
    relay,
    cheapestTransfer,
    cheapestWithdrawal,
    responsive,
    fallback: false,
    feeCapExceeded: false,
    cap,
    tried,
  };
}
