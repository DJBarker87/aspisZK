// Thin caller around the Rust WASM PqAddress::decode / fingerprint export.
// Contains no Aspis address validation rules; only cheap non-Aspis recognisers
// (Solana Pay URI, plain 32-byte base58 Solana address) and short UI messages.
import init, { pq_address_inspect } from './pkg/demo_solflare_browser.js';
import { un58 } from './ordinary.js';

const ASCII_WS_EDGES = /^[ \t\n\r\f]+|[ \t\n\r\f]+$/g;

const ERROR_MESSAGES = {
  empty: 'Enter or scan an Aspis address.',
  solana_pay: 'That is a Solana Pay code, not an Aspis address.',
  solana_address: 'That is a plain Solana address, not a private Aspis address.',
  invalid_prefix: 'Not an Aspis address.',
  truncated: 'Incomplete Aspis address.',
  too_long: 'Aspis address is too long.',
  invalid_length: 'Incomplete Aspis address.',
  invalid_character: 'Aspis address contains an invalid character.',
  non_canonical_padding: 'Aspis address is damaged.',
  unsupported_version: 'Unsupported Aspis address version.',
  checksum_mismatch: 'Aspis address check failed. Check that nothing was changed.',
  invalid_owner_key: 'Aspis address key is invalid.',
  invalid_xwing_key: 'Aspis address key is invalid.',
  wasm_unavailable: 'Address checker could not start. Reload the page and try again.',
};

function isPlainSolanaAddress(trimmed) {
  if (trimmed.length < 32 || trimmed.length > 44) return false;
  try { return un58(trimmed).length === 32; } catch { return false; }
}

function fail(code) {
  return { ok: false, code, message: ERROR_MESSAGES[code] || 'Invalid Aspis address.' };
}

/**
 * Lazily initialises the page WASM module on first address check and delegates
 * all Aspis address parsing, canonicalisation, and fingerprinting to Rust's
 * `aspis_pq_notes::PqAddress::decode` via `pq_address_inspect`.
 *
 * If WASM cannot be initialised, fails closed with `wasm_unavailable` and no
 * fallback parser.
 */
export async function parsePqAddress(input, { initWasm = init, inspectFn = pq_address_inspect } = {}) {
  if (typeof input !== 'string') return fail('empty');
  const trimmed = input.replace(ASCII_WS_EDGES, '');
  if (!trimmed) return fail('empty');

  try {
    await initWasm();
  } catch {
    return fail('wasm_unavailable');
  }

  let res;
  try {
    res = JSON.parse(inspectFn(input));
  } catch {
    return fail('wasm_unavailable');
  }

  if (res && res.ok) {
    return {
      ok: true,
      address: res.canonical,
      version: res.version,
      fingerprint: res.fingerprint_raw,
      fingerprintGrouped: res.fingerprint,
      ownerHex: res.owner,
      xwingPublicHex: res.xwing_public,
    };
  }

  const code = res?.code || 'invalid_prefix';
  if (code === 'invalid_prefix') {
    if (/^solana:/i.test(trimmed)) return fail('solana_pay');
    if (isPlainSolanaAddress(trimmed)) return fail('solana_address');
  }
  return fail(code);
}
