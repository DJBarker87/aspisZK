// Wallet-signature key derivation. The wallet signs one fixed message; every long-term Aspis key comes from that signature.
//   signature  = ed25519 signMessage(MESSAGE)           (64 bytes, must be deterministic; checked by signing twice in test mode)
//   seed(info) = HKDF-SHA256(salt="aspis-wallet-seed-v1", ikm=signature, info=info, L=32)
//   info "account/N" -> identity N (spending/receiving key + viewing key via flow_identity_from_seed); account 0 is the main identity
//   info "solana/N"  -> ed25519 keypair seed for the demo's public (Solana) destination N
// Per-proof randomness (salts, proving coins) is NOT derived from the signature.
export const MESSAGE = 'Aspis key derivation\nSite: aspis.djbmaths.uk\nVersion: 1\nOnly sign this on aspis.djbmaths.uk.';
const enc = s => new TextEncoder().encode(s);
export async function hkdf(signature, info) {
  const key = await crypto.subtle.importKey('raw', signature, 'HKDF', false, ['deriveBits']);
  return new Uint8Array(await crypto.subtle.deriveBits({name: 'HKDF', hash: 'SHA-256', salt: enc('aspis-wallet-seed-v1'), info: enc(info)}, key, 256));
}
export async function signIn(provider, {check, verify, connected}) {
  const sign = async () => {
    const r = await provider.signMessage(enc(MESSAGE), 'utf8'), s = r?.signature ?? r;
    const sig = Uint8Array.from(s); if (sig.length !== 64) throw Error('signature length');
    if (!verify(connected, enc(MESSAGE), sig)) throw Error('signature invalid');
    return sig;
  };
  const first = await sign();
  if (check) {const second = await sign(); if (first.some((b, i) => b !== second[i])) throw Error('signature not deterministic');}
  return first;
}
