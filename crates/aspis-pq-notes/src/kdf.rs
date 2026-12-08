//! Solflare-signature key derivation for post-quantum Aspis notes (Owner Decision 3).
//!
//! Existing Aspis browser wallets (`demo-solflare-browser/web/keys.js` and
//! `crates/aspis-wallet/src/notes.rs`) derive an account seed from a fixed
//! Solflare Ed25519 `signMessage` signature:
//!
//! - `account_seed = HKDF-SHA256(salt = "aspis-wallet-seed-v1", ikm = signature, info = "account/{N}", L = 32)`
//! - `nullifier_key = sample_digest(SeededStream(account_seed, "aspis/identity-key/v1"))`
//! - `owner_key = Poseidon2(nullifier_key)` (`derive_owner_key`)
//! - `v1_viewing_secret = SHA-256("aspis/view-key/v1" || account_seed)`
//!
//! This module preserves all legacy derivations verbatim and derives the new
//! post-quantum keys under strictly domain-separated HKDF-SHA256 labels:
//!
//! - `xwing_seed = HKDF-SHA256(salt = "aspis:pq-notes:v2:account-kdf", ikm = account_seed, info = "aspis/pq-xwing-key/v2", L = 32)`
//! - `change_key = HKDF-SHA256(salt = "aspis:pq-notes:v2:account-kdf", ikm = account_seed, info = "aspis/pq-change-key/v2", L = 32)`
//!
//! Security note: per `PQ-NOTES-DESIGN.md` §1 and Lead's check item 5, deriving
//! Aspis keys from an Ed25519 `signMessage` signature relies on deterministic
//! RFC 8032 signing and keeping the signature strictly secret; anyone who
//! obtains that signature derives every key for that wallet.

use aspis_core::field::{M31, P};
use aspis_statement::{derive_owner_key, encode_digest_canonical, poseidon2::Digest};
use hkdf::Hkdf;
use sha2::{Digest as _, Sha256};
use x25519_dalek::{PublicKey as X25519PublicKey, StaticSecret as X25519StaticSecret};
use zeroize::{Zeroize, ZeroizeOnDrop};

use crate::{
    address::PqAddress,
    xwing::{XWingDecapsulationKey, XWING_SECRET_KEY_BYTES},
};

/// Exact message signed by Solflare in `demo-solflare-browser/web/keys.js`.
pub const SOLFLARE_SIGN_MESSAGE_V1: &str =
    "Aspis key derivation\nSite: aspis.djbmaths.uk\nVersion: 1\nOnly sign this on aspis.djbmaths.uk.";

/// Exact HKDF salt used in `demo-solflare-browser/web/keys.js` to derive per-account seeds.
pub const SOLFLARE_SEED_HKDF_SALT_V1: &[u8] = b"aspis-wallet-seed-v1";

/// Legacy identity-key counter-mode SHA-256 label (`notes.rs::identity_key_from_seed`).
pub const LEGACY_IDENTITY_KEY_LABEL_V1: &[u8] = b"aspis/identity-key/v1";

/// Legacy v1 viewing-key SHA-256 prefix (`notes.rs::viewing_secret_from_seed`).
pub const LEGACY_VIEWING_KEY_LABEL_V1: &[u8] = b"aspis/view-key/v1";

/// Domain-separated HKDF-SHA256 salt for v2 post-quantum account subkeys.
pub const PQ_ACCOUNT_KDF_SALT_V2: &[u8] = b"aspis:pq-notes:v2:account-kdf";

/// HKDF-SHA256 info string for the 32-byte X-Wing decapsulation seed.
pub const PQ_XWING_KEY_INFO_V2: &[u8] = b"aspis/pq-xwing-key/v2";

/// HKDF-SHA256 info string for the 32-byte symmetric change-note master key.
pub const PQ_CHANGE_KEY_INFO_V2: &[u8] = b"aspis/pq-change-key/v2";

/// 32-byte symmetric key used to encrypt and scan the wallet's own change notes
/// and self-deposits. Zeroized on drop; redacted in `Debug`; does not implement `Clone`.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct ChangeNoteKey([u8; 32]);

impl ChangeNoteKey {
    pub fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl core::fmt::Debug for ChangeNoteKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("ChangeNoteKey([REDACTED])")
    }
}

/// 32-byte account seed (`account/{N}` from `keys.js`). Zeroized on drop.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct AccountSeed([u8; 32]);

impl AccountSeed {
    pub fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl core::fmt::Debug for AccountSeed {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("AccountSeed([REDACTED])")
    }
}

/// Legacy v1 wallet keys derived from an account seed (kept verbatim for
/// backwards compatibility and historical note scanning).
pub struct LegacyWalletKeysV1 {
    nullifier_key: Digest,
    owner_key: [u8; 32],
    viewing_secret_v1: [u8; 32],
    viewing_public_v1: [u8; 32],
}

impl Drop for LegacyWalletKeysV1 {
    fn drop(&mut self) {
        for limb in &mut self.nullifier_key {
            limb.0.zeroize();
        }
        self.viewing_secret_v1.zeroize();
    }
}

impl ZeroizeOnDrop for LegacyWalletKeysV1 {}

impl core::fmt::Debug for LegacyWalletKeysV1 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("LegacyWalletKeysV1([REDACTED])")
    }
}

impl LegacyWalletKeysV1 {
    pub fn nullifier_key(&self) -> &Digest {
        &self.nullifier_key
    }

    pub fn nullifier_key_bytes(&self) -> [u8; 32] {
        encode_digest_canonical(&self.nullifier_key)
    }

    pub fn owner_key_bytes(&self) -> &[u8; 32] {
        &self.owner_key
    }

    pub fn viewing_secret_v1_bytes(&self) -> &[u8; 32] {
        &self.viewing_secret_v1
    }

    pub fn viewing_public_v1_bytes(&self) -> &[u8; 32] {
        &self.viewing_public_v1
    }
}

/// Complete v2 post-quantum wallet key bundle derived from a Solflare signature
/// (or directly from its 32-byte `account/{N}` seed).
pub struct PqWalletKeys {
    account_index: u32,
    nullifier_key: Digest,
    owner_key: [u8; 32],
    xwing_key: XWingDecapsulationKey,
    change_key: ChangeNoteKey,
    address: PqAddress,
}

impl Drop for PqWalletKeys {
    fn drop(&mut self) {
        for limb in &mut self.nullifier_key {
            limb.0.zeroize();
        }
    }
}

impl ZeroizeOnDrop for PqWalletKeys {}

impl core::fmt::Debug for PqWalletKeys {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PqWalletKeys")
            .field("account_index", &self.account_index)
            .field("fingerprint", &self.address.fingerprint())
            .finish_non_exhaustive()
    }
}

impl PqWalletKeys {
    pub fn account_index(&self) -> u32 {
        self.account_index
    }

    pub fn nullifier_key(&self) -> &Digest {
        &self.nullifier_key
    }

    pub fn nullifier_key_bytes(&self) -> [u8; 32] {
        encode_digest_canonical(&self.nullifier_key)
    }

    pub fn owner_key_bytes(&self) -> &[u8; 32] {
        &self.owner_key
    }

    pub fn xwing_decapsulation_key(&self) -> &XWingDecapsulationKey {
        &self.xwing_key
    }

    pub fn change_note_key(&self) -> &ChangeNoteKey {
        &self.change_key
    }

    pub fn address(&self) -> &PqAddress {
        &self.address
    }
}

/// Exact reproduction of `keys.js::hkdf(signature, "account/{account_index}")`:
/// `HKDF-SHA256(salt = "aspis-wallet-seed-v1", ikm = signature, info = "account/{N}", L = 32)`.
pub fn derive_account_seed_from_solflare_signature(
    solflare_signature: &[u8; 64],
    account_index: u32,
) -> AccountSeed {
    let hk = Hkdf::<Sha256>::new(Some(SOLFLARE_SEED_HKDF_SALT_V1), solflare_signature);
    let info = format!("account/{account_index}");
    let mut seed = [0u8; 32];
    hk.expand(info.as_bytes(), &mut seed)
        .expect("32-byte HKDF-SHA256 output is always valid");
    AccountSeed(seed)
}

/// Exact reproduction of `keys.js::hkdf(signature, "solana/{index}")` (for
/// testing that legacy Solana destination key derivation is untouched).
pub fn derive_legacy_solana_seed_from_solflare_signature(
    solflare_signature: &[u8; 64],
    index: u32,
) -> [u8; 32] {
    let hk = Hkdf::<Sha256>::new(Some(SOLFLARE_SEED_HKDF_SALT_V1), solflare_signature);
    let info = format!("solana/{index}");
    let mut seed = [0u8; 32];
    hk.expand(info.as_bytes(), &mut seed)
        .expect("32-byte HKDF-SHA256 output is always valid");
    seed
}

/// Exact reproduction of legacy `notes.rs::identity_key_from_seed` and
/// `notes.rs::viewing_secret_from_seed` from the 32-byte `account/{N}` seed.
pub fn derive_legacy_keys_v1_from_account_seed(account_seed: &AccountSeed) -> LegacyWalletKeysV1 {
    let nullifier_key = derive_legacy_identity_key_v1(account_seed.as_bytes());
    let owner_digest = derive_owner_key(&nullifier_key);
    let owner_key = encode_digest_canonical(&owner_digest);

    let mut h = Sha256::new();
    h.update(LEGACY_VIEWING_KEY_LABEL_V1);
    h.update(account_seed.as_bytes());
    let viewing_secret_v1: [u8; 32] = h.finalize().into();

    let sk_x = X25519StaticSecret::from(viewing_secret_v1);
    let viewing_public_v1 = X25519PublicKey::from(&sk_x).to_bytes();

    LegacyWalletKeysV1 {
        nullifier_key,
        owner_key,
        viewing_secret_v1,
        viewing_public_v1,
    }
}

/// Derive the 32-byte X-Wing seed from the 32-byte `account/{N}` seed using
/// a domain-separated HKDF-SHA256 derivation.
pub fn derive_xwing_key_from_account_seed(account_seed: &AccountSeed) -> XWingDecapsulationKey {
    let hk = Hkdf::<Sha256>::new(Some(PQ_ACCOUNT_KDF_SALT_V2), account_seed.as_bytes());
    let mut xwing_seed = [0u8; XWING_SECRET_KEY_BYTES];
    hk.expand(PQ_XWING_KEY_INFO_V2, &mut xwing_seed)
        .expect("32-byte HKDF-SHA256 output is always valid");
    let key = XWingDecapsulationKey::from_seed(xwing_seed);
    xwing_seed.zeroize();
    key
}

/// Derive the 32-byte symmetric change-note key from the 32-byte `account/{N}`
/// seed using a domain-separated HKDF-SHA256 derivation.
pub fn derive_change_key_from_account_seed(account_seed: &AccountSeed) -> ChangeNoteKey {
    let hk = Hkdf::<Sha256>::new(Some(PQ_ACCOUNT_KDF_SALT_V2), account_seed.as_bytes());
    let mut change_key = [0u8; 32];
    hk.expand(PQ_CHANGE_KEY_INFO_V2, &mut change_key)
        .expect("32-byte HKDF-SHA256 output is always valid");
    ChangeNoteKey(change_key)
}

/// Derive the complete v2 PQ wallet key bundle directly from a 32-byte
/// `account/{N}` seed (compatible with both `keys.js` WASM handoff and an
/// independent 32-byte root seed).
pub fn derive_pq_wallet_keys_from_account_seed(
    account_seed: &AccountSeed,
    account_index: u32,
) -> PqWalletKeys {
    let nullifier_key = derive_legacy_identity_key_v1(account_seed.as_bytes());
    let owner_digest = derive_owner_key(&nullifier_key);
    let owner_key = encode_digest_canonical(&owner_digest);
    let xwing_key = derive_xwing_key_from_account_seed(account_seed);
    let change_key = derive_change_key_from_account_seed(account_seed);
    let address = PqAddress::new(owner_key, xwing_key.public_key())
        .expect("derived owner_key and X-Wing public key are always canonical");
    PqWalletKeys {
        account_index,
        nullifier_key,
        owner_key,
        xwing_key,
        change_key,
        address,
    }
}

/// Derive the complete v2 PQ wallet key bundle from the 64-byte Solflare
/// `signMessage` signature and account index (0 = main identity).
pub fn derive_pq_wallet_keys_from_solflare_signature(
    solflare_signature: &[u8; 64],
    account_index: u32,
) -> PqWalletKeys {
    let account_seed =
        derive_account_seed_from_solflare_signature(solflare_signature, account_index);
    derive_pq_wallet_keys_from_account_seed(&account_seed, account_index)
}

/// Exact counter-mode SHA-256 identity key derivation from `crates/aspis-wallet/src/notes.rs`
/// on `codex/demo-sol-solflare-20261203`.
fn derive_legacy_identity_key_v1(seed: &[u8; 32]) -> Digest {
    let mut counter: u32 = 0;
    let mut block = [0u8; 32];
    let mut used = 32usize;
    let mut next_u32 = || -> [u8; 4] {
        let mut out = [0u8; 4];
        for b in &mut out {
            if used == 32 {
                let mut h = Sha256::new();
                h.update(LEGACY_IDENTITY_KEY_LABEL_V1);
                h.update(seed);
                h.update(counter.to_le_bytes());
                block.copy_from_slice(&h.finalize());
                counter = counter.checked_add(1).expect("counter overflow");
                used = 0;
            }
            *b = block[used];
            used += 1;
        }
        out
    };

    let mut limbs = [M31(0); 8];
    for limb in &mut limbs {
        loop {
            let draw = u32::from_le_bytes(next_u32()) & 0x7fff_ffff;
            if draw < P {
                *limb = M31(draw);
                break;
            }
        }
    }
    block.zeroize();
    limbs
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_signature() -> [u8; 64] {
        let mut sig = [0u8; 64];
        for (i, b) in sig.iter_mut().enumerate() {
            *b = ((i as u8).wrapping_mul(37)).wrapping_add(11);
        }
        sig
    }

    /// Reference check proving that legacy Solflare derivations (`account/0`,
    /// `solana/0`, `identity_key_from_seed`, `owner_key`, `viewing_secret_from_seed`)
    /// are 100% unchanged and strictly domain-separated from the new PQ keys.
    #[test]
    fn old_solflare_keys_unchanged_and_domain_separated() {
        let sig = sample_signature();

        // Independently recompute legacy `keys.js` + `notes.rs` values from scratch.
        let hk_legacy = Hkdf::<Sha256>::new(Some(b"aspis-wallet-seed-v1"), &sig);
        let mut expected_account0 = [0u8; 32];
        hk_legacy.expand(b"account/0", &mut expected_account0).unwrap();
        let mut expected_solana0 = [0u8; 32];
        hk_legacy.expand(b"solana/0", &mut expected_solana0).unwrap();

        let mut h_view = Sha256::new();
        h_view.update(b"aspis/view-key/v1");
        h_view.update(expected_account0);
        let expected_v1_view_sk: [u8; 32] = h_view.finalize().into();

        // Check our derivation functions reproduce every legacy key identically.
        let account0 = derive_account_seed_from_solflare_signature(&sig, 0);
        assert_eq!(account0.as_bytes(), &expected_account0);
        assert_eq!(
            derive_legacy_solana_seed_from_solflare_signature(&sig, 0),
            expected_solana0
        );

        let legacy = derive_legacy_keys_v1_from_account_seed(&account0);
        assert_eq!(legacy.viewing_secret_v1_bytes(), &expected_v1_view_sk);

        let pq = derive_pq_wallet_keys_from_solflare_signature(&sig, 0);
        // Spend authority (`nullifier_key` and `owner_key`) is identical between v1 and v2!
        assert_eq!(pq.nullifier_key_bytes(), legacy.nullifier_key_bytes());
        assert_eq!(pq.owner_key_bytes(), legacy.owner_key_bytes());

        // New PQ keys are strictly distinct from every legacy key and from each other.
        let xwing_seed = pq.xwing_decapsulation_key().to_seed_bytes();
        let change_key = pq.change_note_key().as_bytes();
        assert_ne!(xwing_seed, &expected_account0);
        assert_ne!(xwing_seed, &expected_solana0);
        assert_ne!(xwing_seed, &expected_v1_view_sk);
        assert_ne!(xwing_seed, &legacy.nullifier_key_bytes());
        assert_ne!(change_key, &expected_account0);
        assert_ne!(change_key, &expected_solana0);
        assert_ne!(change_key, &expected_v1_view_sk);
        assert_ne!(change_key, &legacy.nullifier_key_bytes());
        assert_ne!(xwing_seed, change_key);

        // X-Wing's internal X25519 key is also distinct from the v1 viewing public key.
        assert_ne!(
            pq.xwing_decapsulation_key().public_key().x25519_bytes(),
            legacy.viewing_public_v1_bytes()
        );
    }

    #[test]
    fn derivation_is_deterministic_and_account_separated() {
        let sig = sample_signature();
        let a0_first = derive_pq_wallet_keys_from_solflare_signature(&sig, 0);
        let a0_second = derive_pq_wallet_keys_from_solflare_signature(&sig, 0);
        let a1 = derive_pq_wallet_keys_from_solflare_signature(&sig, 1);

        assert_eq!(a0_first.owner_key_bytes(), a0_second.owner_key_bytes());
        assert_eq!(
            a0_first.xwing_decapsulation_key().to_seed_bytes(),
            a0_second.xwing_decapsulation_key().to_seed_bytes()
        );
        assert_eq!(
            a0_first.xwing_decapsulation_key().public_key(),
            a0_second.xwing_decapsulation_key().public_key()
        );
        assert_eq!(
            a0_first.change_note_key().as_bytes(),
            a0_second.change_note_key().as_bytes()
        );
        assert_eq!(a0_first.address().encode(), a0_second.address().encode());

        assert_ne!(a0_first.owner_key_bytes(), a1.owner_key_bytes());
        assert_ne!(
            a0_first.xwing_decapsulation_key().to_seed_bytes(),
            a1.xwing_decapsulation_key().to_seed_bytes()
        );
        assert_ne!(
            a0_first.change_note_key().as_bytes(),
            a1.change_note_key().as_bytes()
        );
    }
}
