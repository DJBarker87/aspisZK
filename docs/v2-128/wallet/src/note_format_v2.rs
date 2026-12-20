//! Single-source-of-truth note construction, salt derivation, deposit-salt handling,
//! commitment derivation, nullifier derivation, and width-24 identity key derivation
//! for the Aspis V2 wallet.
//!
//! Current target: `V2-PIN-2` (`docs/v2-128/V2-PIN-2.md`), where every note carries
//! a random canonical 40-byte `Digest24` salt and nullifiers are
//! `derive_nullifier_24(&nullifier_key, &salt)`.
//!
//! Every created note resamples its salt until `commitment[9] != M31::ZERO`
//! (`accepted_commitment_24`, matching V1 `crates/aspis-wallet/src/notes.rs:60-62`).
//! Secret note types redact `Debug` and zeroise on drop (`ZeroizeOnDrop`).

use aspis_core::field::{M31, P};
use aspis_statement::poseidon24::{
    decode_digest24_canonical, derive_nullifier_24, derive_owner_key_24,
    encode_digest24_canonical, note_commitment_24, Digest24, POSEIDON24_DIGEST_BYTES,
};
use aspis_statement::VALUE_LIMIT;
use core::fmt;
use sha2::{Digest as _, Sha256};
use zeroize::{Zeroize, ZeroizeOnDrop};

/// Active note-format profile identifier.
pub const NOTE_FORMAT_VERSION: &str = "v2-pin2";

/// Width-24 canonical digest byte length (`10` M31 limbs, little-endian).
pub const DIGEST24_BYTES: usize = POSEIDON24_DIGEST_BYTES; // 40

/// Domain tag for deriving a width-24 spending (`nullifier_key`) from a 32-byte account seed.
const IDENTITY_KEY_24_DOMAIN: &[u8] = b"aspis:v2:identity-nullifier-key:w24:v1";

/// Domain tag for expanding 32 bytes of CSPRNG entropy into a canonical 40-byte `Digest24` salt.
const RANDOM_SALT_24_DOMAIN: &[u8] = b"aspis:v2:note-salt:w24:pin2";

/// Domain tag for deposit-salt derivation (isolated here for V2-PIN-3 `FAERIE-V2.md`).
const DEPOSIT_SALT_24_DOMAIN: &[u8] = b"aspis:v2:deposit-salt:w24:pin2";

/// Errors returned by width-24 note construction and validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteFormatError {
    EntropyFailed,
    NonCanonicalDigest,
    InvalidValue,
    InvalidAssetId,
    ZeroValueNotAllowed,
    OwnerKeyMismatch,
}

/// Sentinel acceptance rule for width-24 note commitments (`cm[9] != 0`), matching V1
/// `crates/aspis-wallet/src/notes.rs:60-62` and `PairLeafWitness24::two_outputs`.
pub fn accepted_commitment_24(commitment: &Digest24) -> bool {
    commitment[9] != M31::ZERO
}

/// Validated canonical width-24 note opening (`owner_key`, `value`, `asset_id`, `salt`).
/// Redacts secret fields in `Debug` and zeroises memory on drop.
#[derive(Clone, PartialEq, Eq)]
pub struct NoteOpening24 {
    owner_key: [u8; DIGEST24_BYTES],
    value: u32,
    asset_id: u32,
    salt: [u8; DIGEST24_BYTES],
}

impl fmt::Debug for NoteOpening24 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NoteOpening24")
            .field("owner_key", &"<redacted>")
            .field("value", &self.value)
            .field("asset_id", &self.asset_id)
            .field("salt", &"<redacted>")
            .finish()
    }
}

impl Zeroize for NoteOpening24 {
    fn zeroize(&mut self) {
        self.owner_key.zeroize();
        self.value.zeroize();
        self.asset_id.zeroize();
        self.salt.zeroize();
    }
}

impl Drop for NoteOpening24 {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for NoteOpening24 {}

impl NoteOpening24 {
    pub fn new(
        owner_key: [u8; DIGEST24_BYTES],
        value: u32,
        asset_id: u32,
        salt: [u8; DIGEST24_BYTES],
    ) -> Result<Self, NoteFormatError> {
        if value >= VALUE_LIMIT {
            return Err(NoteFormatError::InvalidValue);
        }
        if asset_id >= P {
            return Err(NoteFormatError::InvalidAssetId);
        }
        let _ = decode_digest24_canonical(&owner_key).map_err(|_| NoteFormatError::NonCanonicalDigest)?;
        let _ = decode_digest24_canonical(&salt).map_err(|_| NoteFormatError::NonCanonicalDigest)?;
        Ok(Self {
            owner_key,
            value,
            asset_id,
            salt,
        })
    }

    pub fn from_digests(
        owner_key: &Digest24,
        value: u32,
        asset_id: u32,
        salt: &Digest24,
    ) -> Result<Self, NoteFormatError> {
        Self::new(
            encode_digest24_canonical(owner_key),
            value,
            asset_id,
            encode_digest24_canonical(salt),
        )
    }

    pub fn owner_key_bytes(&self) -> &[u8; DIGEST24_BYTES] {
        &self.owner_key
    }

    pub fn salt_bytes(&self) -> &[u8; DIGEST24_BYTES] {
        &self.salt
    }

    pub fn owner_key(&self) -> Digest24 {
        decode_digest24_canonical(&self.owner_key).expect("validated canonical owner_key")
    }

    pub fn salt(&self) -> Digest24 {
        decode_digest24_canonical(&self.salt).expect("validated canonical salt")
    }

    pub fn value(&self) -> u32 {
        self.value
    }

    pub fn asset_id(&self) -> u32 {
        self.asset_id
    }

    pub fn commitment(&self) -> Digest24 {
        note_commitment_24(&self.owner_key(), self.value, M31(self.asset_id), &self.salt())
    }

    pub fn commitment_bytes(&self) -> [u8; DIGEST24_BYTES] {
        encode_digest24_canonical(&self.commitment())
    }
}

/// Owned width-24 note (spending `nullifier_key` + [`NoteOpening24`]).
/// Redacts secret fields in `Debug` and zeroises memory on drop.
#[derive(Clone, PartialEq, Eq)]
pub struct OwnedNote24 {
    nullifier_key: Digest24,
    opening: NoteOpening24,
}

impl fmt::Debug for OwnedNote24 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OwnedNote24")
            .field("nullifier_key", &"<redacted>")
            .field("opening", &self.opening)
            .finish()
    }
}

impl Zeroize for OwnedNote24 {
    fn zeroize(&mut self) {
        for limb in &mut self.nullifier_key {
            limb.0.zeroize();
        }
        self.opening.zeroize();
    }
}

impl Drop for OwnedNote24 {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for OwnedNote24 {}

impl OwnedNote24 {
    pub fn nullifier_key(&self) -> &Digest24 {
        &self.nullifier_key
    }

    pub fn nullifier_key_bytes(&self) -> [u8; DIGEST24_BYTES] {
        encode_digest24_canonical(&self.nullifier_key)
    }

    pub fn opening(&self) -> &NoteOpening24 {
        &self.opening
    }

    pub fn nullifier(&self) -> Digest24 {
        derive_note_nullifier_24(&self.nullifier_key, &self.opening.salt())
    }

    pub fn nullifier_bytes(&self) -> [u8; DIGEST24_BYTES] {
        encode_digest24_canonical(&self.nullifier())
    }
}

/// Map `(domain, material)` deterministically to a canonical `Digest24` via rejection-free
/// domain-separated SHA-256 expansion (two 32-byte blocks = 64 bytes -> 10 limbs mod `P`).
/// Enforces `d[9] != 0` so the digest is non-zero and canonical.
fn hash_to_digest24(domain: &[u8], material: &[&[u8]]) -> Digest24 {
    let mut blocks = [0u8; 64];
    for (ctr, chunk) in blocks.chunks_exact_mut(32).enumerate() {
        let mut h = Sha256::new();
        h.update(domain);
        h.update([ctr as u8]);
        for m in material {
            h.update(m);
        }
        chunk.copy_from_slice(&h.finalize());
    }
    let mut out = [M31::ZERO; 10];
    for i in 0..10 {
        let raw = u32::from_le_bytes(blocks[4 * i..4 * i + 4].try_into().unwrap());
        let masked = raw & 0x7fff_ffff;
        out[i] = M31(if masked == P { 0 } else { masked });
    }
    blocks.zeroize();
    if out[9] == M31::ZERO {
        out[9] = M31::ONE;
    }
    out
}

/// Derive the width-24 spending (`nullifier_key`) deterministically from a 32-byte account seed.
pub fn derive_identity_key_24(account_seed: &[u8; 32]) -> Digest24 {
    hash_to_digest24(IDENTITY_KEY_24_DOMAIN, &[account_seed])
}

/// Derive the width-24 `owner_key` from a width-24 `nullifier_key`.
pub fn owner_key_from_nullifier_key_24(nullifier_key: &Digest24) -> Digest24 {
    derive_owner_key_24(nullifier_key)
}

/// Check whether `opening` belongs to `nullifier_key` (`derive_owner_key_24(nk) == owner_key`).
pub fn note_matches_spending_key_24(
    opening: &NoteOpening24,
    nullifier_key_bytes: &[u8; DIGEST24_BYTES],
) -> Result<bool, NoteFormatError> {
    let mut nk = decode_digest24_canonical(nullifier_key_bytes)
        .map_err(|_| NoteFormatError::NonCanonicalDigest)?;
    let expected_owner = encode_digest24_canonical(&derive_owner_key_24(&nk));
    for limb in &mut nk {
        limb.0.zeroize();
    }
    Ok(expected_owner == *opening.owner_key_bytes())
}

/// Compute the width-24 note commitment (`Poseidon2-24`).
pub fn compute_note_commitment_24(
    owner_key: &Digest24,
    value: u32,
    asset_id: u32,
    salt: &Digest24,
) -> Digest24 {
    note_commitment_24(owner_key, value, M31(asset_id), salt)
}

/// Compute the width-24 note nullifier (`Poseidon2-24`).
pub fn derive_note_nullifier_24(nullifier_key: &Digest24, salt: &Digest24) -> Digest24 {
    derive_nullifier_24(nullifier_key, salt)
}

/// Draw a fresh random canonical `Digest24` salt from OS/browser CSPRNG (`getrandom`).
pub fn random_salt_24() -> Result<Digest24, NoteFormatError> {
    let mut entropy = [0u8; 32];
    getrandom::fill(&mut entropy).map_err(|_| NoteFormatError::EntropyFailed)?;
    let out = hash_to_digest24(RANDOM_SALT_24_DOMAIN, &[&entropy]);
    entropy.zeroize();
    Ok(out)
}

/// Sample salts using `sample_salt` until `compute_cm(owner_key, value, asset_id, &salt)` satisfies
/// `accepted_commitment_24` (`cm[9] != M31::ZERO`). Matches V1 `notes.rs:190-204`.
fn sample_accepted_salt_24<S, C>(
    mut sample_salt: S,
    mut compute_cm: C,
    owner_key: &Digest24,
    value: u32,
    asset_id: u32,
) -> Result<(Digest24, Digest24), NoteFormatError>
where
    S: FnMut() -> Result<Digest24, NoteFormatError>,
    C: FnMut(&Digest24, u32, u32, &Digest24) -> Digest24,
{
    loop {
        let salt = sample_salt()?;
        let cm = compute_cm(owner_key, value, asset_id, &salt);
        if accepted_commitment_24(&cm) {
            return Ok((salt, cm));
        }
    }
}

/// Construct a deposit salt for `AS2D`.
///
/// Under `V2-PIN-2`, deposits carry a fresh CSPRNG `Digest24` salt. Under `V2-PIN-3`
/// (`FAERIE-V2.md`), this single function switches to the PIN-3 deposit-salt rule.
pub fn derive_deposit_salt_24(
    owner_key: &Digest24,
    value: u32,
    asset_id: u32,
) -> Result<Digest24, NoteFormatError> {
    let mut entropy = [0u8; 32];
    getrandom::fill(&mut entropy).map_err(|_| NoteFormatError::EntropyFailed)?;
    let owner_bytes = encode_digest24_canonical(owner_key);
    let out = hash_to_digest24(
        DEPOSIT_SALT_24_DOMAIN,
        &[&entropy, &owner_bytes, &value.to_le_bytes(), &asset_id.to_le_bytes()],
    );
    entropy.zeroize();
    Ok(out)
}

/// Construct a self-owned deposit note (`value > 0`) for `AS2D`, resampling the salt until
/// `commitment[9] != 0`.
pub fn construct_deposit_note_24(
    nullifier_key: &Digest24,
    value: u32,
    asset_id: u32,
) -> Result<OwnedNote24, NoteFormatError> {
    if value == 0 {
        return Err(NoteFormatError::ZeroValueNotAllowed);
    }
    if value >= VALUE_LIMIT {
        return Err(NoteFormatError::InvalidValue);
    }
    if asset_id >= P {
        return Err(NoteFormatError::InvalidAssetId);
    }
    let owner_key = owner_key_from_nullifier_key_24(nullifier_key);
    let (salt, _) = sample_accepted_salt_24(
        || derive_deposit_salt_24(&owner_key, value, asset_id),
        compute_note_commitment_24,
        &owner_key,
        value,
        asset_id,
    )?;
    let opening = NoteOpening24::from_digests(&owner_key, value, asset_id, &salt)?;
    Ok(OwnedNote24 {
        nullifier_key: *nullifier_key,
        opening,
    })
}

/// Construct an output note for a recipient (`value > 0`) with a fresh CSPRNG salt,
/// resampling the salt until `commitment[9] != 0`.
pub fn construct_recipient_note_24(
    recipient_owner_key: &Digest24,
    value: u32,
    asset_id: u32,
) -> Result<NoteOpening24, NoteFormatError> {
    if value == 0 {
        return Err(NoteFormatError::ZeroValueNotAllowed);
    }
    if value >= VALUE_LIMIT {
        return Err(NoteFormatError::InvalidValue);
    }
    if asset_id >= P {
        return Err(NoteFormatError::InvalidAssetId);
    }
    let (salt, _) = sample_accepted_salt_24(
        random_salt_24,
        compute_note_commitment_24,
        recipient_owner_key,
        value,
        asset_id,
    )?;
    NoteOpening24::from_digests(recipient_owner_key, value, asset_id, &salt)
}

/// Construct a change note (`value >= 0`), resampling the salt until `commitment[9] != 0`
/// so `PairLeafWitness24::two_outputs` never rejects the change commitment.
pub fn construct_change_note_24(
    self_nullifier_key: &Digest24,
    value: u32,
    asset_id: u32,
) -> Result<OwnedNote24, NoteFormatError> {
    if value >= VALUE_LIMIT {
        return Err(NoteFormatError::InvalidValue);
    }
    if asset_id >= P {
        return Err(NoteFormatError::InvalidAssetId);
    }
    if value == 0 {
        let mut seed = [0u8; 32];
        getrandom::fill(&mut seed).map_err(|_| NoteFormatError::EntropyFailed)?;
        let nk = derive_identity_key_24(&seed);
        seed.zeroize();
        let owner = owner_key_from_nullifier_key_24(&nk);
        let (salt, _) = sample_accepted_salt_24(
            random_salt_24,
            compute_note_commitment_24,
            &owner,
            0,
            asset_id,
        )?;
        let opening = NoteOpening24::from_digests(&owner, 0, asset_id, &salt)?;
        return Ok(OwnedNote24 {
            nullifier_key: nk,
            opening,
        });
    }
    let owner_key = owner_key_from_nullifier_key_24(self_nullifier_key);
    let (salt, _) = sample_accepted_salt_24(
        random_salt_24,
        compute_note_commitment_24,
        &owner_key,
        value,
        asset_id,
    )?;
    let opening = NoteOpening24::from_digests(&owner_key, value, asset_id, &salt)?;
    Ok(OwnedNote24 {
        nullifier_key: *self_nullifier_key,
        opening,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identity_derivation_is_deterministic_and_canonical() {
        let seed_a = [0x11u8; 32];
        let seed_b = [0x22u8; 32];
        let nk_a1 = derive_identity_key_24(&seed_a);
        let nk_a2 = derive_identity_key_24(&seed_a);
        let nk_b = derive_identity_key_24(&seed_b);
        assert_eq!(nk_a1, nk_a2);
        assert_ne!(nk_a1, nk_b);
        assert!(decode_digest24_canonical(&encode_digest24_canonical(&nk_a1)).is_ok());
    }

    #[test]
    fn deposit_and_change_notes_use_fresh_salts_and_nonzero_cm9() {
        let nk = derive_identity_key_24(&[0x33u8; 32]);
        let d1 = construct_deposit_note_24(&nk, 1000, 1).unwrap();
        let d2 = construct_deposit_note_24(&nk, 1000, 1).unwrap();
        assert_ne!(d1.opening().salt_bytes(), d2.opening().salt_bytes());
        assert_ne!(d1.nullifier_bytes(), d2.nullifier_bytes());
        assert!(accepted_commitment_24(&d1.opening().commitment()));
        assert!(accepted_commitment_24(&d2.opening().commitment()));
        assert!(note_matches_spending_key_24(d1.opening(), &d1.nullifier_key_bytes()).unwrap());

        let c1 = construct_change_note_24(&nk, 900, 1).unwrap();
        let c2 = construct_change_note_24(&nk, 900, 1).unwrap();
        assert_ne!(c1.opening().salt_bytes(), c2.opening().salt_bytes());
        assert_ne!(c1.nullifier_bytes(), c2.nullifier_bytes());
        assert!(accepted_commitment_24(&c1.opening().commitment()));
        assert!(accepted_commitment_24(&c2.opening().commitment()));

        let c0 = construct_change_note_24(&nk, 0, 1).unwrap();
        assert_eq!(c0.opening().value(), 0);
        assert!(accepted_commitment_24(&c0.opening().commitment()));
        assert!(construct_deposit_note_24(&nk, 0, 1).is_err());
    }

    /// Regression test for Defect D7: when a sampled salt produces `cm[9] == M31::ZERO`,
    /// `sample_accepted_salt_24` rejects it and resamples only the salt until `cm[9] != 0`.
    #[test]
    fn d7_cm9_zero_sentinel_resamples_only_salt() {
        assert!(!accepted_commitment_24(&[M31::ZERO; 10]));
        let mut ok_cm = [M31::ZERO; 10];
        ok_cm[9] = M31::ONE;
        assert!(accepted_commitment_24(&ok_cm));

        let owner = [M31(9); 10];
        let mut draw_count = 0u32;
        let mut cm_calls = 0usize;
        let (salt, cm) = sample_accepted_salt_24(
            || {
                draw_count += 1;
                Ok([M31(draw_count); 10])
            },
            |o, v, a, _s| {
                assert_eq!(*o, owner);
                assert_eq!(v, 800);
                assert_eq!(a, 77);
                cm_calls += 1;
                let mut d = [M31(5); 10];
                if cm_calls <= 2 {
                    d[9] = M31::ZERO;
                }
                d
            },
            &owner,
            800,
            77,
        )
        .unwrap();
        assert_eq!(draw_count, 3);
        assert_eq!(cm_calls, 3);
        assert_eq!(salt[0], M31(3));
        assert!(accepted_commitment_24(&cm));
    }

    /// Regression test for Defect D6: `NoteOpening24` and `OwnedNote24` implement
    /// `ZeroizeOnDrop` and redact secrets in `Debug`.
    #[test]
    fn d6_zeroize_on_drop_and_redacted_debug() {
        fn assert_wipes<T: ZeroizeOnDrop>() {}
        assert_wipes::<NoteOpening24>();
        assert_wipes::<OwnedNote24>();

        let nk = derive_identity_key_24(&[0x44u8; 32]);
        let note = construct_change_note_24(&nk, 500, 1).unwrap();
        let dbg = format!("{note:?}");
        assert!(dbg.contains("<redacted>"), "expected redacted debug: {dbg}");
        let salt_byte = format!("{:02x}", note.opening().salt_bytes()[0]);
        assert!(!dbg.contains(&format!("{:?}", note.opening().salt_bytes())));
        assert!(!dbg.contains(&format!("{:?}", note.nullifier_key_bytes())));
        let _ = salt_byte;
    }
}
