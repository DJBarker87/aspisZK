//! Single-source-of-truth note construction, Faerie Gold salt derivation,
//! deposit-salt derivation, commitment derivation, nullifier derivation, and
//! width-24 identity key derivation for the Aspis V2 browser wallet.
//!
//! Current target: `V2-PIN-5` (`docs/v2-128/V2-PIN-5.md`, `SENTINEL.md` Option B3,
//! `FAERIE-V2.md` Option D1):
//! - Deposit salts are derived publicly from `(lane_id, leaf_index)` via one
//!   width-24 Poseidon2 permutation under `DOMAIN_DEPOSIT_SALT = M31(0x4153_0006)`.
//! - Spend output salts are derived from parallel two-block domain-separated
//!   Poseidon2-24 squeezes from `S = derive_nullifier_state_24(nk, s_in)`:
//!   `T_chg = permute24(S + [DOMAIN_CHANGE_SALT, 0^23])`,
//!   `T_rec = permute24(S + [DOMAIN_RECIPIENT_SALT, 0^23])`,
//!   `s_chg = T_chg[10..14] || T_chg[0..6]`,
//!   `s_rec = T_rec[10..14] || T_rec[0..6]`.
//! - Pair leaves encode occupancy explicitly in lane `22` under
//!   `PAIR_LEAF_COMPRESSION_TWEAK = M31(0x4153_1006)`. Every canonical commitment
//!   in `M31^10` is accepted unconditionally (no `cm[9] == 0` sentinel refusal).
//! - `derive_identity_key_24_with_digest` samples each `M31` limb by unbiased 31-bit
//!   rejection sampling (rejecting `2^31 - 1 = P` from a counter-incremented SHA-256
//!   stream, with no modular fold and no limb-9 clamp). Zero-value dummy change keys draw
//!   uniformly from `M31^10` via the same rejection-sampled derivation.
//! - Secret note types redact `Debug` and zeroise on drop (`ZeroizeOnDrop`).

use aspis_core::digest::Digest32;
use aspis_core::field::{M31, P};
use aspis_prover::host_hashv;
use aspis_statement::poseidon24::{
    decode_digest24_canonical, derive_deposit_salt_24 as p24_derive_deposit_salt_24,
    derive_nullifier_24, derive_output_salts_24 as p24_derive_output_salts_24,
    derive_owner_key_24, encode_digest24_canonical, is_valid_deposit_position_24,
    note_commitment_24, Digest24, POSEIDON24_DIGEST_BYTES,
};
use aspis_statement::VALUE_LIMIT;
use core::fmt;
use zeroize::{Zeroize, ZeroizeOnDrop};

/// Zero-sized `Digest32` adapter invoking `aspis_prover::host_hashv` directly without a
/// function-pointer field (byte-identical to `LegacyHashFn(HOST_HASH)` and transparent to Aeneas).
#[derive(Clone, Copy)]
pub struct HostDigest24;

impl Digest32 for HostDigest24 {
    #[inline]
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        host_hashv(parts)
    }
}

/// Active note-format profile identifier.
pub const NOTE_FORMAT_VERSION: &str = "v2-pin8";

/// Width-24 canonical digest byte length (`10` M31 limbs, little-endian).
pub const DIGEST24_BYTES: usize = POSEIDON24_DIGEST_BYTES; // 40

/// Domain tag for deriving a width-24 spending (`nullifier_key`) from a 32-byte account seed.
const IDENTITY_KEY_24_DOMAIN: &[u8] = b"aspis:v2:identity-nullifier-key:w24:v1";

/// Errors returned by width-24 note construction and validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteFormatError {
    EntropyFailed,
    NonCanonicalDigest,
    InvalidValue,
    InvalidAssetId,
    ZeroValueNotAllowed,
    OwnerKeyMismatch,
    InvalidDepositPosition,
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
        let _ = decode_digest24_canonical(&owner_key)
            .map_err(|_| NoteFormatError::NonCanonicalDigest)?;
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

/// Draw a canonical `Digest24` by unbiased 31-bit rejection sampling: mask each
/// 32-bit word to 31 bits (`0..=2^31 - 1`), reject `P = 2^31 - 1`, and accept
/// `masked < P` with no modular fold and no limb-9 clamp (`SENTINEL.md` §2.1).
#[cfg(test)]
fn digest24_from_word_stream<F: FnMut() -> u32>(mut next_word: F) -> Digest24 {
    let mut out = [M31::ZERO; 10];
    for limb in &mut out {
        loop {
            let masked = next_word() & 0x7fff_ffff;
            if masked < P {
                *limb = M31(masked);
                break;
            }
        }
    }
    out
}

fn identity_block_24<D: Digest32>(account_seed: &[u8; 32], ctr: u32, digest: D) -> [u8; 32] {
    let ctr_bytes = [
        ctr as u8,
        (ctr >> 8u32) as u8,
        (ctr >> 16u32) as u8,
        (ctr >> 24u32) as u8,
    ];
    digest.digest(&[IDENTITY_KEY_24_DOMAIN, &ctr_bytes, account_seed])
}

/// Derive the width-24 spending (`nullifier_key`) deterministically from a 32-byte
/// account seed using an arbitrary `Digest32` provider and unbiased 31-bit rejection
/// sampling over the counter-incremented domain-separated stream (`SENTINEL.md` §2.1).
pub fn derive_identity_key_24_with_digest<D: Digest32>(
    account_seed: &[u8; 32],
    digest: D,
) -> Digest24 {
    let mut out = [M31::ZERO; 10];
    let mut ctr: u32 = 0;
    let mut block = [0u8; 32];
    let mut word_idx: usize = 8;
    let mut i: usize = 0;
    while i < 10 {
        let mut accepted = false;
        while !accepted {
            if word_idx == 8 {
                block = identity_block_24(account_seed, ctr, digest);
                ctr = ctr.wrapping_add(1);
                word_idx = 0;
            }
            let b0 = block[4 * word_idx] as u32;
            let b1 = block[4 * word_idx + 1] as u32;
            let b2 = block[4 * word_idx + 2] as u32;
            let b3 = block[4 * word_idx + 3] as u32;
            let raw = b0 | (b1 << 8u32) | (b2 << 16u32) | (b3 << 24u32);
            word_idx += 1;
            let masked = raw & 0x7fff_ffff;
            if masked < P {
                out[i] = M31(masked);
                accepted = true;
            }
        }
        i += 1;
    }
    block.zeroize();
    out
}

/// Derive the width-24 spending (`nullifier_key`) deterministically from a 32-byte account seed.
pub fn derive_identity_key_24(account_seed: &[u8; 32]) -> Digest24 {
    derive_identity_key_24_with_digest(account_seed, HostDigest24)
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

/// Derive `V2-PIN-5` Option D1 `(change_salt, recipient_salt)` from the spent note's
/// `(nullifier_key, salt)` via parallel domain-separated Poseidon2-24 squeezes (`FAERIE-V2.md` §2.2).
pub fn derive_output_salts_24(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
) -> (Digest24, Digest24) {
    p24_derive_output_salts_24(input_nullifier_key, input_salt)
}

/// Derive the deterministic public `V2-PIN-5` deposit salt for `(lane_id, leaf_index)`
/// (`FAERIE-V2.md` §2.3, `DOMAIN_DEPOSIT_SALT = M31(0x4153_0006)`).
pub fn derive_deposit_salt_24(lane_id: u8, leaf_index: u64) -> Result<Digest24, NoteFormatError> {
    if !is_valid_deposit_position_24(lane_id, leaf_index) {
        return Err(NoteFormatError::InvalidDepositPosition);
    }
    Ok(p24_derive_deposit_salt_24(lane_id, leaf_index))
}

/// Construct a self-owned `V2-PIN-5` deposit note (`value > 0`) for `AS2D` v2 at
/// `(lane_id, leaf_index)`. Under Option B3 every canonical commitment in `M31^10`
/// (including `cm[9] == 0`) is accepted unconditionally.
pub fn construct_deposit_note_24_at(
    nullifier_key: &Digest24,
    value: u32,
    asset_id: u32,
    lane_id: u8,
    leaf_index: u64,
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
    let salt = derive_deposit_salt_24(lane_id, leaf_index)?;
    let opening = NoteOpening24::from_digests(&owner_key, value, asset_id, &salt)?;
    Ok(OwnedNote24 {
        nullifier_key: *nullifier_key,
        opening,
    })
}

/// Sample a fresh uniform canonical key in `M31^10` via `getrandom` and unbiased
/// 31-bit rejection sampling (`derive_identity_key_24_with_digest`, no modular fold,
/// no limb-9 clamp).
pub fn sample_uniform_key_24_with_digest<D: Digest32>(
    digest: D,
) -> Result<Digest24, NoteFormatError> {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed).map_err(|_| NoteFormatError::EntropyFailed)?;
    let nk = derive_identity_key_24_with_digest(&seed, digest);
    seed.zeroize();
    Ok(nk)
}

/// Construct the `(recipient, change)` output notes for a `V2-PIN-5` private transfer
/// using an arbitrary `Digest32` provider for zero-value dummy change keys.
pub fn construct_transfer_outputs_24_with_digest<D: Digest32>(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    recipient_owner_key: &Digest24,
    recipient_value: u32,
    self_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
    digest: D,
) -> Result<(NoteOpening24, OwnedNote24), NoteFormatError> {
    if recipient_value == 0 {
        return Err(NoteFormatError::ZeroValueNotAllowed);
    }
    if recipient_value >= VALUE_LIMIT || change_value >= VALUE_LIMIT {
        return Err(NoteFormatError::InvalidValue);
    }
    if asset_id >= P {
        return Err(NoteFormatError::InvalidAssetId);
    }
    let (change_salt, recipient_salt) = derive_output_salts_24(input_nullifier_key, input_salt);
    let recipient =
        NoteOpening24::from_digests(recipient_owner_key, recipient_value, asset_id, &recipient_salt)?;

    let (change_nk, change_owner) = if change_value == 0 {
        let nk = sample_uniform_key_24_with_digest(digest)?;
        let owner = owner_key_from_nullifier_key_24(&nk);
        (nk, owner)
    } else {
        (
            *self_nullifier_key,
            owner_key_from_nullifier_key_24(self_nullifier_key),
        )
    };
    let change_opening =
        NoteOpening24::from_digests(&change_owner, change_value, asset_id, &change_salt)?;
    Ok((
        recipient,
        OwnedNote24 {
            nullifier_key: change_nk,
            opening: change_opening,
        },
    ))
}

/// Construct the `(recipient, change)` output notes for a `V2-PIN-5` private transfer,
/// deriving both salts from `S = derive_nullifier_state_24(input_nullifier_key, input_salt)`
/// via Option D1 parallel squeezes (`FAERIE-V2.md` §2.2). Under Option B3 every canonical
/// commitment in `M31^10` (including `cm[9] == 0`) is accepted without refusal or retry.
/// Zero-value dummy change keys are drawn via unbiased rejection sampling in `M31^10`.
pub fn construct_transfer_outputs_24(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    recipient_owner_key: &Digest24,
    recipient_value: u32,
    self_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
) -> Result<(NoteOpening24, OwnedNote24), NoteFormatError> {
    construct_transfer_outputs_24_with_digest(
        input_nullifier_key,
        input_salt,
        recipient_owner_key,
        recipient_value,
        self_nullifier_key,
        change_value,
        asset_id,
        HostDigest24,
    )
}

/// Construct the change note (`value >= 0`) for a `V2-PIN-5` withdrawal using an
/// arbitrary `Digest32` provider for zero-value dummy change keys.
pub fn construct_withdrawal_change_24_with_digest<D: Digest32>(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    self_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
    digest: D,
) -> Result<OwnedNote24, NoteFormatError> {
    if change_value >= VALUE_LIMIT {
        return Err(NoteFormatError::InvalidValue);
    }
    if asset_id >= P {
        return Err(NoteFormatError::InvalidAssetId);
    }
    let (change_salt, _) = derive_output_salts_24(input_nullifier_key, input_salt);
    let (change_nk, change_owner) = if change_value == 0 {
        let nk = sample_uniform_key_24_with_digest(digest)?;
        let owner = owner_key_from_nullifier_key_24(&nk);
        (nk, owner)
    } else {
        (
            *self_nullifier_key,
            owner_key_from_nullifier_key_24(self_nullifier_key),
        )
    };
    let change_opening =
        NoteOpening24::from_digests(&change_owner, change_value, asset_id, &change_salt)?;
    Ok(OwnedNote24 {
        nullifier_key: change_nk,
        opening: change_opening,
    })
}

/// Construct the change note (`value >= 0`) for a `V2-PIN-5` withdrawal, deriving its salt
/// via `extract_packed_salt_24(&derive_salt_state_from_nullifier_state_24(&S, DOMAIN_CHANGE_SALT))`
/// (`FAERIE-V2.md` §2.2). Under Option B3 every canonical commitment in `M31^10`
/// (including `cm[9] == 0`) is accepted without refusal or retry.
pub fn construct_withdrawal_change_24(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    self_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
) -> Result<OwnedNote24, NoteFormatError> {
    construct_withdrawal_change_24_with_digest(
        input_nullifier_key,
        input_salt,
        self_nullifier_key,
        change_value,
        asset_id,
        HostDigest24,
    )
}


/// Check whether `opening` belongs to split-key `(ak, nk)` (`split_owner(ak, nk) == owner_key`).
pub fn note_matches_split_key_24(
    opening: &NoteOpening24,
    ak: &Digest24,
    nk: &Digest24,
) -> bool {
    let expected = encode_digest24_canonical(&aspis_statement::poseidon24::split_owner(ak, nk));
    expected == *opening.owner_key_bytes()
}

/// Construct the `(recipient, change)` output notes for a V2-PIN-8 split-key transfer.
pub fn construct_transfer_outputs_split_24_with_digest<D: Digest32>(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    recipient_owner_key: &Digest24,
    recipient_value: u32,
    change_auth_key: &Digest24,
    change_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
    digest: D,
) -> Result<(NoteOpening24, OwnedNote24), NoteFormatError> {
    if recipient_value == 0 {
        return Err(NoteFormatError::ZeroValueNotAllowed);
    }
    if recipient_value >= VALUE_LIMIT || change_value >= VALUE_LIMIT {
        return Err(NoteFormatError::InvalidValue);
    }
    if asset_id >= P {
        return Err(NoteFormatError::InvalidAssetId);
    }
    let (change_salt, recipient_salt) = derive_output_salts_24(input_nullifier_key, input_salt);
    let recipient =
        NoteOpening24::from_digests(recipient_owner_key, recipient_value, asset_id, &recipient_salt)?;

    let (change_nk, change_owner) = if change_value == 0 {
        let nk = sample_uniform_key_24_with_digest(digest)?;
        let owner = aspis_statement::poseidon24::split_owner(change_auth_key, &nk);
        (nk, owner)
    } else {
        (
            *change_nullifier_key,
            aspis_statement::poseidon24::split_owner(change_auth_key, change_nullifier_key),
        )
    };
    let change_opening =
        NoteOpening24::from_digests(&change_owner, change_value, asset_id, &change_salt)?;
    Ok((
        recipient,
        OwnedNote24 {
            nullifier_key: change_nk,
            opening: change_opening,
        },
    ))
}

pub fn construct_transfer_outputs_split_24(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    recipient_owner_key: &Digest24,
    recipient_value: u32,
    change_auth_key: &Digest24,
    change_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
) -> Result<(NoteOpening24, OwnedNote24), NoteFormatError> {
    construct_transfer_outputs_split_24_with_digest(
        input_nullifier_key,
        input_salt,
        recipient_owner_key,
        recipient_value,
        change_auth_key,
        change_nullifier_key,
        change_value,
        asset_id,
        HostDigest24,
    )
}

/// Construct the change note (`value >= 0`) for a V2-PIN-8 split-key withdrawal.
pub fn construct_withdrawal_change_split_24_with_digest<D: Digest32>(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    change_auth_key: &Digest24,
    change_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
    digest: D,
) -> Result<OwnedNote24, NoteFormatError> {
    if change_value >= VALUE_LIMIT {
        return Err(NoteFormatError::InvalidValue);
    }
    if asset_id >= P {
        return Err(NoteFormatError::InvalidAssetId);
    }
    let (change_salt, _) = derive_output_salts_24(input_nullifier_key, input_salt);
    let (change_nk, change_owner) = if change_value == 0 {
        let nk = sample_uniform_key_24_with_digest(digest)?;
        let owner = aspis_statement::poseidon24::split_owner(change_auth_key, &nk);
        (nk, owner)
    } else {
        (
            *change_nullifier_key,
            aspis_statement::poseidon24::split_owner(change_auth_key, change_nullifier_key),
        )
    };
    let change_opening =
        NoteOpening24::from_digests(&change_owner, change_value, asset_id, &change_salt)?;
    Ok(OwnedNote24 {
        nullifier_key: change_nk,
        opening: change_opening,
    })
}

pub fn construct_withdrawal_change_split_24(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    change_auth_key: &Digest24,
    change_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
) -> Result<OwnedNote24, NoteFormatError> {
    construct_withdrawal_change_split_24_with_digest(
        input_nullifier_key,
        input_salt,
        change_auth_key,
        change_nullifier_key,
        change_value,
        asset_id,
        HostDigest24,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_statement::pool_v1::f5w24_types::PairLeafWitness24;
    use aspis_statement::poseidon24::{
        derive_nullifier_state_24, derive_salt_state_from_nullifier_state_24,
        extract_packed_salt_24, merkle_node_compress_24, pair_leaf_compress_24,
        DOMAIN_CHANGE_SALT, DOMAIN_DEPOSIT_SALT, DOMAIN_RECIPIENT_SALT,
        PAIR_LEAF_COMPRESSION_TWEAK,
    };

    #[test]
    fn identity_derivation_is_deterministic_and_canonical() {
        assert_eq!(NOTE_FORMAT_VERSION, "v2-pin8");
        assert_eq!(DOMAIN_DEPOSIT_SALT, M31(0x4153_0006));
        assert_eq!(DOMAIN_CHANGE_SALT, M31(0x4153_0007));
        assert_eq!(DOMAIN_RECIPIENT_SALT, M31(0x4153_0008));
        assert_eq!(PAIR_LEAF_COMPRESSION_TWEAK, M31(0x4153_1006));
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
    fn unbiased_derive_identity_key_24_rejects_p_and_keeps_zero_limb9() {
        // Feed P (must be rejected), 0x8000_0000 (masked=0, kept), 1..=8, P (rejected),
        // 0xffffffff (masked=P, rejected), and 0 (limb 9, MUST NOT be clamped to 1).
        let stream = [
            P, 0x8000_0000, 1, 2, 3, 4, 5, 6, 7, 8, P, 0xffff_ffff, 0,
        ];
        let mut idx = 0usize;
        let out = digest24_from_word_stream(|| {
            let w = stream[idx];
            idx += 1;
            w
        });
        assert_eq!(idx, stream.len());
        assert_eq!(out[0], M31::ZERO);
        for i in 1..9 {
            assert_eq!(out[i], M31(i as u32));
        }
        assert_eq!(out[9], M31::ZERO, "limb 9 must not be clamped to 1");
    }

    #[test]
    fn pin5_deposit_and_output_salts_follow_option_d1() {
        let nk = derive_identity_key_24(&[0x33u8; 32]);
        let rec_nk = derive_identity_key_24(&[0x55u8; 32]);
        let rec_owner = owner_key_from_nullifier_key_24(&rec_nk);

        // Domain validation on deposit positions (lane < 8, leaf_index < 2^20).
        assert!(derive_deposit_salt_24(8, 0).is_err());
        assert!(derive_deposit_salt_24(0, 1u64 << 20).is_err());

        // Distinct positions give distinct Pool-derived deposit salts and nullifiers.
        let d0 = construct_deposit_note_24_at(&nk, 1000, 1, 0, 0).unwrap();
        let d1 = construct_deposit_note_24_at(&nk, 1000, 1, 0, 1).unwrap();
        let d_lane1 = construct_deposit_note_24_at(&nk, 1000, 1, 1, 0).unwrap();
        assert_ne!(d0.opening().salt_bytes(), d1.opening().salt_bytes());
        assert_ne!(d0.opening().salt_bytes(), d_lane1.opening().salt_bytes());
        assert_ne!(d0.nullifier_bytes(), d1.nullifier_bytes());
        assert!(note_matches_spending_key_24(d0.opening(), &d0.nullifier_key_bytes()).unwrap());
        assert!(construct_deposit_note_24_at(&nk, 0, 1, 0, 0).is_err());

        // Spend output salts match Option D1 parallel domain-separated squeezes T[10..14] || T[0..6].
        let (rec, chg) = construct_transfer_outputs_24(
            &nk,
            &d0.opening().salt(),
            &rec_owner,
            400,
            &nk,
            563,
            1,
        )
        .unwrap();
        let chg_salt = chg.opening().salt();
        let rec_salt = rec.salt();
        let nf_st = derive_nullifier_state_24(&nk, &d0.opening().salt());
        let t_chg = derive_salt_state_from_nullifier_state_24(&nf_st, DOMAIN_CHANGE_SALT);
        let t_rec = derive_salt_state_from_nullifier_state_24(&nf_st, DOMAIN_RECIPIENT_SALT);
        assert_eq!(chg_salt, extract_packed_salt_24(&t_chg));
        assert_eq!(rec_salt, extract_packed_salt_24(&t_rec));
        // Neither salt equals raw capacity S[14..24], they are distinct from each other,
        // and they do not satisfy the legacy V2-PIN-3 RECIPIENT_SALT_OFFSET_24 relation.
        let raw_cap: Digest24 = core::array::from_fn(|i| nf_st[14 + i]);
        const LEGACY_PIN3_OFFSET: [u32; 10] = [
            0x7bdadee9, 0x3be856f4, 0x2bc8f149, 0x5ee51f40, 0x0472058a,
            0x35aff69e, 0x630ea046, 0x30f37b3c, 0x09bdd504, 0x520438da,
        ];
        let legacy_off: Digest24 = core::array::from_fn(|i| M31(LEGACY_PIN3_OFFSET[i]));
        let legacy_rec: Digest24 = core::array::from_fn(|i| raw_cap[i].add(legacy_off[i]));
        let rec_minus_chg: Digest24 = core::array::from_fn(|i| rec_salt[i].sub(chg_salt[i]));
        assert_ne!(chg_salt, raw_cap);
        assert_ne!(rec_salt, raw_cap);
        assert_ne!(rec_salt, legacy_rec);
        assert_ne!(rec_minus_chg, legacy_off);
        assert_ne!(rec_salt, chg_salt);

        // Two equal withdrawals from two distinct deposits yield distinct derived change salts.
        let w0 = construct_withdrawal_change_24(&nk, &d0.opening().salt(), &nk, 800, 1).unwrap();
        let w1 = construct_withdrawal_change_24(&nk, &d1.opening().salt(), &nk, 800, 1).unwrap();
        assert_eq!(w0.opening().salt(), chg_salt);
        assert_ne!(w0.opening().salt_bytes(), w1.opening().salt_bytes());
        assert_ne!(w0.nullifier_bytes(), w1.nullifier_bytes());

        // Zero-value withdrawal and transfer change use derived change_salt and uniform dummy keys.
        let w_zero = construct_withdrawal_change_24(&nk, &d0.opening().salt(), &nk, 0, 1).unwrap();
        assert_eq!(w_zero.opening().value(), 0);
        assert_eq!(w_zero.opening().salt(), chg_salt);
        let (_, t_zero) = construct_transfer_outputs_24(
            &nk,
            &d0.opening().salt(),
            &rec_owner,
            963,
            &nk,
            0,
            1,
        )
        .unwrap();
        assert_eq!(t_zero.opening().value(), 0);
        assert_eq!(t_zero.opening().salt(), chg_salt);
    }

    /// Under Option B3, the real PIN-3 zero-lane-9 vector (`PIN3-FIX.md` Section 1) and
    /// `[0; 10]` are accepted unconditionally, and `PairLeafWitness24::leaf_digest` matches
    /// `pair_leaf_compress_24` with explicit occupancy bit separated from internal nodes.
    #[test]
    fn pin5_option_b3_accepts_zero_cm9_and_separates_pair_leaf_occupancy() {
        let zero_owner: Digest24 = [
            M31(2), M31(11), M31(22), M31(33), M31(44),
            M31(55), M31(66), M31(77), M31(88), M31(99),
        ];
        let salt = derive_deposit_salt_24(0, 0).unwrap();
        let cm = compute_note_commitment_24(&zero_owner, 89_520_956, 77, &salt);
        assert_eq!(cm[9], M31::ZERO);

        let zero = [M31::ZERO; 10];
        let single = PairLeafWitness24::single_output(cm).expect("single zero-cm9 leaf accepted");
        let two = PairLeafWitness24::two_outputs(cm, zero).expect("two-output zero-cm9 leaf accepted");
        let all_zero = PairLeafWitness24::single_output(zero).expect("all-zero leaf accepted");

        assert_eq!(single.leaf_digest(), pair_leaf_compress_24(&cm, &zero, false));
        assert_eq!(two.leaf_digest(), pair_leaf_compress_24(&cm, &zero, true));
        assert_eq!(all_zero.leaf_digest(), pair_leaf_compress_24(&zero, &zero, false));
        assert_ne!(single.leaf_digest(), two.leaf_digest());
        assert_ne!(single.leaf_digest(), merkle_node_compress_24(&cm, &zero));
        assert_ne!(two.leaf_digest(), merkle_node_compress_24(&cm, &zero));
    }

    /// Regression test for Defect D6: `NoteOpening24` and `OwnedNote24` implement
    /// `ZeroizeOnDrop` and redact secrets in `Debug`.
    #[test]
    fn d6_zeroize_on_drop_and_redacted_debug() {
        fn assert_wipes<T: ZeroizeOnDrop>() {}
        assert_wipes::<NoteOpening24>();
        assert_wipes::<OwnedNote24>();

        let nk = derive_identity_key_24(&[0x44u8; 32]);
        let d0 = construct_deposit_note_24_at(&nk, 500, 1, 0, 0).unwrap();
        let note = construct_withdrawal_change_24(&nk, &d0.opening().salt(), &nk, 400, 1).unwrap();
        let dbg = format!("{note:?}");
        assert!(dbg.contains("<redacted>"), "expected redacted debug: {dbg}");
        assert!(!dbg.contains(&format!("{:?}", note.opening().salt_bytes())));
        assert!(!dbg.contains(&format!("{:?}", note.nullifier_key_bytes())));
    }

    /// Verify `derive_identity_key_24_with_digest` agrees bit-for-bit with direct
    /// `sha2::Sha256` rejection sampling and preserves `0` in limb 9.
    #[test]
    fn derive_identity_key_with_digest_matches_sha2_and_rejects_p() {
        use sha2::{Digest as _, Sha256};

        for seed_byte in [0x00u8, 0x11, 0x7f, 0xff] {
            let seed = [seed_byte; 32];
            let got = derive_identity_key_24(&seed);
            let mut ctr: u32 = 0;
            let mut block = [0u8; 32];
            let mut word_idx: usize = 8;
            let expected = digest24_from_word_stream(|| {
                if word_idx == 8 {
                    let mut h = Sha256::new();
                    h.update(IDENTITY_KEY_24_DOMAIN);
                    h.update(ctr.to_le_bytes());
                    h.update(seed);
                    block.copy_from_slice(&h.finalize());
                    ctr = ctr.wrapping_add(1);
                    word_idx = 0;
                }
                let raw =
                    u32::from_le_bytes(block[4 * word_idx..4 * word_idx + 4].try_into().unwrap());
                word_idx += 1;
                raw
            });
            assert_eq!(got, expected);
        }

        #[derive(Clone, Copy)]
        struct MockStream;
        impl Digest32 for MockStream {
            fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
                let ctr = u32::from_le_bytes(parts[1].try_into().unwrap());
                let words: [u32; 8] = if ctr == 0 {
                    [P, 0x8000_0000, 1, 2, 3, 4, 5, 6]
                } else {
                    [7, 8, P, 0xffff_ffff, 0, 9, 10, 11]
                };
                let mut out = [0u8; 32];
                for (i, w) in words.iter().enumerate() {
                    out[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
                }
                out
            }
        }
        let mocked = derive_identity_key_24_with_digest(&[0u8; 32], MockStream);
        assert_eq!(mocked[0], M31::ZERO);
        for i in 1..9 {
            assert_eq!(mocked[i], M31(i as u32));
        }
        assert_eq!(mocked[9], M31::ZERO);
    }
}
