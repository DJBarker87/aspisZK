//! Status: target not yet established. K1-K8, C1-C3.
use crate::envelope::{
    encrypt_note_v1, scan_note_v1, NoteContextV1, NoteOpeningV1, ScanResultV1, ViewingPublicKeyV1,
    ViewingSecretKeyV1,
};
use crate::{Error, OsRandom, Random};
use aspis_pq_notes::{
    encrypt_change_note, encrypt_recipient_note, scan_change_note, scan_recipient_note,
    ChangeNoteKey, NoteContext as PqNoteContext, NoteOpening as PqNoteOpening,
    ScanResult as PqScanResult, XWingDecapsulationKey, XWingPublicKey, CHANGE_ENVELOPE_BYTES,
    ENVELOPE_KIND_CHANGE_SYMMETRIC, ENVELOPE_KIND_RECIPIENT_XWING, NOTE_ENVELOPE_MAGIC,
    NOTE_ENVELOPE_VERSION_V2, RECIPIENT_ENVELOPE_BYTES,
};
use aspis_core::field::{M31, P};
use aspis_statement::{
    derive_owner_key, encode_digest_canonical, pool_v1::pool_v1_note_commitment, poseidon2::Digest,
    VALUE_LIMIT,
};
use hpke::rand_core::{TryCryptoRng, TryRng};

pub fn positive_value(value: u32) -> Result<(), Error> {
    if value == 0 || value >= VALUE_LIMIT {
        Err(Error::InvalidValue)
    } else {
        Ok(())
    }
}

/// Output change may be zero at PIN3; deposits and recipients stay positive.
pub fn change_value(value: u32) -> Result<(), Error> {
    if value >= VALUE_LIMIT { Err(Error::InvalidValue) } else { Ok(()) }
}

/// Mask a uniform 32-bit draw to 31 bits, then reject p (never reduce mod p).
pub fn canonical_draw(bytes: [u8; 4]) -> Option<M31> {
    let x = u32::from_le_bytes(bytes) & 0x7fff_ffff;
    if x < P {
        Some(M31(x))
    } else {
        None
    }
}
fn sample_m31(rng: &mut impl Random) -> Result<M31, Error> {
    loop {
        let mut bytes = [0; 4];
        rng.fill(&mut bytes)?;
        if let Some(x) = canonical_draw(bytes) {
            return Ok(x);
        }
    }
}
pub(crate) fn sample_digest(rng: &mut impl Random) -> Result<Digest, Error> {
    let mut limbs = [M31(0); 8];
    for limb in &mut limbs {
        *limb = sample_m31(rng)?;
    }
    Ok(limbs)
}

pub fn accepted_commitment(commitment: &Digest) -> bool {
    commitment[7] != M31(0)
}

/// Contains spend authority; no Debug/serialization implementation. The caller
/// must durably retain this object before funding its commitment. No cleanup API.
pub struct Note {
    nullifier_key: Digest,
    opening: NoteOpeningV1,
    commitment: Digest,
}
impl Note {
    pub fn nullifier_key(&self) -> &Digest {
        &self.nullifier_key
    }
    pub fn opening(&self) -> &NoteOpeningV1 {
        &self.opening
    }
    pub fn commitment(&self) -> Digest {
        self.commitment
    }
}

/// Deterministic byte stream for wallet-seeded IDENTITY keys only (SHA-256 in counter mode over seed, label and counter).
/// Never used for note salts, proving coins or any per-payment randomness, which stay on `OsRandom`.
struct SeededStream {
    seed: [u8; 32],
    label: &'static [u8],
    counter: u32,
    block: [u8; 32],
    used: usize,
}
impl Random for SeededStream {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error> {
        use sha2::{Digest as _, Sha256};
        for b in bytes.iter_mut() {
            if self.used == 32 {
                let mut h = Sha256::new();
                h.update(self.label);
                h.update(self.seed);
                h.update(self.counter.to_le_bytes());
                self.block.copy_from_slice(&h.finalize());
                self.counter = self.counter.checked_add(1).ok_or(Error::Failed)?;
                self.used = 0;
            }
            *b = self.block[self.used];
            self.used += 1;
        }
        Ok(())
    }
}
/// Nullifier (receiving) key of an identity, derived from a 32-byte wallet-derived seed.
pub fn identity_key_from_seed(seed: &[u8; 32]) -> Result<Digest, Error> {
    sample_digest(&mut SeededStream { seed: *seed, label: b"aspis/identity-key/v1", counter: 0, block: [0; 32], used: 32 })
}
/// 32 bytes for the viewing secret key of an identity, derived from the same seed.
pub fn viewing_secret_from_seed(seed: &[u8; 32]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut h = Sha256::new();
    h.update(b"aspis/view-key/v1");
    h.update(seed);
    h.finalize().into()
}
pub fn generate_note(value: u32, asset: u32) -> Result<Note, Error> {
    generate_with(&mut OsRandom, value, asset)
}
/// Generate and retain a real change record, including a zero-valued output.
pub fn generate_change(value: u32, asset: u32) -> Result<Note, Error> {
    generate_output_with(&mut OsRandom, value, asset)
}
fn generate_with(rng: &mut impl Random, value: u32, asset: u32) -> Result<Note, Error> {
    positive_value(value)?;
    generate_output_with(rng, value, asset)
}
fn generate_output_with(rng: &mut impl Random, value: u32, asset: u32) -> Result<Note, Error> {
    change_value(value)?;
    if asset >= P {
        return Err(Error::InvalidAsset);
    }
    let nullifier_key = sample_digest(rng)?;
    let owner = derive_owner_key(&nullifier_key);
    let (salt, commitment) = salt_for_owner(rng, &owner, value, M31(asset))?;
    let opening = NoteOpeningV1::new(
        encode_digest_canonical(&owner),
        value,
        asset,
        encode_digest_canonical(&salt),
    )
    .map_err(|_| Error::Failed)?;
    Ok(Note {
        nullifier_key,
        opening,
        commitment,
    })
}

/// Also supports sending to a counterparty's public protocol owner key.
/// Only the salt is resampled when the public commitment has zero limb 7.
pub fn generate_recipient(owner: Digest, value: u32, asset: u32) -> Result<NoteOpeningV1, Error> {
    positive_value(value)?;
    if asset >= P || owner.iter().any(|x| x.0 >= P) {
        return Err(Error::InvalidAsset);
    }
    let (salt, _) = salt_for_owner(&mut OsRandom, &owner, value, M31(asset))?;
    NoteOpeningV1::new(
        encode_digest_canonical(&owner),
        value,
        asset,
        encode_digest_canonical(&salt),
    )
    .map_err(|_| Error::Failed)
}

trait Commitment {
    fn compute(&mut self, owner: &Digest, value: u32, asset: M31, salt: &Digest) -> Digest;
}
struct ProtocolCommitment;
impl Commitment for ProtocolCommitment {
    fn compute(&mut self, owner: &Digest, value: u32, asset: M31, salt: &Digest) -> Digest {
        pool_v1_note_commitment(owner, value, asset, salt)
    }
}
fn salt_for_owner(
    rng: &mut impl Random,
    owner: &Digest,
    value: u32,
    asset: M31,
) -> Result<(Digest, Digest), Error> {
    salt_with(rng, &mut ProtocolCommitment, owner, value, asset)
}
fn salt_with(
    rng: &mut impl Random,
    hash: &mut impl Commitment,
    owner: &Digest,
    value: u32,
    asset: M31,
) -> Result<(Digest, Digest), Error> {
    loop {
        let salt = sample_digest(rng)?;
        let commitment = hash.compute(owner, value, asset, &salt);
        if accepted_commitment(&commitment) {
            return Ok((salt, commitment));
        }
    }
}

/// HPKE 0.14's X25519 KEM requests exactly 32 random IKM bytes once. Buffer
/// these *direct OS bytes* before calling its infallible RNG API. No PRNG,
/// entropy expansion or failure fallback. A dependency consumption change
/// fails closed (assertion) and must be reviewed before upgrading HPKE.
#[derive(zeroize::Zeroize, zeroize::ZeroizeOnDrop)]
struct HpkeOsBytes {
    bytes: [u8; 32],
    used: bool,
}
impl TryRng for HpkeOsBytes {
    type Error = core::convert::Infallible;
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Self::Error> {
        assert!(
            !self.used && dst.len() == 32,
            "HPKE entropy contract changed"
        );
        dst.copy_from_slice(&self.bytes);
        self.used = true;
        Ok(())
    }
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        panic!("HPKE entropy contract changed")
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        panic!("HPKE entropy contract changed")
    }
}
impl TryCryptoRng for HpkeOsBytes {}

/// Legacy v1 HPKE note encryption (read-only/historical test compatibility).
/// Active v2 Pool payments must use [`seal_recipient_note`] and [`seal_change_note`].
pub fn seal_note(
    recipient: &ViewingPublicKeyV1,
    context: &NoteContextV1,
    opening: &NoteOpeningV1,
) -> Result<Vec<u8>, Error> {
    change_value(opening.value())?;
    let commitment = aspis_statement::decode_digest_canonical(context.note_commitment())
        .map_err(|_| Error::InvalidCommitment)?;
    if !accepted_commitment(&commitment) {
        return Err(Error::InvalidCommitment);
    }
    let mut rng = HpkeOsBytes { bytes: [0; 32], used: false };
    OsRandom.fill(&mut rng.bytes)?;
    encrypt_note_v1(&mut rng, recipient, context, opening)
        .map(|bytes| bytes.to_vec())
        .map_err(|_| Error::Failed)
}

fn to_pq_context(context: &NoteContextV1) -> Result<PqNoteContext, Error> {
    let commitment = aspis_statement::decode_digest_canonical(context.note_commitment())
        .map_err(|_| Error::InvalidCommitment)?;
    if !accepted_commitment(&commitment) {
        return Err(Error::InvalidCommitment);
    }
    PqNoteContext::new(
        *context.pool(),
        *context.deployment_domain(),
        context.leaf_index(),
        *context.note_commitment(),
    )
    .map_err(|_| Error::InvalidBinding)
}

fn to_pq_opening(opening: &NoteOpeningV1) -> Result<PqNoteOpening, Error> {
    change_value(opening.value())?;
    PqNoteOpening::new(
        *opening.owner_key(),
        opening.value(),
        opening.asset_id(),
        *opening.salt(),
    )
    .map_err(|_| Error::InvalidBinding)
}

/// Encrypt a v2 PQ recipient note envelope (`1,232 B`, X-Wing + ChaCha20-Poly1305).
pub fn seal_recipient_note(
    recipient: &XWingPublicKey,
    context: &NoteContextV1,
    opening: &NoteOpeningV1,
) -> Result<[u8; RECIPIENT_ENVELOPE_BYTES], Error> {
    let pq_ctx = to_pq_context(context)?;
    let pq_opening = to_pq_opening(opening)?;
    encrypt_recipient_note(recipient, &pq_ctx, &pq_opening).map_err(|_| Error::Failed)
}

/// Encrypt a v2 symmetric change / self-deposit note envelope (`136 B`, fits `512 B` deposit cap).
pub fn seal_change_note(
    change_key: &ChangeNoteKey,
    context: &NoteContextV1,
    opening: &NoteOpeningV1,
) -> Result<[u8; CHANGE_ENVELOPE_BYTES], Error> {
    let pq_ctx = to_pq_context(context)?;
    let pq_opening = to_pq_opening(opening)?;
    encrypt_change_note(change_key, &pq_ctx, &pq_opening).map_err(|_| Error::Failed)
}

/// Combined scan credentials for read-only v1 HPKE notes + v2 PQ recipient and change notes.
#[derive(Clone, Copy)]
pub struct NoteScanKeys<'a> {
    pub v1_viewing_secret: Option<&'a ViewingSecretKeyV1>,
    pub v2_xwing_secret: Option<&'a XWingDecapsulationKey>,
    pub v2_change_key: Option<&'a ChangeNoteKey>,
}

/// Scan any note envelope (`ASNE` v1 `144 B`, v2 recipient `1,232 B`, or v2 change `136 B`).
pub fn scan_note_any(
    keys: &NoteScanKeys<'_>,
    context: &NoteContextV1,
    payload: &[u8],
) -> Result<ScanResultV1, Error> {
    if payload.len() < 6 || payload[..4] != NOTE_ENVELOPE_MAGIC {
        return Err(Error::InvalidBinding);
    }
    match payload[4] {
        crate::envelope::POOL_V1_NOTE_ENVELOPE_VERSION => {
            crate::envelope::validate_encrypted_note_payload_v1(payload)
                .map_err(|_| Error::InvalidBinding)?;
            match keys.v1_viewing_secret {
                Some(sk) => scan_note_v1(sk, context, payload).map_err(|_| Error::InvalidBinding),
                None => Ok(ScanResultV1::NotForViewingKey),
            }
        }
        NOTE_ENVELOPE_VERSION_V2 => {
            let pq_ctx = PqNoteContext::new(
                *context.pool(),
                *context.deployment_domain(),
                context.leaf_index(),
                *context.note_commitment(),
            )
            .map_err(|_| Error::InvalidBinding)?;
            let outcome = match payload[5] {
                ENVELOPE_KIND_RECIPIENT_XWING => match keys.v2_xwing_secret {
                    Some(dk) => scan_recipient_note(dk, &pq_ctx, payload)
                        .map_err(|_| Error::InvalidBinding)?,
                    None => {
                        aspis_pq_notes::validate_recipient_envelope(payload)
                            .map_err(|_| Error::InvalidBinding)?;
                        return Ok(ScanResultV1::NotForViewingKey);
                    }
                },
                ENVELOPE_KIND_CHANGE_SYMMETRIC => match keys.v2_change_key {
                    Some(ck) => scan_change_note(ck, &pq_ctx, payload)
                        .map_err(|_| Error::InvalidBinding)?,
                    None => {
                        aspis_pq_notes::validate_change_envelope(payload)
                            .map_err(|_| Error::InvalidBinding)?;
                        return Ok(ScanResultV1::NotForViewingKey);
                    }
                },
                _ => return Err(Error::InvalidBinding),
            };
            match outcome {
                PqScanResult::NotForKey => Ok(ScanResultV1::NotForViewingKey),
                PqScanResult::RecoveredView(opening) => {
                    let note = NoteOpeningV1::new(
                        *opening.owner_key(),
                        opening.value(),
                        opening.asset_id(),
                        *opening.salt(),
                    )
                    .map_err(|_| Error::InvalidBinding)?;
                    Ok(ScanResultV1::RecoveredView(note))
                }
            }
        }
        _ => Err(Error::InvalidBinding),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    struct Draws {
        next: u32,
        calls: usize,
        fail: bool,
    }
    impl Random for Draws {
        fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error> {
            if self.fail {
                return Err(Error::Failed);
            }
            assert_eq!(bytes.len(), 4);
            bytes.copy_from_slice(&self.next.to_le_bytes());
            self.next += 1;
            self.calls += 1;
            Ok(())
        }
    }
    #[test]
    fn k1_independent_draws_k4_protocol_owner() {
        let mut rng = Draws {
            next: 1,
            calls: 0,
            fail: false,
        };
        let n = generate_with(&mut rng, 100, 77).unwrap();
        assert_eq!(rng.calls, 16);
        assert_eq!(n.nullifier_key[0], M31(1));
        assert_eq!(
            *n.opening.owner_key(),
            encode_digest_canonical(&derive_owner_key(&n.nullifier_key))
        );
        let salt = aspis_statement::decode_digest_canonical(n.opening.salt()).unwrap();
        assert_eq!(salt[0], M31(9));
        assert_ne!(salt, n.nullifier_key);
        assert_eq!(
            n.commitment,
            pool_v1_note_commitment(&derive_owner_key(&n.nullifier_key), 100, M31(77), &salt)
        );
    }
    #[test]
    fn k3_no_lane_conditioning_on_first_draws() {
        for start in [1, 17, 1025, 2049] {
            let mut rng = Draws { next: start, calls: 0, fail: false };
            let note = generate_with(&mut rng, 100, 77).unwrap();
            assert_eq!(note.nullifier_key[0], M31(start));
            assert_eq!(rng.calls, 16, "unconditioned fixture must use its first salt");
            assert_eq!(aspis_statement::decode_digest_canonical(note.opening.salt()).unwrap()[0], M31(start + 8));
        }
    }
    #[test]
    fn k2_full_31_bit_law_rejection() {
        assert_eq!(canonical_draw(P.to_le_bytes()), None);
        assert_eq!(canonical_draw((P - 1).to_le_bytes()), Some(M31(P - 1)));
        assert_eq!(
            canonical_draw(0x40000000u32.to_le_bytes()),
            Some(M31(0x40000000))
        );
        assert_eq!(canonical_draw(0x80000000u32.to_le_bytes()), Some(M31(0)));
    }
    #[test]
    fn k7_rng_failure_aborts() {
        let mut rng = Draws {
            next: 1,
            calls: 0,
            fail: true,
        };
        assert!(matches!(
            generate_with(&mut rng, 100, 77),
            Err(Error::Failed)
        ));
        assert_eq!(rng.calls, 0);
    }
    #[test]
    fn c1_zero_value_rejected() {
        assert_eq!(positive_value(0), Err(Error::InvalidValue));
    }
    #[test]
    fn c2_c3_public_sentinel_only() {
        assert!(!accepted_commitment(&[M31(0); 8]));
        for limb in 0..7 {
            let mut cm = [M31(0); 8];
            cm[7] = M31(1);
            cm[limb] = M31(P - 1);
            assert!(accepted_commitment(&cm));
        }
    }
    #[test]
    fn c2_zero_sentinel_resamples_only_salt() {
        struct Forced {
            calls: usize,
        }
        impl Commitment for Forced {
            fn compute(
                &mut self,
                owner: &Digest,
                value: u32,
                asset: M31,
                _salt: &Digest,
            ) -> Digest {
                assert_eq!(*owner, [M31(9); 8]);
                assert_eq!(value, 100);
                assert_eq!(asset, M31(77));
                let mut cm = [M31(1); 8];
                if self.calls == 0 {
                    cm[7] = M31(0);
                }
                self.calls += 1;
                cm
            }
        }
        let mut rng = Draws {
            next: 1,
            calls: 0,
            fail: false,
        };
        let mut hash = Forced { calls: 0 };
        let (salt, cm) = salt_with(&mut rng, &mut hash, &[M31(9); 8], 100, M31(77)).unwrap();
        assert_eq!(hash.calls, 2);
        assert_eq!(rng.calls, 16);
        assert_eq!(salt[0], M31(9));
        assert!(accepted_commitment(&cm));
    }
    #[test]
    fn k6_hpke_roundtrip_and_tamper() {
        use crate::envelope::{scan_note_v1, ScanResultV1, ViewingSecretKeyV1};
        let note = generate_note(100, 77).unwrap();
        let sk = ViewingSecretKeyV1::from_bytes([19; 32]).unwrap();
        let context = NoteContextV1::new(
            [1; 32],
            [2; 32],
            0,
            encode_digest_canonical(&note.commitment),
        )
        .unwrap();
        let mut payload = seal_note(&sk.public_key().unwrap(), &context, &note.opening).unwrap();
        assert!(matches!(
            scan_note_v1(&sk, &context, &payload),
            Ok(ScanResultV1::RecoveredView(_))
        ));
        payload[60] ^= 1;
        assert!(matches!(
            scan_note_v1(&sk, &context, &payload),
            Ok(ScanResultV1::NotForViewingKey)
        ));
    }
}

impl zeroize::Zeroize for Note {
    fn zeroize(&mut self) {
        use zeroize::Zeroize;
        for limb in &mut self.nullifier_key { limb.0.zeroize(); }
        self.opening.zeroize();
    }
}
impl Drop for Note { fn drop(&mut self) { zeroize::Zeroize::zeroize(self); } }
impl zeroize::ZeroizeOnDrop for Note {}

#[cfg(test)]
pub(crate) fn assert_hpke_wipes() {
    fn wipes<T: zeroize::ZeroizeOnDrop>() {}
    wipes::<HpkeOsBytes>();
}
