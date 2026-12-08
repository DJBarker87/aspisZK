//! Post-quantum note envelopes for Aspis v2:
//! 1. **Recipient note envelope** (`RECIPIENT_ENVELOPE_BYTES = 1,232` B):
//!    X-Wing KEM (`draft-connolly-cfrg-xwing-kem-11`) + domain-separated HKDF-SHA256
//!    + RFC 8439 `ChaCha20-Poly1305` (NO view tag — byte 15 is reserved zero, and
//!    scanning always runs full decapsulation + AEAD with no early return, per
//!    Owner's decision of 6 December 2026 and `lean/pq/EnvelopeSpec.lean:373`).
//! 2. **Symmetric change-note envelope** (`CHANGE_ENVELOPE_BYTES = 136` B):
//!    24-byte random OS salt + domain-separated HKDF-SHA256 from wallet `ChangeNoteKey`
//!    + RFC 8439 `ChaCha20-Poly1305` + 1-byte `view_tag`.
//!
//! Both envelopes reuse the exact v1 80-byte `ASPN` plaintext and exact v1
//! 144-byte `ASNC` public statement context (`POOL_V1_FORMAT_BINDING`, `pool`,
//! `deployment_domain`, `leaf_index`, `note_commitment`) from
//! `crates/aspis-wallet/src/envelope.rs`.
//!
//! # Exact Byte Layouts
//!
//! ## Recipient Note Envelope (1,232 bytes)
//! ```text
//! Offset      Len   Field
//! 0..4          4   Magic: "ASNE" (0x41 0x53 0x4E 0x45)
//! 4             1   Envelope version: 2
//! 5             1   Envelope kind: 0x01 (Recipient X-Wing)
//! 6..8          2   KEM ID (u16 BE): 0x647A (X-Wing draft-11 §7)
//! 8..10         2   KDF ID (u16 BE): 0x0001 (HKDF-SHA256)
//! 10..12        2   AEAD ID (u16 BE): 0x0003 (ChaCha20-Poly1305)
//! 12..14        2   AEAD ciphertext length (u16 BE): 96 (80 B plaintext + 16 B tag)
//! 14..16        2   Reserved: 0x0000 (must be zero; NO view tag on recipient notes)
//! 16..1136   1120   X-Wing KEM ciphertext (ct_M 1,088 B || ct_X 32 B)
//! 1136..1232   96   ChaCha20-Poly1305 ciphertext (80 B ASPN v1 || 16 B Poly1305 tag)
//! ```
//!
//! ## Symmetric Change-Note Envelope (136 bytes)
//! ```text
//! Offset      Len   Field
//! 0..4          4   Magic: "ASNE" (0x41 0x53 0x4E 0x45)
//! 4             1   Envelope version: 2
//! 5             1   Envelope kind: 0x02 (Symmetric change note)
//! 6..8          2   KEM ID (u16 BE): 0x0000 (none / symmetric)
//! 8..10         2   KDF ID (u16 BE): 0x0001 (HKDF-SHA256)
//! 10..12        2   AEAD ID (u16 BE): 0x0003 (ChaCha20-Poly1305)
//! 12..14        2   AEAD ciphertext length (u16 BE): 96 (80 B plaintext + 16 B tag)
//! 14            1   Reserved: 0x00 (must be zero)
//! 15            1   view_tag: 1 byte derived via HKDF from K_change + salt_24 + context
//! 16..40       24   Per-note random salt (24 bytes from OS CSPRNG)
//! 40..136      96   ChaCha20-Poly1305 ciphertext (80 B ASPN v1 || 16 B Poly1305 tag)
//! ```
//!
//! ## ASC8 v2 Carrier & 4,096-Byte Transaction Budget
//! - Carrier header: `208 B`
//! - Private transfer carrier (`208 + 1,232 + 136`): **`1,576 B`** (+1,080 B vs v1 496 B;
//!   worst-case SPL rollover+fee tx = `2,794 B`, leaving `1,302 B` spare under 4,096 B).
//! - Withdrawal carrier (`208 + 136`, no empty recipient slot): **`344 B`** (−152 B vs v1 496 B;
//!   worst-case SPL rollover+fee tx = `1,595 B`, leaving `2,501 B` spare under 4,096 B).
//! - Self-deposit encrypted payload (`136 B`): fits under `POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES = 512`.

use aspis_core::field::{M31, P};
use aspis_statement::{
    VALUE_LIMIT, decode_digest_canonical, derive_owner_key, encode_digest_canonical,
    pool_v1::{POOL_V1_FORMAT_BINDING, POOL_V1_LEAF_CAPACITY, pool_v1_note_commitment},
};
use chacha20poly1305::{
    ChaCha20Poly1305, Key, Nonce, Tag,
    aead::{AeadInOut as _, KeyInit as _},
};
use hkdf::Hkdf;
use sha2::{Digest as _, Sha256};
use subtle::ConstantTimeEq;
use zeroize::{Zeroize, ZeroizeOnDrop};

use crate::{
    kdf::ChangeNoteKey,
    xwing::{
        XWING_CIPHERTEXT_BYTES, XWING_ENCAP_SEED_BYTES, XWING_HPKE_KEM_ID, XWingCiphertext,
        XWingDecapsulationKey, XWingPublicKey,
    },
};

pub const NOTE_ENVELOPE_MAGIC: [u8; 4] = *b"ASNE";
pub const NOTE_ENVELOPE_VERSION_V2: u8 = 2;

/// Envelope kind byte (`payload[5]`) for X-Wing recipient notes.
pub const ENVELOPE_KIND_RECIPIENT_XWING: u8 = 0x01;
/// Envelope kind byte (`payload[5]`) for symmetric wallet change notes.
pub const ENVELOPE_KIND_CHANGE_SYMMETRIC: u8 = 0x02;

pub const SYMMETRIC_KEM_ID_NONE: u16 = 0x0000;
pub const HKDF_SHA256_KDF_ID: u16 = 0x0001;
pub const CHACHA20_POLY1305_AEAD_ID: u16 = 0x0003;

pub const NOTE_ENVELOPE_HEADER_BYTES: usize = 16;
pub const NOTE_PLAINTEXT_BYTES: usize = 80;
pub const NOTE_AEAD_TAG_BYTES: usize = 16;
pub const NOTE_AEAD_CIPHERTEXT_BYTES: usize = NOTE_PLAINTEXT_BYTES + NOTE_AEAD_TAG_BYTES;

/// Total recipient X-Wing note envelope size: `16 + 1,120 + 96 = 1,232` bytes.
pub const RECIPIENT_ENVELOPE_BYTES: usize =
    NOTE_ENVELOPE_HEADER_BYTES + XWING_CIPHERTEXT_BYTES + NOTE_AEAD_CIPHERTEXT_BYTES;

/// Per-note random salt length for symmetric change notes (192 bits).
pub const CHANGE_NOTE_SALT_BYTES: usize = 24;

/// Total symmetric change-note envelope size: `16 + 24 + 96 = 136` bytes.
pub const CHANGE_ENVELOPE_BYTES: usize =
    NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES + NOTE_AEAD_CIPHERTEXT_BYTES;

/// ASC8 v2 carrier and transaction budget constants.
pub const ASC8_V2_HEADER_BYTES: usize = 208;
pub const ASC8_V2_TRANSFER_CARRIER_BYTES: usize =
    ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_BYTES + CHANGE_ENVELOPE_BYTES;
pub const ASC8_V2_WITHDRAWAL_CARRIER_BYTES: usize = ASC8_V2_HEADER_BYTES + CHANGE_ENVELOPE_BYTES;
pub const SIMD_0385_TX_WIRE_LIMIT_BYTES: usize = 4096;

/// Exact v1 plaintext framing reused unchanged (`ASPN` v1, 80 bytes).
pub const NOTE_PLAINTEXT_MAGIC: [u8; 4] = *b"ASPN";
pub const NOTE_PLAINTEXT_VERSION: u8 = 1;
pub const NOTE_DIGEST_ENCODING_VERSION: u8 = 1;

/// Exact v1 public statement context framing reused unchanged (`ASNC` v1, 144 bytes).
pub const NOTE_CONTEXT_MAGIC: [u8; 4] = *b"ASNC";
pub const NOTE_CONTEXT_VERSION: u8 = 1;
pub const NOTE_CONTEXT_BYTES: usize = 144;

const RECIPIENT_KDF_SALT_DOMAIN: &[u8] = b"aspis:pq-notes:v2:recipient-kdf-salt";
const RECIPIENT_AEAD_KEY_NONCE_INFO: &[u8] = b"aspis:pq-notes:v2:recipient:aead-key-nonce";

const CHANGE_KDF_SALT_DOMAIN: &[u8] = b"aspis:pq-notes:v2:change-kdf-salt";
const CHANGE_VIEW_TAG_INFO: &[u8] = b"aspis:pq-notes:v2:change:view-tag";
const CHANGE_AEAD_KEY_NONCE_INFO: &[u8] = b"aspis:pq-notes:v2:change:aead-key-nonce";

const ENVELOPE_KEM_OFFSET: usize = 6;
const ENVELOPE_KDF_OFFSET: usize = 8;
const ENVELOPE_AEAD_OFFSET: usize = 10;
const ENVELOPE_CT_LEN_OFFSET: usize = 12;
const ENVELOPE_RESERVED_OFFSET: usize = 14;
const ENVELOPE_VIEW_TAG_OFFSET: usize = 15;

const PLAINTEXT_OWNER_KEY_OFFSET: usize = 8;
const PLAINTEXT_VALUE_OFFSET: usize = 40;
const PLAINTEXT_ASSET_ID_OFFSET: usize = 44;
const PLAINTEXT_SALT_OFFSET: usize = 48;

/// Fail-closed format and cryptographic errors for v2 PQ note envelopes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnvelopeError {
    InvalidContext,
    WrongEnvelopeLength,
    WrongEnvelopeMagic,
    WrongEnvelopeVersion,
    WrongEnvelopeKind,
    WrongCipherSuite,
    WrongCiphertextLength,
    NonZeroReserved,
    InvalidPlaintext,
    NonCanonicalDigest,
    ValueOutOfRange,
    AssetIdOutOfRange,
    CommitmentMismatch,
    EncapsulationFailed,
    AeadFailed,
    RandomnessFailed,
}

/// Note opening carried inside an encrypted note (`ASPN` v1, 80 bytes).
/// Zeroized on drop; redacted in `Debug`; does not implement `Clone`.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct NoteOpening {
    owner_key: [u8; 32],
    value: u32,
    asset_id: u32,
    salt: [u8; 32],
}

impl NoteOpening {
    pub fn new(
        mut owner_key: [u8; 32],
        mut value: u32,
        mut asset_id: u32,
        mut salt: [u8; 32],
    ) -> Result<Self, EnvelopeError> {
        if let Err(err) = validate_note_fields(&owner_key, value, asset_id, &salt) {
            owner_key.zeroize();
            value.zeroize();
            asset_id.zeroize();
            salt.zeroize();
            return Err(err);
        }
        Ok(Self {
            owner_key,
            value,
            asset_id,
            salt,
        })
    }

    pub fn owner_key(&self) -> &[u8; 32] {
        &self.owner_key
    }

    pub fn value(&self) -> u32 {
        self.value
    }

    pub fn asset_id(&self) -> u32 {
        self.asset_id
    }

    pub fn salt(&self) -> &[u8; 32] {
        &self.salt
    }
}

impl core::fmt::Debug for NoteOpening {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("NoteOpening([REDACTED])")
    }
}

/// Public statement fields bound into the KDF and AEAD AAD (exact v1 `ASNC`
/// 144-byte encoding: `POOL_V1_FORMAT_BINDING`, `pool`, `deployment_domain`,
/// `leaf_index`, `note_commitment`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoteContext {
    pool: [u8; 32],
    deployment_domain: [u8; 32],
    leaf_index: u64,
    note_commitment: [u8; 32],
}

impl NoteContext {
    pub fn new(
        pool: [u8; 32],
        deployment_domain: [u8; 32],
        leaf_index: u64,
        note_commitment: [u8; 32],
    ) -> Result<Self, EnvelopeError> {
        if pool == [0u8; 32]
            || deployment_domain == [0u8; 32]
            || leaf_index >= POOL_V1_LEAF_CAPACITY
            || decode_digest_canonical(&note_commitment).is_err()
        {
            return Err(EnvelopeError::InvalidContext);
        }
        Ok(Self {
            pool,
            deployment_domain,
            leaf_index,
            note_commitment,
        })
    }

    pub fn pool(&self) -> &[u8; 32] {
        &self.pool
    }

    pub fn deployment_domain(&self) -> &[u8; 32] {
        &self.deployment_domain
    }

    pub fn leaf_index(&self) -> u64 {
        self.leaf_index
    }

    pub fn note_commitment(&self) -> &[u8; 32] {
        &self.note_commitment
    }

    /// Encode the exact 144-byte `ASNC` v1 image identical to `aspis-wallet/src/envelope.rs`.
    pub fn encode(&self) -> [u8; NOTE_CONTEXT_BYTES] {
        let mut bytes = [0u8; NOTE_CONTEXT_BYTES];
        bytes[..4].copy_from_slice(&NOTE_CONTEXT_MAGIC);
        bytes[4] = NOTE_CONTEXT_VERSION;
        bytes[5] = NOTE_DIGEST_ENCODING_VERSION;
        bytes[8..40].copy_from_slice(&POOL_V1_FORMAT_BINDING);
        bytes[40..72].copy_from_slice(&self.pool);
        bytes[72..104].copy_from_slice(&self.deployment_domain);
        bytes[104..112].copy_from_slice(&self.leaf_index.to_le_bytes());
        bytes[112..144].copy_from_slice(&self.note_commitment);
        bytes
    }
}

/// Result of scanning one encrypted note payload.
pub enum ScanResult {
    /// View-tag mismatch or AEAD authentication failure. Normal outcome for
    /// notes addressed to another wallet or tampered ciphertexts/AAD.
    NotForKey,
    /// Authenticated decryption succeeded and the plaintext recomputed the
    /// exact public note commitment. View-only until [`note_matches_spending_key`]
    /// succeeds locally.
    RecoveredView(NoteOpening),
}

impl core::fmt::Debug for ScanResult {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::NotForKey => f.write_str("ScanResult::NotForKey"),
            Self::RecoveredView(_) => f.write_str("ScanResult::RecoveredView([REDACTED])"),
        }
    }
}

/// Diagnostic breakdown of a scan attempt, distinguishing view-tag rejection
/// from a 1/256 view-tag false positive rejected by AEAD authentication.
pub enum ScanOutcome {
    /// Rejected immediately by the 1-byte `view_tag` check (AEAD skipped).
    ViewTagMismatch,
    /// The 1-byte `view_tag` matched (1/256 false positive on unrelated notes,
    /// or tampered ciphertext), and AEAD authentication rejected the payload.
    ViewTagMatchedAeadRejected,
    /// Authenticated decryption and commitment recomputation succeeded.
    RecoveredView(NoteOpening),
}

impl core::fmt::Debug for ScanOutcome {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ViewTagMismatch => f.write_str("ScanOutcome::ViewTagMismatch"),
            Self::ViewTagMatchedAeadRejected => {
                f.write_str("ScanOutcome::ViewTagMatchedAeadRejected")
            }
            Self::RecoveredView(_) => f.write_str("ScanOutcome::RecoveredView([REDACTED])"),
        }
    }
}

impl ScanOutcome {
    pub fn into_scan_result(self) -> ScanResult {
        match self {
            Self::ViewTagMismatch | Self::ViewTagMatchedAeadRejected => ScanResult::NotForKey,
            Self::RecoveredView(opening) => ScanResult::RecoveredView(opening),
        }
    }
}

/// Recompute the frozen Pool V1 Poseidon2 note commitment from decrypted fields.
pub fn recompute_note_commitment(note: &NoteOpening) -> Result<[u8; 32], EnvelopeError> {
    let mut owner_key =
        decode_digest_canonical(&note.owner_key).map_err(|_| EnvelopeError::NonCanonicalDigest)?;
    let mut salt =
        decode_digest_canonical(&note.salt).map_err(|_| EnvelopeError::NonCanonicalDigest)?;
    if note.value >= VALUE_LIMIT {
        return Err(EnvelopeError::ValueOutOfRange);
    }
    if note.asset_id >= P {
        return Err(EnvelopeError::AssetIdOutOfRange);
    }
    let commitment = pool_v1_note_commitment(&owner_key, note.value, M31(note.asset_id), &salt);
    owner_key.fill(M31(0));
    salt.fill(M31(0));
    Ok(encode_digest_canonical(&commitment))
}

/// Check whether a recovered note belongs to one local `nullifier_key`.
pub fn note_matches_spending_key(
    note: &NoteOpening,
    nullifier_key: &[u8; 32],
) -> Result<bool, EnvelopeError> {
    let mut nk =
        decode_digest_canonical(nullifier_key).map_err(|_| EnvelopeError::NonCanonicalDigest)?;
    let mut derived = derive_owner_key(&nk);
    let derived_bytes = encode_digest_canonical(&derived);
    nk.fill(M31(0));
    derived.fill(M31(0));
    Ok(bool::from(derived_bytes.ct_eq(&note.owner_key)))
}

/// Validate canonical public framing of a 1,232-byte recipient X-Wing envelope.
/// Both reserved bytes (`14` and `15`) must be zero: recipient notes carry no view tag.
pub fn validate_recipient_envelope(payload: &[u8]) -> Result<(), EnvelopeError> {
    if payload.len() != RECIPIENT_ENVELOPE_BYTES {
        return Err(EnvelopeError::WrongEnvelopeLength);
    }
    validate_header_common(
        &payload[..NOTE_ENVELOPE_HEADER_BYTES],
        ENVELOPE_KIND_RECIPIENT_XWING,
        XWING_HPKE_KEM_ID,
    )?;
    if payload[ENVELOPE_VIEW_TAG_OFFSET] != 0 {
        return Err(EnvelopeError::NonZeroReserved);
    }
    Ok(())
}

/// Validate canonical public framing of a 136-byte symmetric change envelope.
pub fn validate_change_envelope(payload: &[u8]) -> Result<(), EnvelopeError> {
    if payload.len() != CHANGE_ENVELOPE_BYTES {
        return Err(EnvelopeError::WrongEnvelopeLength);
    }
    validate_header_common(
        &payload[..NOTE_ENVELOPE_HEADER_BYTES],
        ENVELOPE_KIND_CHANGE_SYMMETRIC,
        SYMMETRIC_KEM_ID_NONE,
    )
}

/// Encrypt a recipient note using fresh OS randomness for X-Wing encapsulation.
pub fn encrypt_recipient_note(
    recipient_pk: &XWingPublicKey,
    context: &NoteContext,
    note: &NoteOpening,
) -> Result<[u8; RECIPIENT_ENVELOPE_BYTES], EnvelopeError> {
    let mut eseed = [0u8; XWING_ENCAP_SEED_BYTES];
    getrandom::fill(&mut eseed).map_err(|_| EnvelopeError::RandomnessFailed)?;
    let result = encrypt_recipient_note_with_seed(recipient_pk, context, note, &eseed);
    eseed.zeroize();
    result
}

/// Deterministic variant of [`encrypt_recipient_note`] for test vectors and
/// explicit RNG injection. Callers MUST supply 64 fresh random bytes per note.
pub fn encrypt_recipient_note_with_seed(
    recipient_pk: &XWingPublicKey,
    context: &NoteContext,
    note: &NoteOpening,
    eseed: &[u8; XWING_ENCAP_SEED_BYTES],
) -> Result<[u8; RECIPIENT_ENVELOPE_BYTES], EnvelopeError> {
    let recomputed = recompute_note_commitment(note)?;
    if !bool::from(recomputed.ct_eq(context.note_commitment())) {
        return Err(EnvelopeError::CommitmentMismatch);
    }

    let (ss, kem_ct) = recipient_pk
        .encapsulate_derand(eseed)
        .map_err(|_| EnvelopeError::EncapsulationFailed)?;

    let header = build_header_prefix(ENVELOPE_KIND_RECIPIENT_XWING, XWING_HPKE_KEM_ID);
    debug_assert_eq!(header[ENVELOPE_VIEW_TAG_OFFSET], 0);
    let ctx_bytes = context.encode();
    let prk = recipient_prk(ss.as_bytes(), &header[..ENVELOPE_VIEW_TAG_OFFSET], &ctx_bytes, kem_ct.as_bytes());

    let (mut key_bytes, mut nonce_bytes) =
        derive_aead_key_nonce(&prk, RECIPIENT_AEAD_KEY_NONCE_INFO);

    let mut aad = [0u8; NOTE_ENVELOPE_HEADER_BYTES + NOTE_CONTEXT_BYTES];
    aad[..NOTE_ENVELOPE_HEADER_BYTES].copy_from_slice(&header);
    aad[NOTE_ENVELOPE_HEADER_BYTES..].copy_from_slice(&ctx_bytes);

    let mut buf = encode_note_plaintext(note);
    let cipher = ChaCha20Poly1305::new(&Key::from(key_bytes));
    let tag_res = cipher.encrypt_inout_detached(&Nonce::from(nonce_bytes), &aad, (&mut buf[..]).into());
    key_bytes.zeroize();
    nonce_bytes.zeroize();

    let tag = match tag_res {
        Ok(tag) => tag,
        Err(_) => {
            buf.zeroize();
            return Err(EnvelopeError::AeadFailed);
        }
    };

    let mut payload = [0u8; RECIPIENT_ENVELOPE_BYTES];
    payload[..NOTE_ENVELOPE_HEADER_BYTES].copy_from_slice(&header);
    payload[NOTE_ENVELOPE_HEADER_BYTES..NOTE_ENVELOPE_HEADER_BYTES + XWING_CIPHERTEXT_BYTES]
        .copy_from_slice(kem_ct.as_bytes());
    let ct_off = NOTE_ENVELOPE_HEADER_BYTES + XWING_CIPHERTEXT_BYTES;
    payload[ct_off..ct_off + NOTE_PLAINTEXT_BYTES].copy_from_slice(&buf);
    payload[ct_off + NOTE_PLAINTEXT_BYTES..].copy_from_slice(tag.as_slice());
    buf.zeroize();
    Ok(payload)
}

/// Scan a 1,232-byte recipient X-Wing note envelope with the wallet's cached
/// [`XWingDecapsulationKey`].
pub fn scan_recipient_note(
    dk: &XWingDecapsulationKey,
    context: &NoteContext,
    payload: &[u8],
) -> Result<ScanResult, EnvelopeError> {
    Ok(scan_recipient_note_with_outcome(dk, context, payload)?.into_scan_result())
}

/// Same as [`scan_recipient_note`], returning [`ScanOutcome`].
/// Recipient notes carry no view tag, so scanning ALWAYS executes the full X-Wing
/// decapsulation and ChaCha20-Poly1305 AEAD check with no early return (never
/// returning `ScanOutcome::ViewTagMismatch`).
pub fn scan_recipient_note_with_outcome(
    dk: &XWingDecapsulationKey,
    context: &NoteContext,
    payload: &[u8],
) -> Result<ScanOutcome, EnvelopeError> {
    validate_recipient_envelope(payload)?;

    let header = &payload[..NOTE_ENVELOPE_HEADER_BYTES];
    let kem_ct = XWingCiphertext::from_slice(
        &payload[NOTE_ENVELOPE_HEADER_BYTES..NOTE_ENVELOPE_HEADER_BYTES + XWING_CIPHERTEXT_BYTES],
    )
    .map_err(|_| EnvelopeError::WrongEnvelopeLength)?;
    let ss = dk.decapsulate(&kem_ct);

    let ctx_bytes = context.encode();
    let prk = recipient_prk(
        ss.as_bytes(),
        &header[..ENVELOPE_VIEW_TAG_OFFSET],
        &ctx_bytes,
        kem_ct.as_bytes(),
    );

    let (mut key_bytes, mut nonce_bytes) =
        derive_aead_key_nonce(&prk, RECIPIENT_AEAD_KEY_NONCE_INFO);
    let mut aad = [0u8; NOTE_ENVELOPE_HEADER_BYTES + NOTE_CONTEXT_BYTES];
    aad[..NOTE_ENVELOPE_HEADER_BYTES].copy_from_slice(header);
    aad[NOTE_ENVELOPE_HEADER_BYTES..].copy_from_slice(&ctx_bytes);

    let ct_off = NOTE_ENVELOPE_HEADER_BYTES + XWING_CIPHERTEXT_BYTES;
    let mut buf = [0u8; NOTE_PLAINTEXT_BYTES];
    buf.copy_from_slice(&payload[ct_off..ct_off + NOTE_PLAINTEXT_BYTES]);
    let mut tag_bytes = [0u8; NOTE_AEAD_TAG_BYTES];
    tag_bytes.copy_from_slice(&payload[ct_off + NOTE_PLAINTEXT_BYTES..]);

    let cipher = ChaCha20Poly1305::new(&Key::from(key_bytes));
    let open_res = cipher.decrypt_inout_detached(
        &Nonce::from(nonce_bytes),
        &aad,
        (&mut buf[..]).into(),
        &Tag::from(tag_bytes),
    );
    key_bytes.zeroize();
    nonce_bytes.zeroize();

    if open_res.is_err() {
        buf.zeroize();
        return Ok(ScanOutcome::ViewTagMatchedAeadRejected);
    }

    let opening_res = decode_note_plaintext(&buf);
    buf.zeroize();
    let opening = opening_res?;
    let recomputed = recompute_note_commitment(&opening)?;
    if !bool::from(recomputed.ct_eq(context.note_commitment())) {
        return Err(EnvelopeError::CommitmentMismatch);
    }
    Ok(ScanOutcome::RecoveredView(opening))
}

/// Encrypt a change note (or self-deposit) with the wallet's own symmetric
/// [`ChangeNoteKey`] and a fresh 24-byte OS random salt.
pub fn encrypt_change_note(
    change_key: &ChangeNoteKey,
    context: &NoteContext,
    note: &NoteOpening,
) -> Result<[u8; CHANGE_ENVELOPE_BYTES], EnvelopeError> {
    let mut note_salt = [0u8; CHANGE_NOTE_SALT_BYTES];
    getrandom::fill(&mut note_salt).map_err(|_| EnvelopeError::RandomnessFailed)?;
    encrypt_change_note_with_salt(change_key, context, note, &note_salt)
}

/// Deterministic variant of [`encrypt_change_note`] for tests. Callers MUST
/// supply 24 fresh random bytes per note in production.
pub fn encrypt_change_note_with_salt(
    change_key: &ChangeNoteKey,
    context: &NoteContext,
    note: &NoteOpening,
    note_salt: &[u8; CHANGE_NOTE_SALT_BYTES],
) -> Result<[u8; CHANGE_ENVELOPE_BYTES], EnvelopeError> {
    let recomputed = recompute_note_commitment(note)?;
    if !bool::from(recomputed.ct_eq(context.note_commitment())) {
        return Err(EnvelopeError::CommitmentMismatch);
    }

    let mut header = build_header_prefix(ENVELOPE_KIND_CHANGE_SYMMETRIC, SYMMETRIC_KEM_ID_NONE);
    let ctx_bytes = context.encode();
    let prk = change_prk(
        change_key.as_bytes(),
        &header[..ENVELOPE_VIEW_TAG_OFFSET],
        &ctx_bytes,
        note_salt,
    );
    let view_tag = derive_view_tag(&prk, CHANGE_VIEW_TAG_INFO);
    header[ENVELOPE_VIEW_TAG_OFFSET] = view_tag;

    let (mut key_bytes, mut nonce_bytes) = derive_aead_key_nonce(&prk, CHANGE_AEAD_KEY_NONCE_INFO);
    let mut aad = [0u8; NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES + NOTE_CONTEXT_BYTES];
    aad[..NOTE_ENVELOPE_HEADER_BYTES].copy_from_slice(&header);
    aad[NOTE_ENVELOPE_HEADER_BYTES..NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES]
        .copy_from_slice(note_salt);
    aad[NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES..].copy_from_slice(&ctx_bytes);

    let mut buf = encode_note_plaintext(note);
    let cipher = ChaCha20Poly1305::new(&Key::from(key_bytes));
    let tag_res = cipher.encrypt_inout_detached(&Nonce::from(nonce_bytes), &aad, (&mut buf[..]).into());
    key_bytes.zeroize();
    nonce_bytes.zeroize();

    let tag = match tag_res {
        Ok(tag) => tag,
        Err(_) => {
            buf.zeroize();
            return Err(EnvelopeError::AeadFailed);
        }
    };

    let mut payload = [0u8; CHANGE_ENVELOPE_BYTES];
    payload[..NOTE_ENVELOPE_HEADER_BYTES].copy_from_slice(&header);
    payload[NOTE_ENVELOPE_HEADER_BYTES..NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES]
        .copy_from_slice(note_salt);
    let ct_off = NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES;
    payload[ct_off..ct_off + NOTE_PLAINTEXT_BYTES].copy_from_slice(&buf);
    payload[ct_off + NOTE_PLAINTEXT_BYTES..].copy_from_slice(tag.as_slice());
    buf.zeroize();
    Ok(payload)
}

/// Scan a 136-byte symmetric change-note envelope with the wallet's [`ChangeNoteKey`].
pub fn scan_change_note(
    change_key: &ChangeNoteKey,
    context: &NoteContext,
    payload: &[u8],
) -> Result<ScanResult, EnvelopeError> {
    Ok(scan_change_note_with_outcome(change_key, context, payload)?.into_scan_result())
}

/// Same as [`scan_change_note`], exposing view-tag fast rejection vs AEAD rejection.
pub fn scan_change_note_with_outcome(
    change_key: &ChangeNoteKey,
    context: &NoteContext,
    payload: &[u8],
) -> Result<ScanOutcome, EnvelopeError> {
    validate_change_envelope(payload)?;

    let header = &payload[..NOTE_ENVELOPE_HEADER_BYTES];
    let note_salt: &[u8; CHANGE_NOTE_SALT_BYTES] = payload
        [NOTE_ENVELOPE_HEADER_BYTES..NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES]
        .try_into()
        .expect("fixed change salt slice");

    let ctx_bytes = context.encode();
    let prk = change_prk(
        change_key.as_bytes(),
        &header[..ENVELOPE_VIEW_TAG_OFFSET],
        &ctx_bytes,
        note_salt,
    );
    let expected_tag = derive_view_tag(&prk, CHANGE_VIEW_TAG_INFO);
    if !bool::from(expected_tag.ct_eq(&header[ENVELOPE_VIEW_TAG_OFFSET])) {
        return Ok(ScanOutcome::ViewTagMismatch);
    }

    let (mut key_bytes, mut nonce_bytes) = derive_aead_key_nonce(&prk, CHANGE_AEAD_KEY_NONCE_INFO);
    let mut aad = [0u8; NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES + NOTE_CONTEXT_BYTES];
    aad[..NOTE_ENVELOPE_HEADER_BYTES].copy_from_slice(header);
    aad[NOTE_ENVELOPE_HEADER_BYTES..NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES]
        .copy_from_slice(note_salt);
    aad[NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES..].copy_from_slice(&ctx_bytes);

    let ct_off = NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES;
    let mut buf = [0u8; NOTE_PLAINTEXT_BYTES];
    buf.copy_from_slice(&payload[ct_off..ct_off + NOTE_PLAINTEXT_BYTES]);
    let mut tag_bytes = [0u8; NOTE_AEAD_TAG_BYTES];
    tag_bytes.copy_from_slice(&payload[ct_off + NOTE_PLAINTEXT_BYTES..]);

    let cipher = ChaCha20Poly1305::new(&Key::from(key_bytes));
    let open_res = cipher.decrypt_inout_detached(
        &Nonce::from(nonce_bytes),
        &aad,
        (&mut buf[..]).into(),
        &Tag::from(tag_bytes),
    );
    key_bytes.zeroize();
    nonce_bytes.zeroize();

    if open_res.is_err() {
        buf.zeroize();
        return Ok(ScanOutcome::ViewTagMatchedAeadRejected);
    }

    let opening_res = decode_note_plaintext(&buf);
    buf.zeroize();
    let opening = opening_res?;
    let recomputed = recompute_note_commitment(&opening)?;
    if !bool::from(recomputed.ct_eq(context.note_commitment())) {
        return Err(EnvelopeError::CommitmentMismatch);
    }
    Ok(ScanOutcome::RecoveredView(opening))
}

fn build_header_prefix(kind: u8, kem_id: u16) -> [u8; NOTE_ENVELOPE_HEADER_BYTES] {
    let mut header = [0u8; NOTE_ENVELOPE_HEADER_BYTES];
    header[..4].copy_from_slice(&NOTE_ENVELOPE_MAGIC);
    header[4] = NOTE_ENVELOPE_VERSION_V2;
    header[5] = kind;
    header[ENVELOPE_KEM_OFFSET..ENVELOPE_KDF_OFFSET].copy_from_slice(&kem_id.to_be_bytes());
    header[ENVELOPE_KDF_OFFSET..ENVELOPE_AEAD_OFFSET]
        .copy_from_slice(&HKDF_SHA256_KDF_ID.to_be_bytes());
    header[ENVELOPE_AEAD_OFFSET..ENVELOPE_CT_LEN_OFFSET]
        .copy_from_slice(&CHACHA20_POLY1305_AEAD_ID.to_be_bytes());
    header[ENVELOPE_CT_LEN_OFFSET..ENVELOPE_RESERVED_OFFSET]
        .copy_from_slice(&(NOTE_AEAD_CIPHERTEXT_BYTES as u16).to_be_bytes());
    header[ENVELOPE_RESERVED_OFFSET] = 0;
    header[ENVELOPE_VIEW_TAG_OFFSET] = 0;
    header
}

fn validate_header_common(
    header: &[u8],
    expected_kind: u8,
    expected_kem_id: u16,
) -> Result<(), EnvelopeError> {
    if header.len() != NOTE_ENVELOPE_HEADER_BYTES {
        return Err(EnvelopeError::WrongEnvelopeLength);
    }
    if header[..4] != NOTE_ENVELOPE_MAGIC {
        return Err(EnvelopeError::WrongEnvelopeMagic);
    }
    if header[4] != NOTE_ENVELOPE_VERSION_V2 {
        return Err(EnvelopeError::WrongEnvelopeVersion);
    }
    if header[5] != expected_kind {
        return Err(EnvelopeError::WrongEnvelopeKind);
    }
    let kem_id = u16::from_be_bytes(
        header[ENVELOPE_KEM_OFFSET..ENVELOPE_KDF_OFFSET]
            .try_into()
            .unwrap(),
    );
    let kdf_id = u16::from_be_bytes(
        header[ENVELOPE_KDF_OFFSET..ENVELOPE_AEAD_OFFSET]
            .try_into()
            .unwrap(),
    );
    let aead_id = u16::from_be_bytes(
        header[ENVELOPE_AEAD_OFFSET..ENVELOPE_CT_LEN_OFFSET]
            .try_into()
            .unwrap(),
    );
    if kem_id != expected_kem_id
        || kdf_id != HKDF_SHA256_KDF_ID
        || aead_id != CHACHA20_POLY1305_AEAD_ID
    {
        return Err(EnvelopeError::WrongCipherSuite);
    }
    let ct_len = usize::from(u16::from_be_bytes(
        header[ENVELOPE_CT_LEN_OFFSET..ENVELOPE_RESERVED_OFFSET]
            .try_into()
            .unwrap(),
    ));
    if ct_len != NOTE_AEAD_CIPHERTEXT_BYTES {
        return Err(EnvelopeError::WrongCiphertextLength);
    }
    if header[ENVELOPE_RESERVED_OFFSET] != 0 {
        return Err(EnvelopeError::NonZeroReserved);
    }
    Ok(())
}

fn recipient_prk(
    ss: &[u8; 32],
    header_prefix: &[u8],
    context_bytes: &[u8; NOTE_CONTEXT_BYTES],
    kem_ct: &[u8; XWING_CIPHERTEXT_BYTES],
) -> Hkdf<Sha256> {
    let mut h = Sha256::new();
    h.update(RECIPIENT_KDF_SALT_DOMAIN);
    h.update(header_prefix);
    h.update(context_bytes);
    h.update(kem_ct);
    let salt: [u8; 32] = h.finalize().into();
    Hkdf::<Sha256>::new(Some(&salt), ss)
}

fn change_prk(
    change_key: &[u8; 32],
    header_prefix: &[u8],
    context_bytes: &[u8; NOTE_CONTEXT_BYTES],
    note_salt: &[u8; CHANGE_NOTE_SALT_BYTES],
) -> Hkdf<Sha256> {
    let mut h = Sha256::new();
    h.update(CHANGE_KDF_SALT_DOMAIN);
    h.update(header_prefix);
    h.update(context_bytes);
    h.update(note_salt);
    let salt: [u8; 32] = h.finalize().into();
    Hkdf::<Sha256>::new(Some(&salt), change_key)
}

fn derive_view_tag(prk: &Hkdf<Sha256>, info: &[u8]) -> u8 {
    let mut tag = [0u8; 1];
    prk.expand(info, &mut tag)
        .expect("1-byte HKDF-SHA256 expand is valid");
    tag[0]
}

fn derive_aead_key_nonce(prk: &Hkdf<Sha256>, info: &[u8]) -> ([u8; 32], [u8; 12]) {
    let mut okm = [0u8; 44];
    prk.expand(info, &mut okm)
        .expect("44-byte HKDF-SHA256 expand is valid");
    let mut key = [0u8; 32];
    let mut nonce = [0u8; 12];
    key.copy_from_slice(&okm[..32]);
    nonce.copy_from_slice(&okm[32..44]);
    okm.zeroize();
    (key, nonce)
}

fn validate_note_fields(
    owner_key: &[u8; 32],
    value: u32,
    asset_id: u32,
    salt: &[u8; 32],
) -> Result<(), EnvelopeError> {
    if !digest_bytes_are_canonical(owner_key) || !digest_bytes_are_canonical(salt) {
        return Err(EnvelopeError::NonCanonicalDigest);
    }
    if value >= VALUE_LIMIT {
        return Err(EnvelopeError::ValueOutOfRange);
    }
    if asset_id >= P {
        return Err(EnvelopeError::AssetIdOutOfRange);
    }
    Ok(())
}

fn digest_bytes_are_canonical(bytes: &[u8; 32]) -> bool {
    bytes
        .chunks_exact(4)
        .all(|limb| u32::from_le_bytes(limb.try_into().unwrap()) < P)
}

fn encode_note_plaintext(note: &NoteOpening) -> [u8; NOTE_PLAINTEXT_BYTES] {
    let mut bytes = [0u8; NOTE_PLAINTEXT_BYTES];
    bytes[..4].copy_from_slice(&NOTE_PLAINTEXT_MAGIC);
    bytes[4] = NOTE_PLAINTEXT_VERSION;
    bytes[5] = NOTE_DIGEST_ENCODING_VERSION;
    bytes[PLAINTEXT_OWNER_KEY_OFFSET..PLAINTEXT_VALUE_OFFSET].copy_from_slice(&note.owner_key);
    bytes[PLAINTEXT_VALUE_OFFSET..PLAINTEXT_ASSET_ID_OFFSET]
        .copy_from_slice(&note.value.to_le_bytes());
    bytes[PLAINTEXT_ASSET_ID_OFFSET..PLAINTEXT_SALT_OFFSET]
        .copy_from_slice(&note.asset_id.to_le_bytes());
    bytes[PLAINTEXT_SALT_OFFSET..].copy_from_slice(&note.salt);
    bytes
}

fn decode_note_plaintext(bytes: &[u8]) -> Result<NoteOpening, EnvelopeError> {
    if bytes.len() != NOTE_PLAINTEXT_BYTES
        || bytes[..4] != NOTE_PLAINTEXT_MAGIC
        || bytes[4] != NOTE_PLAINTEXT_VERSION
        || bytes[5] != NOTE_DIGEST_ENCODING_VERSION
        || bytes[6..8] != [0u8; 2]
    {
        return Err(EnvelopeError::InvalidPlaintext);
    }
    NoteOpening::new(
        bytes[PLAINTEXT_OWNER_KEY_OFFSET..PLAINTEXT_VALUE_OFFSET]
            .try_into()
            .map_err(|_| EnvelopeError::InvalidPlaintext)?,
        u32::from_le_bytes(
            bytes[PLAINTEXT_VALUE_OFFSET..PLAINTEXT_ASSET_ID_OFFSET]
                .try_into()
                .map_err(|_| EnvelopeError::InvalidPlaintext)?,
        ),
        u32::from_le_bytes(
            bytes[PLAINTEXT_ASSET_ID_OFFSET..PLAINTEXT_SALT_OFFSET]
                .try_into()
                .map_err(|_| EnvelopeError::InvalidPlaintext)?,
        ),
        bytes[PLAINTEXT_SALT_OFFSET..]
            .try_into()
            .map_err(|_| EnvelopeError::InvalidPlaintext)?,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kdf::derive_pq_wallet_keys_from_solflare_signature;

    fn canonical_digest(seed: u32) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[i * 4..(i + 1) * 4].copy_from_slice(&(seed + i as u32 + 1).to_le_bytes());
        }
        out
    }

    fn sample_note_and_context(owner_key: [u8; 32], leaf_index: u64) -> (NoteOpening, NoteContext) {
        let salt = canonical_digest(9000 + leaf_index as u32);
        let note = NoteOpening::new(owner_key, 123_456, 77, salt).unwrap();
        let cm = recompute_note_commitment(&note).unwrap();
        let ctx = NoteContext::new([0x11; 32], [0x22; 32], leaf_index, cm).unwrap();
        (note, ctx)
    }

    #[test]
    fn recipient_and_change_round_trips_and_spend_match() {
        let sig = [0x7a; 64];
        let bob = derive_pq_wallet_keys_from_solflare_signature(&sig, 0);
        let alice = derive_pq_wallet_keys_from_solflare_signature(&[0x3c; 64], 0);

        // Recipient note round trip
        let (note, ctx) = sample_note_and_context(*bob.owner_key_bytes(), 42);
        let payload = encrypt_recipient_note(bob.address().xwing_public_key(), &ctx, &note).unwrap();
        assert_eq!(payload.len(), RECIPIENT_ENVELOPE_BYTES);
        assert_eq!(payload.len(), 1232);

        match scan_recipient_note(bob.xwing_decapsulation_key(), &ctx, &payload).unwrap() {
            ScanResult::RecoveredView(rec) => {
                assert_eq!(rec.owner_key(), note.owner_key());
                assert_eq!(rec.value(), note.value());
                assert_eq!(rec.asset_id(), note.asset_id());
                assert_eq!(rec.salt(), note.salt());
                assert!(note_matches_spending_key(&rec, &bob.nullifier_key_bytes()).unwrap());
                assert!(!note_matches_spending_key(&rec, &alice.nullifier_key_bytes()).unwrap());
            }
            ScanResult::NotForKey => panic!("expected recovery"),
        }

        // Wrong recipient key fails cleanly
        assert!(matches!(
            scan_recipient_note(alice.xwing_decapsulation_key(), &ctx, &payload).unwrap(),
            ScanResult::NotForKey
        ));

        // Symmetric change note round trip
        let (chg, chg_ctx) = sample_note_and_context(*alice.owner_key_bytes(), 43);
        let chg_payload = encrypt_change_note(alice.change_note_key(), &chg_ctx, &chg).unwrap();
        assert_eq!(chg_payload.len(), CHANGE_ENVELOPE_BYTES);
        assert_eq!(chg_payload.len(), 136);

        match scan_change_note(alice.change_note_key(), &chg_ctx, &chg_payload).unwrap() {
            ScanResult::RecoveredView(rec) => {
                assert_eq!(rec.owner_key(), chg.owner_key());
                assert_eq!(rec.value(), chg.value());
                assert_eq!(rec.asset_id(), chg.asset_id());
                assert_eq!(rec.salt(), chg.salt());
                assert!(note_matches_spending_key(&rec, &alice.nullifier_key_bytes()).unwrap());
            }
            ScanResult::NotForKey => panic!("expected change recovery"),
        }

        // Wrong wallet change key fails cleanly
        assert!(matches!(
            scan_change_note(bob.change_note_key(), &chg_ctx, &chg_payload).unwrap(),
            ScanResult::NotForKey
        ));
    }

    #[test]
    fn tampered_ciphertext_header_and_context_rejected() {
        let bob = derive_pq_wallet_keys_from_solflare_signature(&[0x91; 64], 0);
        let (note, ctx) = sample_note_and_context(*bob.owner_key_bytes(), 7);
        let eseed = [0x44; 64];
        let payload =
            encrypt_recipient_note_with_seed(bob.address().xwing_public_key(), &ctx, &note, &eseed)
                .unwrap();

        // Byte 15 is reserved zero on recipient envelopes (no view tag): non-zero rejected.
        assert_eq!(payload[ENVELOPE_RESERVED_OFFSET], 0);
        assert_eq!(payload[ENVELOPE_VIEW_TAG_OFFSET], 0);
        let mut p = payload;
        p[ENVELOPE_VIEW_TAG_OFFSET] ^= 0x01;
        assert_eq!(
            scan_recipient_note_with_outcome(bob.xwing_decapsulation_key(), &ctx, &p).unwrap_err(),
            EnvelopeError::NonZeroReserved
        );

        // Tamper ML-KEM ciphertext -> rejected
        let mut p = payload;
        p[NOTE_ENVELOPE_HEADER_BYTES] ^= 0x01;
        assert!(matches!(
            scan_recipient_note(bob.xwing_decapsulation_key(), &ctx, &p).unwrap(),
            ScanResult::NotForKey
        ));

        // Tamper X25519 ciphertext -> rejected
        let mut p = payload;
        p[NOTE_ENVELOPE_HEADER_BYTES + XWING_CIPHERTEXT_BYTES - 1] ^= 0x01;
        assert!(matches!(
            scan_recipient_note(bob.xwing_decapsulation_key(), &ctx, &p).unwrap(),
            ScanResult::NotForKey
        ));

        // Tamper AEAD ciphertext -> view tag still matches, AEAD rejects!
        let mut p = payload;
        p[NOTE_ENVELOPE_HEADER_BYTES + XWING_CIPHERTEXT_BYTES + 10] ^= 0x80;
        assert!(matches!(
            scan_recipient_note_with_outcome(bob.xwing_decapsulation_key(), &ctx, &p).unwrap(),
            ScanOutcome::ViewTagMatchedAeadRejected
        ));

        // Tamper AEAD tag -> view tag still matches, AEAD rejects!
        let mut p = payload;
        p[RECIPIENT_ENVELOPE_BYTES - 1] ^= 0x01;
        assert!(matches!(
            scan_recipient_note_with_outcome(bob.xwing_decapsulation_key(), &ctx, &p).unwrap(),
            ScanOutcome::ViewTagMatchedAeadRejected
        ));

        // Tamper public statement context (wrong leaf_index / pool / domain) -> rejected
        let bad_leaf = NoteContext::new(*ctx.pool(), *ctx.deployment_domain(), 8, *ctx.note_commitment()).unwrap();
        assert!(matches!(
            scan_recipient_note(bob.xwing_decapsulation_key(), &bad_leaf, &payload).unwrap(),
            ScanResult::NotForKey
        ));
        let bad_pool = NoteContext::new([0x99; 32], *ctx.deployment_domain(), 7, *ctx.note_commitment()).unwrap();
        assert!(matches!(
            scan_recipient_note(bob.xwing_decapsulation_key(), &bad_pool, &payload).unwrap(),
            ScanResult::NotForKey
        ));

        // Tamper symmetric change note (salt, AEAD ct, tag, context)
        let chg_payload =
            encrypt_change_note_with_salt(bob.change_note_key(), &ctx, &note, &[0xaa; 24]).unwrap();
        let mut c = chg_payload;
        c[NOTE_ENVELOPE_HEADER_BYTES] ^= 0x01;
        assert!(matches!(
            scan_change_note(bob.change_note_key(), &ctx, &c).unwrap(),
            ScanResult::NotForKey
        ));
        let mut c = chg_payload;
        c[CHANGE_ENVELOPE_BYTES - 1] ^= 0x01;
        assert!(matches!(
            scan_change_note_with_outcome(bob.change_note_key(), &ctx, &c).unwrap(),
            ScanOutcome::ViewTagMatchedAeadRejected
        ));
        assert!(matches!(
            scan_change_note(bob.change_note_key(), &bad_leaf, &chg_payload).unwrap(),
            ScanResult::NotForKey
        ));
    }

    /// Owner decision of 6 December 2026 ("ok drop the tag on notes to others",
    /// `lean/pq/EnvelopeSpec.lean:373`): recipient envelopes MUST NOT carry a view tag
    /// (byte 15 stays reserved zero), and recipient scanning MUST ALWAYS execute full
    /// decapsulation + AEAD with NO early return (`ViewTagMismatch` never occurs).
    #[test]
    fn recipient_scan_has_no_view_tag_and_no_early_return() {
        let sender_target = derive_pq_wallet_keys_from_solflare_signature(&[0x12; 64], 0);
        let unrelated_scanner = derive_pq_wallet_keys_from_solflare_signature(&[0x34; 64], 0);
        let (note, ctx) = sample_note_and_context(*sender_target.owner_key_bytes(), 100);

        // Across 256 distinct unrelated recipient ciphertexts, every payload has byte 15 == 0
        // and EVERY scan reaches full AEAD rejection (0 early returns).
        for i in 0u32..256 {
            let mut eseed = [0u8; 64];
            eseed[..4].copy_from_slice(&i.to_le_bytes());
            eseed[32..36].copy_from_slice(&(!i).to_le_bytes());
            let payload = encrypt_recipient_note_with_seed(
                sender_target.address().xwing_public_key(),
                &ctx,
                &note,
                &eseed,
            )
            .unwrap();
            assert_eq!(payload[ENVELOPE_RESERVED_OFFSET], 0);
            assert_eq!(payload[ENVELOPE_VIEW_TAG_OFFSET], 0);
            match scan_recipient_note_with_outcome(
                unrelated_scanner.xwing_decapsulation_key(),
                &ctx,
                &payload,
            )
            .unwrap()
            {
                ScanOutcome::ViewTagMatchedAeadRejected => {}
                ScanOutcome::ViewTagMismatch => {
                    panic!("recipient scan must not early-return on view tag (trial {i})")
                }
                ScanOutcome::RecoveredView(_) => panic!("unrelated key recovered note!"),
            }
        }
    }

    /// Verify change-note 1-byte view-tag false positives occur at ~1/256 on unrelated
    /// notes and are ALWAYS caught by AEAD authentication (zero false recoveries).
    #[test]
    fn change_view_tag_false_positives_are_caught_by_aead() {
        let sender_target = derive_pq_wallet_keys_from_solflare_signature(&[0x12; 64], 0);
        let unrelated_scanner = derive_pq_wallet_keys_from_solflare_signature(&[0x34; 64], 0);
        let (note, ctx) = sample_note_and_context(*sender_target.owner_key_bytes(), 100);

        // Symmetric change envelope keeps the 1-byte view tag: scan 2,048 unrelated ciphertexts.
        let mut chg_tag_mismatch = 0usize;
        let mut chg_false_positives = 0usize;
        for i in 0u32..2048 {
            let mut salt24 = [0u8; 24];
            salt24[..4].copy_from_slice(&i.to_le_bytes());
            let payload = encrypt_change_note_with_salt(
                sender_target.change_note_key(),
                &ctx,
                &note,
                &salt24,
            )
            .unwrap();
            match scan_change_note_with_outcome(
                unrelated_scanner.change_note_key(),
                &ctx,
                &payload,
            )
            .unwrap()
            {
                ScanOutcome::ViewTagMismatch => chg_tag_mismatch += 1,
                ScanOutcome::ViewTagMatchedAeadRejected => chg_false_positives += 1,
                ScanOutcome::RecoveredView(_) => panic!("unrelated change key recovered note!"),
            }
        }
        assert!(chg_false_positives >= 1, "expected at least one 1/256 change view-tag false positive in 2048 trials");
        assert!(chg_false_positives <= 30, "unexpectedly high change false-positive count: {chg_false_positives}");
        assert_eq!(chg_tag_mismatch + chg_false_positives, 2048);
    }

    #[test]
    fn determinism_and_freshness_checks() {
        let bob = derive_pq_wallet_keys_from_solflare_signature(&[0x5e; 64], 0);
        let (note, ctx) = sample_note_and_context(*bob.owner_key_bytes(), 5);

        // Deterministic variants produce identical bytes for identical seeds/salts.
        let eseed = [0xab; 64];
        let r1 = encrypt_recipient_note_with_seed(bob.address().xwing_public_key(), &ctx, &note, &eseed).unwrap();
        let r2 = encrypt_recipient_note_with_seed(bob.address().xwing_public_key(), &ctx, &note, &eseed).unwrap();
        assert_eq!(r1, r2);

        let salt24 = [0xcd; 24];
        let c1 = encrypt_change_note_with_salt(bob.change_note_key(), &ctx, &note, &salt24).unwrap();
        let c2 = encrypt_change_note_with_salt(bob.change_note_key(), &ctx, &note, &salt24).unwrap();
        assert_eq!(c1, c2);

        // Randomized variants produce distinct ciphertexts across calls (IND-CPA).
        let rand_r1 = encrypt_recipient_note(bob.address().xwing_public_key(), &ctx, &note).unwrap();
        let rand_r2 = encrypt_recipient_note(bob.address().xwing_public_key(), &ctx, &note).unwrap();
        assert_ne!(rand_r1, rand_r2);

        let rand_c1 = encrypt_change_note(bob.change_note_key(), &ctx, &note).unwrap();
        let rand_c2 = encrypt_change_note(bob.change_note_key(), &ctx, &note).unwrap();
        assert_ne!(rand_c1, rand_c2);
    }

    #[test]
    fn size_table_and_4096_byte_budget() {
        assert_eq!(NOTE_ENVELOPE_HEADER_BYTES, 16);
        assert_eq!(XWING_CIPHERTEXT_BYTES, 1120);
        assert_eq!(NOTE_PLAINTEXT_BYTES, 80);
        assert_eq!(NOTE_AEAD_TAG_BYTES, 16);
        assert_eq!(NOTE_AEAD_CIPHERTEXT_BYTES, 96);
        assert_eq!(RECIPIENT_ENVELOPE_BYTES, 1232);
        assert_eq!(CHANGE_NOTE_SALT_BYTES, 24);
        assert_eq!(CHANGE_ENVELOPE_BYTES, 136);
        assert_eq!(ASC8_V2_HEADER_BYTES, 208);
        assert_eq!(ASC8_V2_TRANSFER_CARRIER_BYTES, 1576);
        assert_eq!(ASC8_V2_WITHDRAWAL_CARRIER_BYTES, 344);
        // Matches PQ-NOTES-DESIGN.md §2 measured worst-case SPL wire overhead:
        // v1 transfer (496 B carrier) = 1,714 B wire -> non-carrier overhead = 1,218 B.
        // v2 transfer (1,576 B carrier) = 1,218 + 1,576 = 2,794 B (1,302 B below 4,096 B).
        let v1_transfer_wire = 1714usize;
        let v1_carrier = 496usize;
        let v2_transfer_wire = v1_transfer_wire - v1_carrier + ASC8_V2_TRANSFER_CARRIER_BYTES;
        assert_eq!(v2_transfer_wire, 2794);
        assert!(v2_transfer_wire < SIMD_0385_TX_WIRE_LIMIT_BYTES);
        assert_eq!(SIMD_0385_TX_WIRE_LIMIT_BYTES - v2_transfer_wire, 1302);

        // v1 withdrawal (496 B carrier) = 1,747 B wire -> non-carrier overhead = 1,251 B.
        // v2 withdrawal (344 B carrier) = 1,251 + 344 = 1,595 B (2,501 B below 4,096 B).
        let v1_withdrawal_wire = 1747usize;
        let v2_withdrawal_wire = v1_withdrawal_wire - v1_carrier + ASC8_V2_WITHDRAWAL_CARRIER_BYTES;
        assert_eq!(v2_withdrawal_wire, 1595);
        assert_eq!(SIMD_0385_TX_WIRE_LIMIT_BYTES - v2_withdrawal_wire, 2501);
    }
}
