//! Width-24 post-quantum note envelopes, `ASC8` v2 delivery carrier, and
//! authenticated OPFS cache encryption for Aspis V2.
//!
//! - Recipient envelope (`RECIPIENT_ENVELOPE_24_BYTES = 1,248` B):
//!   16 B `ASNE` v2 header (NO view tag; byte 15 is reserved zero and scanning always
//!   performs full X-Wing decapsulation + AEAD) + 1,120 B X-Wing KEM ciphertext +
//!   112 B ChaCha20-Poly1305 ciphertext (96 B `ASPN` v2 width-24 plaintext + 16 B tag).
//! - Symmetric change / self-deposit envelope (`CHANGE_ENVELOPE_24_BYTES = 152` B):
//!   16 B `ASNE` v2 header (1-byte `view_tag` at byte 15) + 24 B CSPRNG salt +
//!   112 B ChaCha20-Poly1305 ciphertext. Fits inside `AS2D` payload limit (`152 <= 512` B).
//! - `ASC8` v2 carrier:
//!   208 B header (`magic = "ASC8"`, `version = 2`, `kind = 1|2`, `scheme_id = 0x03`,
//!   `presence_mask`, request/proof binding) + ciphertexts:
//!   - Private transfer: `208 + 1,248 + 152 = 1,608` B (within `[320, 2700]` B)
//!   - Withdrawal: `208 + 152 = 360` B (within `[320, 2700]` B)
//!   - `delivery_digest = SHA-256("aspis-delivery-digest-v1" || carrier[208..])`,
//!     matching `programs/aspis-pool/src/pair_forest.rs:2665` identically.

use crate::note_format_v2::{HostDigest24, NoteOpening24, DIGEST24_BYTES};
use aspis_core::digest::Digest32;
use aspis_pq_notes::{
    ChangeNoteKey, XWingCiphertext, XWingDecapsulationKey, XWingPublicKey, XWING_CIPHERTEXT_BYTES,
    XWING_HPKE_KEM_ID,
};
use aspis_statement::pool_v1::{
    POOL_V1_DELIVERY_CARRIER_KIND_OFFSET, POOL_V1_DELIVERY_CARRIER_MAGIC,
    POOL_V1_DELIVERY_DIGEST_DOMAIN, POOL_V1_FORMAT_BINDING, POOL_V1_LEAF_CAPACITY,
    POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET, POOL_V2_DELIVERY_CARRIER_VERSION,
    POOL_V2_DELIVERY_RANGE_START,
};
use chacha20poly1305::{
    aead::{AeadInOut as _, KeyInit as _},
    ChaCha20Poly1305, Key, Nonce, Tag,
};
use hkdf::Hkdf;
use sha2::{Digest as _, Sha256};
use subtle::ConstantTimeEq;
use zeroize::{Zeroize, Zeroizing};

pub const NOTE_ENVELOPE_24_MAGIC: [u8; 4] = *b"ASNE";
pub const NOTE_ENVELOPE_24_VERSION: u8 = 2;
pub const ENVELOPE_KIND_RECIPIENT_24: u8 = 0x01;
pub const ENVELOPE_KIND_CHANGE_24: u8 = 0x02;

pub const SYMMETRIC_KEM_ID_NONE: u16 = 0x0000;
pub const HKDF_SHA256_KDF_ID: u16 = 0x0001;
pub const CHACHA20_POLY1305_AEAD_ID: u16 = 0x0003;

pub const NOTE_ENVELOPE_HEADER_BYTES: usize = 16;
pub const NOTE_PLAINTEXT_24_BYTES: usize = 96; // 8 hdr + 40 owner + 4 value + 4 asset + 40 salt
pub const NOTE_AEAD_TAG_BYTES: usize = 16;
pub const NOTE_AEAD_CIPHERTEXT_24_BYTES: usize = NOTE_PLAINTEXT_24_BYTES + NOTE_AEAD_TAG_BYTES; // 112
pub const CHANGE_NOTE_SALT_BYTES: usize = 24;

pub const RECIPIENT_ENVELOPE_24_BYTES: usize =
    NOTE_ENVELOPE_HEADER_BYTES + XWING_CIPHERTEXT_BYTES + NOTE_AEAD_CIPHERTEXT_24_BYTES; // 1248
pub const CHANGE_ENVELOPE_24_BYTES: usize =
    NOTE_ENVELOPE_HEADER_BYTES + CHANGE_NOTE_SALT_BYTES + NOTE_AEAD_CIPHERTEXT_24_BYTES; // 152

pub const ASC8_V2_HEADER_BYTES: usize = POOL_V2_DELIVERY_RANGE_START; // 208
pub const ASC8_V2_SCHEME_W24_XWING: u8 = 0x03;
pub const ASC8_V2_TRANSFER_CARRIER_24_BYTES: usize =
    ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES + CHANGE_ENVELOPE_24_BYTES; // 1608
pub const ASC8_V2_WITHDRAWAL_CARRIER_24_BYTES: usize =
    ASC8_V2_HEADER_BYTES + CHANGE_ENVELOPE_24_BYTES; // 360

pub const NOTE_PLAINTEXT_MAGIC: [u8; 4] = *b"ASPN";
pub const NOTE_PLAINTEXT_VERSION_24: u8 = 2;
pub const NOTE_DIGEST_VER_24: u8 = 24;

pub const NOTE_CONTEXT_MAGIC: [u8; 4] = *b"ASNC";
pub const NOTE_CONTEXT_VERSION_24: u8 = 2;
pub const NOTE_CONTEXT_24_BYTES: usize = 152; // 8 hdr + 32 fmt + 32 pool + 32 dom + 8 idx + 40 cm

const RECIPIENT_KDF_SALT_DOMAIN: &[u8] = b"aspis:pq-notes:v2:w24:recipient-kdf-salt";
const RECIPIENT_AEAD_INFO: &[u8] = b"aspis:pq-notes:v2:w24:recipient:aead-key-nonce";
const CHANGE_KDF_SALT_DOMAIN: &[u8] = b"aspis:pq-notes:v2:w24:change-kdf-salt";
const CHANGE_VIEW_TAG_INFO: &[u8] = b"aspis:pq-notes:v2:w24:change:view-tag";
const CHANGE_AEAD_INFO: &[u8] = b"aspis:pq-notes:v2:w24:change:aead-key-nonce";
const CARRIER_BINDING_DOMAIN: &[u8] = b"aspis:v2:w24:carrier-binding";

const OPFS_CACHE_MAGIC: &[u8; 4] = b"ASOP";
const OPFS_CACHE_VERSION: u8 = 1;
const OPFS_KDF_SALT_DOMAIN: &[u8] = b"aspis:v2:opfs-cache:kdf-salt:v1";
const OPFS_AEAD_INFO: &[u8] = b"aspis:v2:opfs-cache:aead-key:v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Envelope24Error {
    InvalidContext,
    InvalidPlaintext,
    WrongLength,
    WrongHeader,
    CommitmentMismatch,
    EntropyFailed,
    EncapsulationFailed,
    AeadFailed,
    InvalidCarrier,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoteContext24 {
    pub pool: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub leaf_index: u64,
    pub note_commitment: [u8; DIGEST24_BYTES],
}

impl NoteContext24 {
    pub fn new(
        pool: [u8; 32],
        deployment_domain: [u8; 32],
        leaf_index: u64,
        note_commitment: [u8; DIGEST24_BYTES],
    ) -> Result<Self, Envelope24Error> {
        if leaf_index >= POOL_V1_LEAF_CAPACITY {
            return Err(Envelope24Error::InvalidContext);
        }
        Ok(Self {
            pool,
            deployment_domain,
            leaf_index,
            note_commitment,
        })
    }

    pub fn encode(&self) -> [u8; NOTE_CONTEXT_24_BYTES] {
        let mut out = [0u8; NOTE_CONTEXT_24_BYTES];
        out[0..4].copy_from_slice(&NOTE_CONTEXT_MAGIC);
        out[4] = NOTE_CONTEXT_VERSION_24;
        out[5] = NOTE_DIGEST_VER_24;
        out[6..8].copy_from_slice(&[0u8; 2]);
        out[8..40].copy_from_slice(&POOL_V1_FORMAT_BINDING);
        out[40..72].copy_from_slice(&self.pool);
        out[72..104].copy_from_slice(&self.deployment_domain);
        out[104..112].copy_from_slice(&self.leaf_index.to_le_bytes());
        out[112..152].copy_from_slice(&self.note_commitment);
        out
    }
}

fn encode_plaintext(opening: &NoteOpening24) -> Zeroizing<[u8; NOTE_PLAINTEXT_24_BYTES]> {
    let mut pt = Zeroizing::new([0u8; NOTE_PLAINTEXT_24_BYTES]);
    pt[0..4].copy_from_slice(&NOTE_PLAINTEXT_MAGIC);
    pt[4] = NOTE_PLAINTEXT_VERSION_24;
    pt[5] = NOTE_DIGEST_VER_24;
    pt[6..8].copy_from_slice(&[0u8; 2]);
    pt[8..48].copy_from_slice(opening.owner_key_bytes());
    pt[48..52].copy_from_slice(&opening.value().to_le_bytes());
    pt[52..56].copy_from_slice(&opening.asset_id().to_le_bytes());
    pt[56..96].copy_from_slice(opening.salt_bytes());
    pt
}

fn decode_plaintext(pt: &[u8; NOTE_PLAINTEXT_24_BYTES]) -> Result<NoteOpening24, Envelope24Error> {
    if pt[0..4] != NOTE_PLAINTEXT_MAGIC
        || pt[4] != NOTE_PLAINTEXT_VERSION_24
        || pt[5] != NOTE_DIGEST_VER_24
        || pt[6..8] != [0u8; 2]
    {
        return Err(Envelope24Error::InvalidPlaintext);
    }
    let mut owner_key: [u8; DIGEST24_BYTES] = pt[8..48].try_into().unwrap();
    let value = u32::from_le_bytes(pt[48..52].try_into().unwrap());
    let asset_id = u32::from_le_bytes(pt[52..56].try_into().unwrap());
    let mut salt: [u8; DIGEST24_BYTES] = pt[56..96].try_into().unwrap();
    let res = NoteOpening24::new(owner_key, value, asset_id, salt)
        .map_err(|_| Envelope24Error::InvalidPlaintext);
    owner_key.zeroize();
    salt.zeroize();
    res
}

fn build_aad(
    header: &[u8; NOTE_ENVELOPE_HEADER_BYTES],
    extra: &[u8],
    ctx_bytes: &[u8; NOTE_CONTEXT_24_BYTES],
) -> Vec<u8> {
    let mut aad = Vec::with_capacity(header.len() + extra.len() + ctx_bytes.len());
    aad.extend_from_slice(header);
    aad.extend_from_slice(extra);
    aad.extend_from_slice(ctx_bytes);
    aad
}

fn recipient_kdf_salt(
    ctx_bytes: &[u8; NOTE_CONTEXT_24_BYTES],
    ct: &[u8; XWING_CIPHERTEXT_BYTES],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(RECIPIENT_KDF_SALT_DOMAIN);
    h.update(ctx_bytes);
    h.update(ct);
    h.finalize().into()
}

fn change_kdf_salt(
    ctx_bytes: &[u8; NOTE_CONTEXT_24_BYTES],
    salt24: &[u8; CHANGE_NOTE_SALT_BYTES],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(CHANGE_KDF_SALT_DOMAIN);
    h.update(ctx_bytes);
    h.update(salt24);
    h.finalize().into()
}

fn aead_seal(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    pt: &[u8; NOTE_PLAINTEXT_24_BYTES],
) -> Result<[u8; NOTE_AEAD_CIPHERTEXT_24_BYTES], Envelope24Error> {
    let cipher = ChaCha20Poly1305::new(Key::from_slice(key));
    let mut buf = Zeroizing::new(*pt);
    let tag = cipher
        .encrypt_inout_detached(Nonce::from_slice(nonce), aad, (&mut buf[..]).into())
        .map_err(|_| Envelope24Error::AeadFailed)?;
    let mut out = [0u8; NOTE_AEAD_CIPHERTEXT_24_BYTES];
    out[..NOTE_PLAINTEXT_24_BYTES].copy_from_slice(&*buf);
    out[NOTE_PLAINTEXT_24_BYTES..].copy_from_slice(tag.as_slice());
    Ok(out)
}

fn aead_open(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ct_and_tag: &[u8],
) -> Result<Zeroizing<[u8; NOTE_PLAINTEXT_24_BYTES]>, Envelope24Error> {
    if ct_and_tag.len() != NOTE_AEAD_CIPHERTEXT_24_BYTES {
        return Err(Envelope24Error::WrongLength);
    }
    let cipher = ChaCha20Poly1305::new(Key::from_slice(key));
    let mut buf = Zeroizing::new([0u8; NOTE_PLAINTEXT_24_BYTES]);
    buf.copy_from_slice(&ct_and_tag[..NOTE_PLAINTEXT_24_BYTES]);
    let tag = Tag::from_slice(&ct_and_tag[NOTE_PLAINTEXT_24_BYTES..]);
    cipher
        .decrypt_inout_detached(Nonce::from_slice(nonce), aad, (&mut buf[..]).into(), tag)
        .map_err(|_| Envelope24Error::AeadFailed)?;
    Ok(buf)
}

/// Encrypt a width-24 recipient note using X-Wing + HKDF-SHA256 + ChaCha20-Poly1305 (`1,248` B, NO view tag).
pub fn encrypt_recipient_note_24(
    opening: &NoteOpening24,
    ctx: &NoteContext24,
    recipient_pk: &XWingPublicKey,
) -> Result<[u8; RECIPIENT_ENVELOPE_24_BYTES], Envelope24Error> {
    if opening.commitment_bytes() != ctx.note_commitment {
        return Err(Envelope24Error::CommitmentMismatch);
    }
    let (ss, xwing_ct) = recipient_pk
        .encapsulate()
        .map_err(|_| Envelope24Error::EncapsulationFailed)?;
    let ctx_bytes = ctx.encode();
    let kdf_salt = recipient_kdf_salt(&ctx_bytes, xwing_ct.as_bytes());
    let hk = Hkdf::<Sha256>::new(Some(&kdf_salt), ss.as_bytes());
    let mut km = Zeroizing::new([0u8; 44]);
    hk.expand(RECIPIENT_AEAD_INFO, &mut *km)
        .map_err(|_| Envelope24Error::AeadFailed)?;
    let key = Zeroizing::new(<[u8; 32]>::try_from(&km[0..32]).unwrap());
    let nonce = Zeroizing::new(<[u8; 12]>::try_from(&km[32..44]).unwrap());

    let mut header = [0u8; NOTE_ENVELOPE_HEADER_BYTES];
    header[0..4].copy_from_slice(&NOTE_ENVELOPE_24_MAGIC);
    header[4] = NOTE_ENVELOPE_24_VERSION;
    header[5] = ENVELOPE_KIND_RECIPIENT_24;
    header[6..8].copy_from_slice(&XWING_HPKE_KEM_ID.to_be_bytes());
    header[8..10].copy_from_slice(&HKDF_SHA256_KDF_ID.to_be_bytes());
    header[10..12].copy_from_slice(&CHACHA20_POLY1305_AEAD_ID.to_be_bytes());
    header[12..14].copy_from_slice(&(NOTE_AEAD_CIPHERTEXT_24_BYTES as u16).to_be_bytes());
    header[14..16].copy_from_slice(&[0u8; 2]); // NO view tag

    let aad = build_aad(&header, xwing_ct.as_bytes(), &ctx_bytes);
    let pt = encode_plaintext(opening);
    let aead_ct = aead_seal(&key, &nonce, &aad, &pt)?;

    let mut env = [0u8; RECIPIENT_ENVELOPE_24_BYTES];
    env[0..16].copy_from_slice(&header);
    env[16..16 + XWING_CIPHERTEXT_BYTES].copy_from_slice(xwing_ct.as_bytes());
    env[16 + XWING_CIPHERTEXT_BYTES..].copy_from_slice(&aead_ct);
    Ok(env)
}

/// Encrypt a width-24 change or self-deposit note symmetrically (`152` B, 1-byte `view_tag`).
pub fn encrypt_change_note_24(
    opening: &NoteOpening24,
    ctx: &NoteContext24,
    change_key: &ChangeNoteKey,
) -> Result<[u8; CHANGE_ENVELOPE_24_BYTES], Envelope24Error> {
    let mut salt24 = [0u8; CHANGE_NOTE_SALT_BYTES];
    getrandom::fill(&mut salt24).map_err(|_| Envelope24Error::EntropyFailed)?;
    encrypt_change_note_24_with_salt(opening, ctx, change_key, &salt24)
}

/// As [`encrypt_change_note_24`] with the 24-byte KDF salt chosen by the caller. The salt is
/// public, authenticated, and carries no structure the format requires, so a wallet may fill it
/// with pseudorandom bytes it can later recognise (`history_v2`). Length and layout are unchanged.
pub fn encrypt_change_note_24_with_salt(
    opening: &NoteOpening24,
    ctx: &NoteContext24,
    change_key: &ChangeNoteKey,
    salt24: &[u8; CHANGE_NOTE_SALT_BYTES],
) -> Result<[u8; CHANGE_ENVELOPE_24_BYTES], Envelope24Error> {
    if opening.commitment_bytes() != ctx.note_commitment {
        return Err(Envelope24Error::CommitmentMismatch);
    }
    let salt24 = *salt24;
    let ctx_bytes = ctx.encode();
    let kdf_salt = change_kdf_salt(&ctx_bytes, &salt24);
    let hk = Hkdf::<Sha256>::new(Some(&kdf_salt), change_key.as_bytes());

    let mut view_tag = [0u8; 1];
    hk.expand(CHANGE_VIEW_TAG_INFO, &mut view_tag)
        .map_err(|_| Envelope24Error::AeadFailed)?;
    let mut km = Zeroizing::new([0u8; 44]);
    hk.expand(CHANGE_AEAD_INFO, &mut *km)
        .map_err(|_| Envelope24Error::AeadFailed)?;
    let key = Zeroizing::new(<[u8; 32]>::try_from(&km[0..32]).unwrap());
    let nonce = Zeroizing::new(<[u8; 12]>::try_from(&km[32..44]).unwrap());

    let mut header = [0u8; NOTE_ENVELOPE_HEADER_BYTES];
    header[0..4].copy_from_slice(&NOTE_ENVELOPE_24_MAGIC);
    header[4] = NOTE_ENVELOPE_24_VERSION;
    header[5] = ENVELOPE_KIND_CHANGE_24;
    header[6..8].copy_from_slice(&SYMMETRIC_KEM_ID_NONE.to_be_bytes());
    header[8..10].copy_from_slice(&HKDF_SHA256_KDF_ID.to_be_bytes());
    header[10..12].copy_from_slice(&CHACHA20_POLY1305_AEAD_ID.to_be_bytes());
    header[12..14].copy_from_slice(&(NOTE_AEAD_CIPHERTEXT_24_BYTES as u16).to_be_bytes());
    header[14] = 0;
    header[15] = view_tag[0];

    let aad = build_aad(&header, &salt24, &ctx_bytes);
    let pt = encode_plaintext(opening);
    let aead_ct = aead_seal(&key, &nonce, &aad, &pt)?;

    let mut env = [0u8; CHANGE_ENVELOPE_24_BYTES];
    env[0..16].copy_from_slice(&header);
    env[16..16 + CHANGE_NOTE_SALT_BYTES].copy_from_slice(&salt24);
    env[16 + CHANGE_NOTE_SALT_BYTES..].copy_from_slice(&aead_ct);
    Ok(env)
}

pub fn validate_recipient_envelope_24(env: &[u8]) -> Result<(), Envelope24Error> {
    if env.len() != RECIPIENT_ENVELOPE_24_BYTES {
        return Err(Envelope24Error::WrongLength);
    }
    if env[0..4] != NOTE_ENVELOPE_24_MAGIC
        || env[4] != NOTE_ENVELOPE_24_VERSION
        || env[5] != ENVELOPE_KIND_RECIPIENT_24
        || u16::from_be_bytes([env[6], env[7]]) != XWING_HPKE_KEM_ID
        || u16::from_be_bytes([env[8], env[9]]) != HKDF_SHA256_KDF_ID
        || u16::from_be_bytes([env[10], env[11]]) != CHACHA20_POLY1305_AEAD_ID
        || u16::from_be_bytes([env[12], env[13]]) != NOTE_AEAD_CIPHERTEXT_24_BYTES as u16
        || env[14..16] != [0u8; 2]
    {
        return Err(Envelope24Error::WrongHeader);
    }
    Ok(())
}

pub fn validate_change_envelope_24(env: &[u8]) -> Result<(), Envelope24Error> {
    if env.len() != CHANGE_ENVELOPE_24_BYTES {
        return Err(Envelope24Error::WrongLength);
    }
    if env[0..4] != NOTE_ENVELOPE_24_MAGIC
        || env[4] != NOTE_ENVELOPE_24_VERSION
        || env[5] != ENVELOPE_KIND_CHANGE_24
        || u16::from_be_bytes([env[6], env[7]]) != SYMMETRIC_KEM_ID_NONE
        || u16::from_be_bytes([env[8], env[9]]) != HKDF_SHA256_KDF_ID
        || u16::from_be_bytes([env[10], env[11]]) != CHACHA20_POLY1305_AEAD_ID
        || u16::from_be_bytes([env[12], env[13]]) != NOTE_AEAD_CIPHERTEXT_24_BYTES as u16
        || env[14] != 0
    {
        return Err(Envelope24Error::WrongHeader);
    }
    Ok(())
}

/// Try to decrypt a recipient (`1,248` B) or symmetric change/deposit (`152` B) width-24 envelope.
/// Returns `Ok(Some(opening))` if decrypted and verified against `ctx.note_commitment`,
/// `Ok(None)` if not addressed to these keys, or `Err` on malformed envelope/commitment mismatch.
/// Callers scanning untrusted on-chain history must skip and record `Err` outcomes rather than
/// aborting the scan (`scan_note_24_resilient`).
pub fn scan_note_24(
    xwing_sk: Option<&XWingDecapsulationKey>,
    change_key: Option<&ChangeNoteKey>,
    ctx: &NoteContext24,
    payload: &[u8],
) -> Result<Option<NoteOpening24>, Envelope24Error> {
    if payload.is_empty() {
        return Ok(None);
    }
    if payload.len() == RECIPIENT_ENVELOPE_24_BYTES && payload[5] == ENVELOPE_KIND_RECIPIENT_24 {
        validate_recipient_envelope_24(payload)?;
        let Some(sk) = xwing_sk else {
            return Ok(None);
        };
        let header: [u8; 16] = payload[0..16].try_into().unwrap();
        let xwing_ct_bytes: [u8; XWING_CIPHERTEXT_BYTES] =
            payload[16..16 + XWING_CIPHERTEXT_BYTES].try_into().unwrap();
        let xwing_ct = XWingCiphertext::from_bytes(xwing_ct_bytes);
        let ss = sk.decapsulate(&xwing_ct);
        let ctx_bytes = ctx.encode();
        let kdf_salt = recipient_kdf_salt(&ctx_bytes, &xwing_ct_bytes);
        let hk = Hkdf::<Sha256>::new(Some(&kdf_salt), ss.as_bytes());
        let mut km = Zeroizing::new([0u8; 44]);
        hk.expand(RECIPIENT_AEAD_INFO, &mut *km)
            .map_err(|_| Envelope24Error::AeadFailed)?;
        let key = Zeroizing::new(<[u8; 32]>::try_from(&km[0..32]).unwrap());
        let nonce = Zeroizing::new(<[u8; 12]>::try_from(&km[32..44]).unwrap());
        let aad = build_aad(&header, &xwing_ct_bytes, &ctx_bytes);
        let opened = aead_open(&key, &nonce, &aad, &payload[16 + XWING_CIPHERTEXT_BYTES..]);
        let pt = match opened {
            Ok(v) => v,
            Err(_) => return Ok(None),
        };
        let opening = decode_plaintext(&pt)?;
        if opening.commitment_bytes() != ctx.note_commitment {
            return Err(Envelope24Error::CommitmentMismatch);
        }
        return Ok(Some(opening));
    }

    if payload.len() == CHANGE_ENVELOPE_24_BYTES && payload[5] == ENVELOPE_KIND_CHANGE_24 {
        validate_change_envelope_24(payload)?;
        let Some(ck) = change_key else {
            return Ok(None);
        };
        let header: [u8; 16] = payload[0..16].try_into().unwrap();
        let salt24: [u8; CHANGE_NOTE_SALT_BYTES] =
            payload[16..16 + CHANGE_NOTE_SALT_BYTES].try_into().unwrap();
        let ctx_bytes = ctx.encode();
        let kdf_salt = change_kdf_salt(&ctx_bytes, &salt24);
        let hk = Hkdf::<Sha256>::new(Some(&kdf_salt), ck.as_bytes());
        let mut expected_tag = [0u8; 1];
        hk.expand(CHANGE_VIEW_TAG_INFO, &mut expected_tag)
            .map_err(|_| Envelope24Error::AeadFailed)?;
        if !bool::from(expected_tag[0].ct_eq(&header[15])) {
            return Ok(None);
        }
        let mut km = Zeroizing::new([0u8; 44]);
        hk.expand(CHANGE_AEAD_INFO, &mut *km)
            .map_err(|_| Envelope24Error::AeadFailed)?;
        let key = Zeroizing::new(<[u8; 32]>::try_from(&km[0..32]).unwrap());
        let nonce = Zeroizing::new(<[u8; 12]>::try_from(&km[32..44]).unwrap());
        let aad = build_aad(&header, &salt24, &ctx_bytes);
        let opened = aead_open(&key, &nonce, &aad, &payload[16 + CHANGE_NOTE_SALT_BYTES..]);
        let pt = match opened {
            Ok(v) => v,
            Err(_) => return Ok(None),
        };
        let opening = decode_plaintext(&pt)?;
        if opening.commitment_bytes() != ctx.note_commitment {
            return Err(Envelope24Error::CommitmentMismatch);
        }
        return Ok(Some(opening));
    }

    Err(Envelope24Error::WrongHeader)
}

/// Outcome of scanning one untrusted on-chain payload without aborting the balance scan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScanPayloadOutcome24 {
    Recovered(NoteOpening24),
    NotForKeys,
    SkippedMalformed(Envelope24Error),
}

/// Resilient wrapper over [`scan_note_24`] for untrusted on-chain history scanning (Defect D2).
/// Malformed headers, invalid plaintexts, wrong lengths, and commitment mismatches are
/// returned as [`ScanPayloadOutcome24::SkippedMalformed`] so a single adversarial deposit or
/// carrier can never abort balance scanning for any wallet.
pub fn scan_note_24_resilient(
    xwing_sk: Option<&XWingDecapsulationKey>,
    change_key: Option<&ChangeNoteKey>,
    ctx: &NoteContext24,
    payload: &[u8],
) -> ScanPayloadOutcome24 {
    match scan_note_24(xwing_sk, change_key, ctx, payload) {
        Ok(Some(opening)) => ScanPayloadOutcome24::Recovered(opening),
        Ok(None) => ScanPayloadOutcome24::NotForKeys,
        Err(e) => ScanPayloadOutcome24::SkippedMalformed(e),
    }
}

/// Encrypt sensitive OPFS ledger cache entries under a domain-separated key derived from
/// `change_key` (which itself is held only in RAM and never written to OPFS).
/// Wire format: `b"ASOP" (4) || version=1 (1) || nonce (12) || ciphertext || tag (16)`.
pub fn opfs_seal_bytes(
    change_key: &ChangeNoteKey,
    storage_key: &str,
    plaintext: &[u8],
) -> Result<Vec<u8>, Envelope24Error> {
    let mut nonce_bytes = [0u8; 12];
    getrandom::fill(&mut nonce_bytes).map_err(|_| Envelope24Error::EntropyFailed)?;
    let mut salt_h = Sha256::new();
    salt_h.update(OPFS_KDF_SALT_DOMAIN);
    salt_h.update(&nonce_bytes);
    let kdf_salt: [u8; 32] = salt_h.finalize().into();
    let hk = Hkdf::<Sha256>::new(Some(&kdf_salt), change_key.as_bytes());
    let mut aead_key = Zeroizing::new([0u8; 32]);
    hk.expand(OPFS_AEAD_INFO, &mut *aead_key)
        .map_err(|_| Envelope24Error::AeadFailed)?;
    let cipher = ChaCha20Poly1305::new(Key::from_slice(&*aead_key));
    let mut buf = Zeroizing::new(plaintext.to_vec());
    let tag = cipher
        .encrypt_inout_detached(
            Nonce::from_slice(&nonce_bytes),
            storage_key.as_bytes(),
            buf.as_mut_slice().into(),
        )
        .map_err(|_| Envelope24Error::AeadFailed)?;
    let mut out = Vec::with_capacity(4 + 1 + 12 + buf.len() + NOTE_AEAD_TAG_BYTES);
    out.extend_from_slice(OPFS_CACHE_MAGIC);
    out.push(OPFS_CACHE_VERSION);
    out.extend_from_slice(&nonce_bytes);
    out.extend_from_slice(&buf);
    out.extend_from_slice(tag.as_slice());
    Ok(out)
}

/// Decrypt an OPFS ledger cache entry encrypted by [`opfs_seal_bytes`].
pub fn opfs_open_bytes(
    change_key: &ChangeNoteKey,
    storage_key: &str,
    ciphertext: &[u8],
) -> Result<Vec<u8>, Envelope24Error> {
    if ciphertext.len() < 4 + 1 + 12 + NOTE_AEAD_TAG_BYTES
        || &ciphertext[0..4] != OPFS_CACHE_MAGIC
        || ciphertext[4] != OPFS_CACHE_VERSION
    {
        return Err(Envelope24Error::WrongHeader);
    }
    let nonce_bytes: [u8; 12] = ciphertext[5..17].try_into().unwrap();
    let ct_end = ciphertext.len() - NOTE_AEAD_TAG_BYTES;
    let mut salt_h = Sha256::new();
    salt_h.update(OPFS_KDF_SALT_DOMAIN);
    salt_h.update(&nonce_bytes);
    let kdf_salt: [u8; 32] = salt_h.finalize().into();
    let hk = Hkdf::<Sha256>::new(Some(&kdf_salt), change_key.as_bytes());
    let mut aead_key = Zeroizing::new([0u8; 32]);
    hk.expand(OPFS_AEAD_INFO, &mut *aead_key)
        .map_err(|_| Envelope24Error::AeadFailed)?;
    let cipher = ChaCha20Poly1305::new(Key::from_slice(&*aead_key));
    let mut buf = ciphertext[17..ct_end].to_vec();
    let tag = Tag::from_slice(&ciphertext[ct_end..]);
    cipher
        .decrypt_inout_detached(
            Nonce::from_slice(&nonce_bytes),
            storage_key.as_bytes(),
            buf.as_mut_slice().into(),
            tag,
        )
        .map_err(|_| {
            buf.zeroize();
            Envelope24Error::AeadFailed
        })?;
    Ok(buf)
}

fn push_bytes_env(out: &mut Vec<u8>, src: &[u8]) {
    let mut i = 0usize;
    while i < src.len() {
        out.push(src[i]);
        i += 1;
    }
}

fn push_zeros_env(out: &mut Vec<u8>, count: usize) {
    let mut i = 0usize;
    while i < count {
        out.push(0u8);
        i += 1;
    }
}

/// Pure, `Digest32`-generic `delivery_digest = H("aspis-delivery-digest-v1" || ciphertexts)`,
/// matching `programs/aspis-pool/src/pair_forest.rs:2717-2721`.
pub fn delivery_digest_24_with_digest<D: Digest32>(
    recipient_ct: Option<&[u8; RECIPIENT_ENVELOPE_24_BYTES]>,
    change_ct: &[u8; CHANGE_ENVELOPE_24_BYTES],
    digest: D,
) -> [u8; 32] {
    match recipient_ct {
        Some(r) => digest.digest(&[POOL_V1_DELIVERY_DIGEST_DOMAIN, r, change_ct]),
        None => digest.digest(&[POOL_V1_DELIVERY_DIGEST_DOMAIN, change_ct]),
    }
}

/// Compute `delivery_digest = SHA-256("aspis-delivery-digest-v1" || ciphertexts)`, matching
/// `programs/aspis-pool/src/pair_forest.rs:2717-2721`.
pub fn delivery_digest_24(
    recipient_ct: Option<&[u8; RECIPIENT_ENVELOPE_24_BYTES]>,
    change_ct: &[u8; CHANGE_ENVELOPE_24_BYTES],
) -> [u8; 32] {
    delivery_digest_24_with_digest(recipient_ct, change_ct, HostDigest24)
}

/// Pure, `Digest32`-generic `ASC8` v2 delivery carrier builder for a width-24 `ASQ2` spend.
pub fn encode_carrier_24_with_digest<D: Digest32>(
    withdrawal: bool,
    request_hash: &[u8; 32],
    recipient_ct: Option<&[u8; RECIPIENT_ENVELOPE_24_BYTES]>,
    change_ct: &[u8; CHANGE_ENVELOPE_24_BYTES],
    digest: D,
) -> Result<(Vec<u8>, [u8; 32]), Envelope24Error> {
    let is_none = match recipient_ct {
        Some(_) => false,
        None => true,
    };
    if withdrawal != is_none {
        return Err(Envelope24Error::InvalidCarrier);
    }
    let total = if withdrawal {
        ASC8_V2_WITHDRAWAL_CARRIER_24_BYTES
    } else {
        ASC8_V2_TRANSFER_CARRIER_24_BYTES
    };
    let binding = digest.digest(&[CARRIER_BINDING_DOMAIN, request_hash]);
    let mut out = Vec::with_capacity(total);
    push_bytes_env(&mut out, &POOL_V1_DELIVERY_CARRIER_MAGIC);
    out.push(POOL_V2_DELIVERY_CARRIER_VERSION);
    out.push(if withdrawal { 2 } else { 1 }); // offset 5 = POOL_V1_DELIVERY_CARRIER_KIND_OFFSET
    out.push(if withdrawal { 0x02 } else { 0x03 }); // offset 6 = presence_mask
    push_zeros_env(&mut out, 5); // offsets 7..12
    out.push(ASC8_V2_SCHEME_W24_XWING); // offset 12 = POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET
    push_zeros_env(&mut out, 3); // offsets 13..16
    push_bytes_env(&mut out, &binding); // offsets 16..48
    push_zeros_env(&mut out, 160); // offsets 48..208 = ASC8_V2_HEADER_BYTES
    if let Some(r) = recipient_ct {
        push_bytes_env(&mut out, r);
    }
    push_bytes_env(&mut out, change_ct);
    let deliv = delivery_digest_24_with_digest(recipient_ct, change_ct, digest);
    Ok((out, deliv))
}

/// Build the exact `ASC8` v2 delivery carrier instruction data for a width-24 `ASQ2` spend.
pub fn encode_carrier_24(
    withdrawal: bool,
    request_hash: &[u8; 32],
    recipient_ct: Option<&[u8; RECIPIENT_ENVELOPE_24_BYTES]>,
    change_ct: &[u8; CHANGE_ENVELOPE_24_BYTES],
) -> Result<(Vec<u8>, [u8; 32]), Envelope24Error> {
    encode_carrier_24_with_digest(withdrawal, request_hash, recipient_ct, change_ct, HostDigest24)
}

/// Extract `(Option<recipient_ct>, change_ct)` and verify `delivery_digest` from an `ASC8` v2 carrier.
pub fn decode_carrier_24<'a>(
    raw: &'a [u8],
    withdrawal: bool,
    expected_digest: &[u8; 32],
) -> Result<(Option<&'a [u8]>, &'a [u8]), Envelope24Error> {
    let expected_len = if withdrawal {
        ASC8_V2_WITHDRAWAL_CARRIER_24_BYTES
    } else {
        ASC8_V2_TRANSFER_CARRIER_24_BYTES
    };
    let expected_kind = if withdrawal { 2u8 } else { 1u8 };
    if raw.len() != expected_len
        || raw[0..4] != POOL_V1_DELIVERY_CARRIER_MAGIC
        || raw[4] != POOL_V2_DELIVERY_CARRIER_VERSION
        || raw[POOL_V1_DELIVERY_CARRIER_KIND_OFFSET] != expected_kind
        || raw[POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET] != ASC8_V2_SCHEME_W24_XWING
    {
        return Err(Envelope24Error::InvalidCarrier);
    }
    let mut h = Sha256::new();
    h.update(POOL_V1_DELIVERY_DIGEST_DOMAIN);
    h.update(&raw[ASC8_V2_HEADER_BYTES..]);
    let actual: [u8; 32] = h.finalize().into();
    if &actual != expected_digest {
        return Err(Envelope24Error::InvalidCarrier);
    }
    if withdrawal {
        let chg = &raw[ASC8_V2_HEADER_BYTES..ASC8_V2_HEADER_BYTES + CHANGE_ENVELOPE_24_BYTES];
        validate_change_envelope_24(chg)?;
        Ok((None, chg))
    } else {
        let rec = &raw[ASC8_V2_HEADER_BYTES..ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES];
        let chg = &raw[ASC8_V2_HEADER_BYTES + RECIPIENT_ENVELOPE_24_BYTES..];
        validate_recipient_envelope_24(rec)?;
        validate_change_envelope_24(chg)?;
        Ok((Some(rec), chg))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::note_format_v2::{construct_deposit_note_24_at, derive_identity_key_24};
    use aspis_pq_notes::{
        derive_change_key_from_account_seed, derive_xwing_key_from_account_seed, AccountSeed,
    };

    #[test]
    fn xwing_and_change_envelope_roundtrip_and_tamper_rejection() {
        let alice_seed = AccountSeed::from_bytes([0x11; 32]);
        let bob_seed = AccountSeed::from_bytes([0x22; 32]);
        let alice_nk = derive_identity_key_24(alice_seed.as_bytes());
        let bob_nk = derive_identity_key_24(bob_seed.as_bytes());
        let bob_xwing = derive_xwing_key_from_account_seed(&bob_seed);
        let alice_xwing = derive_xwing_key_from_account_seed(&alice_seed);
        let alice_ck = derive_change_key_from_account_seed(&alice_seed);
        let bob_ck = derive_change_key_from_account_seed(&bob_seed);

        let rec_note = construct_deposit_note_24_at(&bob_nk, 600, 77, 0, 0).unwrap();
        let chg_note = construct_deposit_note_24_at(&alice_nk, 363, 77, 1, 0).unwrap();
        let rec_ctx = NoteContext24::new(
            [0x41; 32],
            [0x55; 32],
            10,
            rec_note.opening().commitment_bytes(),
        )
        .unwrap();
        let chg_ctx = NoteContext24::new(
            [0x41; 32],
            [0x55; 32],
            11,
            chg_note.opening().commitment_bytes(),
        )
        .unwrap();

        let rec_env =
            encrypt_recipient_note_24(rec_note.opening(), &rec_ctx, &bob_xwing.public_key())
                .unwrap();
        let chg_env = encrypt_change_note_24(chg_note.opening(), &chg_ctx, &alice_ck).unwrap();
        assert_eq!(rec_env.len(), 1248);
        assert_eq!(chg_env.len(), 152);
        assert_eq!(rec_env[15], 0); // no view tag on recipient envelope

        let got_rec = scan_note_24(Some(&bob_xwing), Some(&bob_ck), &rec_ctx, &rec_env)
            .unwrap()
            .unwrap();
        assert_eq!(got_rec, *rec_note.opening());
        let got_chg = scan_note_24(Some(&alice_xwing), Some(&alice_ck), &chg_ctx, &chg_env)
            .unwrap()
            .unwrap();
        assert_eq!(got_chg, *chg_note.opening());

        assert!(scan_note_24(Some(&alice_xwing), Some(&alice_ck), &rec_ctx, &rec_env)
            .unwrap()
            .is_none());
        assert!(scan_note_24(Some(&bob_xwing), Some(&bob_ck), &chg_ctx, &chg_env)
            .unwrap()
            .is_none());

        let mut tampered = rec_env;
        tampered[1200] ^= 1;
        assert!(scan_note_24(Some(&bob_xwing), None, &rec_ctx, &tampered)
            .unwrap()
            .is_none());

        let (carrier, digest) =
            encode_carrier_24(false, &[0x99; 32], Some(&rec_env), &chg_env).unwrap();
        assert_eq!(carrier.len(), 1608);
        let (d_rec, d_chg) = decode_carrier_24(&carrier, false, &digest).unwrap();
        assert_eq!(d_rec.unwrap(), &rec_env[..]);
        assert_eq!(d_chg, &chg_env[..]);
        let mut bad_digest = digest;
        bad_digest[0] ^= 1;
        assert!(decode_carrier_24(&carrier, false, &bad_digest).is_err());
    }

    /// Regression test for Defect D2: malformed 152-byte `BAD!\x02\x02` deposit payload
    /// AND commitment-mismatched X-Wing recipient payload encrypted under victim's public
    /// X-Wing key are skipped and recorded rather than aborting scanning.
    #[test]
    fn d2_malformed_and_commitment_mismatched_payloads_skipped_not_fatal() {
        let bob_seed = AccountSeed::from_bytes([0x22; 32]);
        let bob_nk = derive_identity_key_24(bob_seed.as_bytes());
        let bob_xwing = derive_xwing_key_from_account_seed(&bob_seed);
        let bob_ck = derive_change_key_from_account_seed(&bob_seed);

        let valid_note = construct_deposit_note_24_at(&bob_nk, 500, 1, 0, 0).unwrap();
        let valid_ctx = NoteContext24::new(
            [0x41; 32],
            [0x55; 32],
            0,
            valid_note.opening().commitment_bytes(),
        )
        .unwrap();

        // 1. Exact ADV-7b global DoS payload: 152 B with bad magic b"BAD!" and byte[5]=0x02.
        let mut poison = [0u8; 152];
        poison[0..4].copy_from_slice(b"BAD!");
        poison[4] = 2;
        poison[5] = ENVELOPE_KIND_CHANGE_24;
        assert_eq!(
            scan_note_24_resilient(Some(&bob_xwing), Some(&bob_ck), &valid_ctx, &poison),
            ScanPayloadOutcome24::SkippedMalformed(Envelope24Error::WrongHeader)
        );

        // 2. Targeted X-Wing recipient DoS: authentic AEAD ciphertext encrypted under victim's
        // public X-Wing key with a valid ASPN plaintext whose commitment != ctx.note_commitment!
        let other_note = construct_deposit_note_24_at(&bob_nk, 999, 1, 2, 0).unwrap();
        let (ss, xwing_ct) = bob_xwing.public_key().encapsulate().unwrap();
        let ctx_bytes = valid_ctx.encode();
        let kdf_salt = recipient_kdf_salt(&ctx_bytes, xwing_ct.as_bytes());
        let hk = Hkdf::<Sha256>::new(Some(&kdf_salt), ss.as_bytes());
        let mut km = [0u8; 44];
        hk.expand(RECIPIENT_AEAD_INFO, &mut km).unwrap();
        let key: [u8; 32] = km[0..32].try_into().unwrap();
        let nonce: [u8; 12] = km[32..44].try_into().unwrap();
        let mut header = [0u8; NOTE_ENVELOPE_HEADER_BYTES];
        header[0..4].copy_from_slice(&NOTE_ENVELOPE_24_MAGIC);
        header[4] = NOTE_ENVELOPE_24_VERSION;
        header[5] = ENVELOPE_KIND_RECIPIENT_24;
        header[6..8].copy_from_slice(&XWING_HPKE_KEM_ID.to_be_bytes());
        header[8..10].copy_from_slice(&HKDF_SHA256_KDF_ID.to_be_bytes());
        header[10..12].copy_from_slice(&CHACHA20_POLY1305_AEAD_ID.to_be_bytes());
        header[12..14].copy_from_slice(&(NOTE_AEAD_CIPHERTEXT_24_BYTES as u16).to_be_bytes());
        let aad = build_aad(&header, xwing_ct.as_bytes(), &ctx_bytes);
        let pt = encode_plaintext(other_note.opening());
        let aead_ct = aead_seal(&key, &nonce, &aad, &pt).unwrap();
        let mut mismatched_env = [0u8; RECIPIENT_ENVELOPE_24_BYTES];
        mismatched_env[0..16].copy_from_slice(&header);
        mismatched_env[16..16 + XWING_CIPHERTEXT_BYTES].copy_from_slice(xwing_ct.as_bytes());
        mismatched_env[16 + XWING_CIPHERTEXT_BYTES..].copy_from_slice(&aead_ct);

        assert_eq!(
            scan_note_24_resilient(Some(&bob_xwing), Some(&bob_ck), &valid_ctx, &mismatched_env),
            ScanPayloadOutcome24::SkippedMalformed(Envelope24Error::CommitmentMismatch)
        );

        // 3. Valid envelope in the same scan still recovers cleanly.
        let good_env =
            encrypt_recipient_note_24(valid_note.opening(), &valid_ctx, &bob_xwing.public_key())
                .unwrap();
        assert_eq!(
            scan_note_24_resilient(Some(&bob_xwing), Some(&bob_ck), &valid_ctx, &good_env),
            ScanPayloadOutcome24::Recovered(valid_note.opening().clone())
        );
    }

    /// Regression test for Defect D6: OPFS note cache encryption at rest.
    #[test]
    fn d6_opfs_seal_open_roundtrip_and_tamper_rejection() {
        let ck1 = ChangeNoteKey::from_bytes([0x11; 32]);
        let ck2 = ChangeNoteKey::from_bytes([0x22; 32]);
        let pt = br#"{"salt":"deadbeef","value":500}"#;
        let ct = opfs_seal_bytes(&ck1, "v2-run-held", pt).unwrap();
        assert!(!ct.windows(8).any(|w| w == b"deadbeef"));
        assert_eq!(opfs_open_bytes(&ck1, "v2-run-held", &ct).unwrap(), pt);
        // Wrong key, wrong storage key AAD, or flipped ciphertext byte all fail.
        assert!(opfs_open_bytes(&ck2, "v2-run-held", &ct).is_err());
        assert!(opfs_open_bytes(&ck1, "v2-run-other", &ct).is_err());
        let mut bad = ct.clone();
        let last = bad.len() - 1;
        bad[last] ^= 1;
        assert!(opfs_open_bytes(&ck1, "v2-run-held", &bad).is_err());
    }
}
