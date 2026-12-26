//! H5: Authenticated encrypted CLI note store for Aspis V2 width-24 notes.
//!
//! Modelled on V1 `crates/aspis-pool-wallet-v1/src/note_store_crypto.rs`,
//! adapted to width-24 canonical `M31^10` digests (40 bytes each) and Option B3
//! pair-leaf slot indexing. Ciphertext records bind pool, master, lane, leaf
//! index, slot index, access class, and commitment in AEAD associated data so
//! copying records or flipping `ViewOnly` to `Spendable` fails authentication.

use chacha20poly1305::{
    aead::{Aead, KeyInit, Payload},
    XChaCha20Poly1305, XNonce,
};
use sha2::{Digest as _, Sha256};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::Path;
use zeroize::{Zeroize, ZeroizeOnDrop};

pub const M31_P: u32 = (1u32 << 31) - 1;
pub const NOTE_STORE_V2_MAGIC: [u8; 4] = *b"ASN2";
pub const NOTE_STORE_V2_VERSION: u8 = 2;
pub const NOTE_STORE_V2_ALG_XCHACHA20_POLY1305: u8 = 1;
pub const NOTE_STORE_V2_NONCE_BYTES: usize = 24;
pub const NOTE_STORE_V2_TAG_BYTES: usize = 16;
pub const NOTE_STORE_V2_HEADER_BYTES: usize = 32; // magic(4)+ver(1)+alg(1)+rsv(2)+nonce(24)
pub const NOTE_PLAINTEXT_V2_BYTES: usize = 40 + 40 + 4 + 4 + 1 + 40; // owner+salt+val+asset+occ+nk = 129
pub const NOTE_STORE_V2_SEALED_BYTES: usize =
    NOTE_STORE_V2_HEADER_BYTES + NOTE_PLAINTEXT_V2_BYTES + NOTE_STORE_V2_TAG_BYTES;

const KEY_ID_DOMAIN_V2: &[u8] = b"aspis:v2:note-store:xchacha20poly1305:key-id:v1";
const AAD_DOMAIN_V2: &[u8] = b"aspis:v2:note-store:xchacha20poly1305:aad:v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum NoteAccessV2 {
    ViewOnly = 0,
    Spendable = 1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotePositionV2 {
    pub pool: [u8; 32],
    pub master: [u8; 32],
    pub lane_id: u8,
    pub leaf_index: u64,
    pub slot_index: u8, // 0 = first slot, 1 = second slot (Option B3)
    pub commitment: [u8; 40],
}

#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct NoteOpeningV2 {
    pub owner_key: [u8; 40],
    pub salt: [u8; 40],
    pub value: u32,
    pub asset_id: u32,
    pub second_occupied: bool,
    pub nullifier_key: [u8; 40],
}

impl core::fmt::Debug for NoteOpeningV2 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("NoteOpeningV2([REDACTED])")
    }
}

#[derive(Zeroize, ZeroizeOnDrop)]
pub struct NoteStoreCipherV2 {
    key: [u8; 32],
    cipher_id: [u8; 32],
}

impl core::fmt::Debug for NoteStoreCipherV2 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("NoteStoreCipherV2([REDACTED])")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoteStoreErrorV2 {
    InvalidKey,
    InvalidPosition,
    NonCanonicalDigest,
    WrongLength,
    WrongMagic,
    WrongVersion,
    WrongAlgorithm,
    NonZeroReserved,
    AuthenticationFailed,
    SameCipher,
    RngFailed,
}

pub fn is_canonical_digest24(bytes: &[u8; 40]) -> bool {
    for c in bytes.chunks_exact(4) {
        let v = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
        if v >= M31_P {
            return false;
        }
    }
    true
}

impl NoteStoreCipherV2 {
    pub fn from_key_bytes(mut key: [u8; 32]) -> Result<Self, NoteStoreErrorV2> {
        if key == [0u8; 32] {
            key.zeroize();
            return Err(NoteStoreErrorV2::InvalidKey);
        }
        let mut h = Sha256::new();
        h.update(KEY_ID_DOMAIN_V2);
        h.update(key);
        Ok(Self {
            key,
            cipher_id: h.finalize().into(),
        })
    }

    pub fn cipher_id(&self) -> [u8; 32] {
        self.cipher_id
    }
}

fn build_aad_v2(
    cipher: &NoteStoreCipherV2,
    pos: &NotePositionV2,
    access: NoteAccessV2,
) -> Result<[u8; 32], NoteStoreErrorV2> {
    if pos.lane_id >= 8 || pos.slot_index > 1 || pos.leaf_index >= (1u64 << 20) {
        return Err(NoteStoreErrorV2::InvalidPosition);
    }
    let mut h = Sha256::new();
    h.update(AAD_DOMAIN_V2);
    h.update(cipher.cipher_id);
    h.update(pos.pool);
    h.update(pos.master);
    h.update([pos.lane_id]);
    h.update(pos.leaf_index.to_le_bytes());
    h.update([pos.slot_index]);
    h.update([access as u8]);
    h.update(pos.commitment);
    Ok(h.finalize().into())
}

fn encode_plaintext(note: &NoteOpeningV2) -> Result<[u8; NOTE_PLAINTEXT_V2_BYTES], NoteStoreErrorV2> {
    if !is_canonical_digest24(&note.owner_key)
        || !is_canonical_digest24(&note.salt)
        || !is_canonical_digest24(&note.nullifier_key)
        || note.asset_id >= M31_P
    {
        return Err(NoteStoreErrorV2::NonCanonicalDigest);
    }
    let mut out = [0u8; NOTE_PLAINTEXT_V2_BYTES];
    out[0..40].copy_from_slice(&note.owner_key);
    out[40..80].copy_from_slice(&note.salt);
    out[80..84].copy_from_slice(&note.value.to_le_bytes());
    out[84..88].copy_from_slice(&note.asset_id.to_le_bytes());
    out[88] = u8::from(note.second_occupied);
    out[89..129].copy_from_slice(&note.nullifier_key);
    Ok(out)
}

fn decode_plaintext(buf: &[u8]) -> Result<NoteOpeningV2, NoteStoreErrorV2> {
    if buf.len() != NOTE_PLAINTEXT_V2_BYTES || buf[88] > 1 {
        return Err(NoteStoreErrorV2::WrongLength);
    }
    let owner_key: [u8; 40] = buf[0..40].try_into().unwrap();
    let salt: [u8; 40] = buf[40..80].try_into().unwrap();
    let value = u32::from_le_bytes(buf[80..84].try_into().unwrap());
    let asset_id = u32::from_le_bytes(buf[84..88].try_into().unwrap());
    let second_occupied = buf[88] == 1;
    let nullifier_key: [u8; 40] = buf[89..129].try_into().unwrap();
    if !is_canonical_digest24(&owner_key)
        || !is_canonical_digest24(&salt)
        || !is_canonical_digest24(&nullifier_key)
        || asset_id >= M31_P
    {
        return Err(NoteStoreErrorV2::NonCanonicalDigest);
    }
    Ok(NoteOpeningV2 {
        owner_key,
        salt,
        value,
        asset_id,
        second_occupied,
        nullifier_key,
    })
}

pub fn seal_note_v2(
    cipher: &NoteStoreCipherV2,
    pos: &NotePositionV2,
    access: NoteAccessV2,
    note: &NoteOpeningV2,
) -> Result<Vec<u8>, NoteStoreErrorV2> {
    let mut nonce = [0u8; NOTE_STORE_V2_NONCE_BYTES];
    getrandom::fill(&mut nonce).map_err(|_| NoteStoreErrorV2::RngFailed)?;
    let aad = build_aad_v2(cipher, pos, access)?;
    let mut pt = encode_plaintext(note)?;
    let aead =
        XChaCha20Poly1305::new_from_slice(&cipher.key).map_err(|_| NoteStoreErrorV2::InvalidKey)?;
    let ct_res = aead
        .encrypt(
            &XNonce::from(nonce),
            Payload {
                msg: &pt,
                aad: &aad,
            },
        )
        .map_err(|_| NoteStoreErrorV2::AuthenticationFailed);
    pt.zeroize();
    let ct = ct_res?;
    if ct.len() != NOTE_PLAINTEXT_V2_BYTES + NOTE_STORE_V2_TAG_BYTES {
        return Err(NoteStoreErrorV2::AuthenticationFailed);
    }
    let mut out = Vec::with_capacity(NOTE_STORE_V2_SEALED_BYTES);
    out.extend_from_slice(&NOTE_STORE_V2_MAGIC);
    out.push(NOTE_STORE_V2_VERSION);
    out.push(NOTE_STORE_V2_ALG_XCHACHA20_POLY1305);
    out.extend_from_slice(&[0u8; 2]);
    out.extend_from_slice(&nonce);
    out.extend_from_slice(&ct);
    Ok(out)
}

pub fn open_note_v2(
    cipher: &NoteStoreCipherV2,
    pos: &NotePositionV2,
    access: NoteAccessV2,
    sealed: &[u8],
) -> Result<NoteOpeningV2, NoteStoreErrorV2> {
    if sealed.len() != NOTE_STORE_V2_SEALED_BYTES {
        return Err(NoteStoreErrorV2::WrongLength);
    }
    if sealed[0..4] != NOTE_STORE_V2_MAGIC {
        return Err(NoteStoreErrorV2::WrongMagic);
    }
    if sealed[4] != NOTE_STORE_V2_VERSION {
        return Err(NoteStoreErrorV2::WrongVersion);
    }
    if sealed[5] != NOTE_STORE_V2_ALG_XCHACHA20_POLY1305 {
        return Err(NoteStoreErrorV2::WrongAlgorithm);
    }
    if sealed[6..8] != [0u8; 2] {
        return Err(NoteStoreErrorV2::NonZeroReserved);
    }
    let nonce: [u8; NOTE_STORE_V2_NONCE_BYTES] = sealed[8..32].try_into().unwrap();
    let aad = build_aad_v2(cipher, pos, access)?;
    let aead =
        XChaCha20Poly1305::new_from_slice(&cipher.key).map_err(|_| NoteStoreErrorV2::InvalidKey)?;
    let mut pt = aead
        .decrypt(
            &XNonce::from(nonce),
            Payload {
                msg: &sealed[32..],
                aad: &aad,
            },
        )
        .map_err(|_| NoteStoreErrorV2::AuthenticationFailed)?;
    let res = decode_plaintext(&pt);
    pt.zeroize();
    res
}

pub fn rotate_note_store_key_v2(
    old_cipher: &NoteStoreCipherV2,
    new_cipher: &NoteStoreCipherV2,
    pos: &NotePositionV2,
    access: NoteAccessV2,
    sealed: &[u8],
) -> Result<Vec<u8>, NoteStoreErrorV2> {
    if old_cipher.cipher_id == new_cipher.cipher_id {
        return Err(NoteStoreErrorV2::SameCipher);
    }
    let opening = open_note_v2(old_cipher, pos, access, sealed)?;
    seal_note_v2(new_cipher, pos, access, &opening)
}

pub fn write_sealed_note_file_v2(path: &Path, sealed: &[u8]) -> std::io::Result<()> {
    let tmp = path.with_extension("tmp");
    let mut f = OpenOptions::new()
        .create(true)
        .truncate(true)
        .write(true)
        .open(&tmp)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o600))?;
    }
    f.write_all(sealed)?;
    f.sync_all()?;
    fs::rename(&tmp, path)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_note() -> NoteOpeningV2 {
        NoteOpeningV2 {
            owner_key: [1u8; 40],
            salt: [2u8; 40],
            value: 500_000,
            asset_id: 1,
            second_occupied: true,
            nullifier_key: [3u8; 40],
        }
    }

    fn sample_pos() -> NotePositionV2 {
        NotePositionV2 {
            pool: [4u8; 32],
            master: [5u8; 32],
            lane_id: 2,
            leaf_index: 7,
            slot_index: 1,
            commitment: [6u8; 40],
        }
    }

    #[test]
    fn seal_open_rotate_and_aad_binding_checks() {
        let c1 = NoteStoreCipherV2::from_key_bytes([0x11; 32]).unwrap();
        let c2 = NoteStoreCipherV2::from_key_bytes([0x22; 32]).unwrap();
        assert_eq!(
            NoteStoreCipherV2::from_key_bytes([0; 32]).unwrap_err(),
            NoteStoreErrorV2::InvalidKey
        );
        let note = sample_note();
        let pos = sample_pos();

        let sealed = seal_note_v2(&c1, &pos, NoteAccessV2::ViewOnly, &note).unwrap();
        assert_eq!(sealed.len(), NOTE_STORE_V2_SEALED_BYTES);
        let opened = open_note_v2(&c1, &pos, NoteAccessV2::ViewOnly, &sealed).unwrap();
        assert_eq!(opened.value, 500_000);
        assert!(opened.second_occupied);

        // Flipping ViewOnly -> Spendable fails authentication.
        assert_eq!(
            open_note_v2(&c1, &pos, NoteAccessV2::Spendable, &sealed).unwrap_err(),
            NoteStoreErrorV2::AuthenticationFailed
        );

        // Changing B3 slot index or leaf index fails authentication.
        let mut moved = pos;
        moved.slot_index = 0;
        assert_eq!(
            open_note_v2(&c1, &moved, NoteAccessV2::ViewOnly, &sealed).unwrap_err(),
            NoteStoreErrorV2::AuthenticationFailed
        );

        // Tampering ciphertext fails authentication.
        let mut tampered = sealed.clone();
        *tampered.last_mut().unwrap() ^= 1;
        assert_eq!(
            open_note_v2(&c1, &pos, NoteAccessV2::ViewOnly, &tampered).unwrap_err(),
            NoteStoreErrorV2::AuthenticationFailed
        );

        // Same-key rotation rejected; distinct-key rotation succeeds.
        assert_eq!(
            rotate_note_store_key_v2(&c1, &c1, &pos, NoteAccessV2::ViewOnly, &sealed).unwrap_err(),
            NoteStoreErrorV2::SameCipher
        );
        let rotated =
            rotate_note_store_key_v2(&c1, &c2, &pos, NoteAccessV2::ViewOnly, &sealed).unwrap();
        assert!(open_note_v2(&c1, &pos, NoteAccessV2::ViewOnly, &rotated).is_err());
        assert_eq!(
            open_note_v2(&c2, &pos, NoteAccessV2::ViewOnly, &rotated)
                .unwrap()
                .value,
            500_000
        );

        // Non-canonical digest rejected.
        let mut bad = sample_note();
        bad.owner_key[0..4].copy_from_slice(&M31_P.to_le_bytes());
        assert_eq!(
            seal_note_v2(&c1, &pos, NoteAccessV2::Spendable, &bad).unwrap_err(),
            NoteStoreErrorV2::NonCanonicalDigest
        );

        // File write sets mode 0600 on Unix.
        let p = std::env::temp_dir().join(format!("aspis-v2-h5-{}.bin", std::process::id()));
        write_sealed_note_file_v2(&p, &sealed).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            let mode = fs::metadata(&p).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600);
        }
        let _ = fs::remove_file(&p);
    }
}
