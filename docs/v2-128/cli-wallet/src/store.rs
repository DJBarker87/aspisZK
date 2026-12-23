//! Durable, authenticated-encrypted identity and witness store plus
//! browser-compatible two-phase intent-logged nonce store for `cli_wallet_v2`.
//!
//! - **AEAD and KDF reuse:** Both `identity.enc` and `witness-store.enc` call
//!   [`v2_browser_wallet::envelope_v2::opfs_seal_bytes`] and
//!   [`v2_browser_wallet::envelope_v2::opfs_open_bytes`] directly (fresh
//!   12-byte nonce, `kdf_salt = SHA-256("aspis:v2:opfs-cache:kdf-salt:v1" || nonce)`,
//!   `HKDF-SHA256(salt = kdf_salt, ikm = key, info = "aspis:v2:opfs-cache:aead-key:v1")`,
//!   `ChaCha20-Poly1305` with domain-separated AAD, wire format
//!   `b"ASOP" || 1 || nonce(12) || ciphertext || tag(16)`).
//! - **Passphrase KDF:** When unlocked by a passphrase, the identity wrapping key
//!   is derived with PBKDF2-HMAC-SHA256 (default `200_000` rounds, minimum
//!   `100_000`, 32-byte random salt). A raw `0o600` 32-byte non-zero store-key
//!   file is also accepted (matching V1 `NoteStoreCipherV1::from_key_bytes`).
//! - **Durable atomic writes:** Every replacement writes a `0o600` sibling temp
//!   file, calls `sync_all`, closes it, renames it over the target, and calls
//!   `sync_all` on the parent directory under an exclusive POSIX `flock`.
//! - **Durable nonce store:** Uses the exact 80-byte record format and two-phase
//!   intent log (`nonces.v2.bin` + `nonces.pending`) implemented by the browser
//!   wallet (`v2-browser-wallet/web/nonce.js`) and modelled by
//!   `V2.ClientProof.Store.DurableStorage` (`docs/v2-128/clientproof2/Durable.lean`).

use aspis_pq_notes::ChangeNoteKey;
use hmac::{Hmac, KeyInit as _, Mac as _};
use serde_json::Value;
use sha2::{Digest as _, Sha256};
use std::{
    collections::BTreeSet,
    fs::{self, File, OpenOptions},
    io::{Read, Seek, SeekFrom, Write},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt},
    path::{Path, PathBuf},
};
use v2_browser_wallet::envelope_v2::{opfs_open_bytes, opfs_seal_bytes};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

pub const IDENTITY_MAGIC: [u8; 4] = *b"ASID";
pub const IDENTITY_VERSION: u8 = 1;
pub const IDENTITY_MODE_PASSPHRASE: u8 = 1;
pub const IDENTITY_MODE_STORE_KEY: u8 = 2;
pub const DEFAULT_PBKDF2_ROUNDS: u32 = 200_000;
pub const MIN_PBKDF2_ROUNDS: u32 = 100_000;
pub const MAX_PBKDF2_ROUNDS: u32 = 5_000_000;
pub const KDF_SALT_BYTES: usize = 32;

pub const WITNESS_MAGIC: [u8; 4] = *b"ASW3";
pub const WITNESS_VERSION: u8 = 1;
pub const WITNESS_HEADER_BYTES: usize = 8;

pub const NONCE_FILE_NAME: &str = "nonces.v2.bin";
pub const NONCE_INTENT_NAME: &str = "nonces.pending";
pub const NONCE_RECORD_BYTES: usize = 80; // stmt_hash(32) || seed(32) || index_le(8) || sha256(0..72)[0..8]

type HmacSha256 = Hmac<Sha256>;

// ============================================================================
// POSIX lock & durable atomic file I/O
// ============================================================================

#[cfg(unix)]
pub mod file_lock {
    use std::fs::{File, OpenOptions};
    use std::io;
    use std::os::unix::fs::OpenOptionsExt;
    use std::os::unix::io::AsRawFd;
    use std::path::Path;

    const LOCK_EX: std::ffi::c_int = 2;
    const LOCK_UN: std::ffi::c_int = 8;

    extern "C" {
        fn flock(fd: std::ffi::c_int, operation: std::ffi::c_int) -> std::ffi::c_int;
    }

    pub struct LockGuard(File);

    impl LockGuard {
        pub fn acquire(path: &Path) -> Result<Self, String> {
            let f = OpenOptions::new()
                .create(true)
                .read(true)
                .write(true)
                .mode(0o600)
                .open(path)
                .map_err(|e| format!("open lock {}: {e}", path.display()))?;
            let fd = f.as_raw_fd();
            loop {
                if unsafe { flock(fd, LOCK_EX) } == 0 {
                    return Ok(Self(f));
                }
                let err = io::Error::last_os_error();
                if err.kind() != io::ErrorKind::Interrupted {
                    return Err(format!("flock {}: {err}", path.display()));
                }
            }
        }
    }

    impl Drop for LockGuard {
        fn drop(&mut self) {
            unsafe {
                let _ = flock(self.0.as_raw_fd(), LOCK_UN);
            }
        }
    }
}

pub fn ensure_private_dir(path: &Path) -> Result<(), String> {
    let mut b = fs::DirBuilder::new();
    b.recursive(true).mode(0o700);
    b.create(path)
        .map_err(|e| format!("mkdir {}: {e}", path.display()))?;
    fs::set_permissions(path, fs::Permissions::from_mode(0o700))
        .map_err(|e| format!("chmod 0700 {}: {e}", path.display()))?;
    Ok(())
}

pub fn sync_dir(path: &Path) -> Result<(), String> {
    let d = File::open(path).map_err(|e| format!("open dir {}: {e}", path.display()))?;
    d.sync_all()
        .map_err(|e| format!("sync dir {}: {e}", path.display()))
}

pub fn check_private_file_mode(path: &Path, label: &str) -> Result<(), String> {
    let meta = fs::metadata(path).map_err(|_| format!("cannot stat {label}"))?;
    if !meta.is_file() {
        return Err(format!("{label} is not a regular file"));
    }
    let mode = meta.permissions().mode() & 0o777;
    if mode & 0o077 != 0 {
        return Err(format!(
            "{label} permissions {mode:#o} are too broad (require 0600 or 0400)"
        ));
    }
    Ok(())
}

pub fn durable_write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    ensure_private_dir(parent)?;
    let tmp = parent.join(format!(
        ".{}.tmp.{}",
        path.file_name().and_then(|n| n.to_str()).unwrap_or("tmp"),
        std::process::id()
    ));
    let mut f = OpenOptions::new()
        .create(true)
        .truncate(true)
        .write(true)
        .mode(0o600)
        .open(&tmp)
        .map_err(|e| format!("open tmp: {e}"))?;
    f.write_all(bytes).map_err(|e| format!("write tmp: {e}"))?;
    f.sync_all().map_err(|e| format!("sync tmp: {e}"))?;
    drop(f);
    fs::set_permissions(&tmp, fs::Permissions::from_mode(0o600))
        .map_err(|e| format!("chmod tmp: {e}"))?;
    fs::rename(&tmp, path).map_err(|e| format!("rename {}: {e}", path.display()))?;
    sync_dir(parent)?;
    Ok(())
}

// ============================================================================
// Key derivation (PBKDF2-HMAC-SHA256) & store-key material
// ============================================================================

/// Standard RFC 8018 PBKDF2-HMAC-SHA256 producing a 32-byte derived key.
pub fn pbkdf2_hmac_sha256_32(password: &[u8], salt: &[u8], rounds: u32) -> [u8; 32] {
    assert!(rounds >= 1, "PBKDF2 rounds must be >= 1");
    let mut prf = HmacSha256::new_from_slice(password).expect("HMAC accepts any key length");
    prf.update(salt);
    prf.update(&1u32.to_be_bytes());
    let mut u: [u8; 32] = prf.finalize().into_bytes().into();
    let mut t = u;
    for _ in 1..rounds {
        let mut h = HmacSha256::new_from_slice(password).expect("HMAC accepts any key length");
        h.update(&u);
        u = h.finalize().into_bytes().into();
        for (ti, ui) in t.iter_mut().zip(u.iter()) {
            *ti ^= *ui;
        }
    }
    u.zeroize();
    t
}

#[derive(Zeroize, ZeroizeOnDrop)]
pub enum UnlockSecret {
    Passphrase(Vec<u8>),
    StoreKey([u8; 32]),
}

impl UnlockSecret {
    pub fn from_passphrase_bytes(mut bytes: Vec<u8>) -> Result<Self, String> {
        while bytes.ends_with(b"\n") || bytes.ends_with(b"\r") {
            bytes.pop();
        }
        if bytes.is_empty() {
            bytes.zeroize();
            return Err("passphrase must not be empty".into());
        }
        Ok(Self::Passphrase(bytes))
    }

    pub fn from_store_key_bytes(mut key: [u8; 32]) -> Result<Self, String> {
        if key == [0u8; 32] {
            key.zeroize();
            return Err("store key must not be all zeroes".into());
        }
        Ok(Self::StoreKey(key))
    }

    pub fn load_passphrase_file(path: &Path) -> Result<Self, String> {
        check_private_file_mode(path, "passphrase file")?;
        let raw = Zeroizing::new(fs::read(path).map_err(|_| "failed to read passphrase file")?);
        Self::from_passphrase_bytes(raw.to_vec())
    }

    pub fn load_passphrase_env(var_name: &str) -> Result<Self, String> {
        let val = std::env::var(var_name)
            .map_err(|_| format!("passphrase env var {var_name} is not set"))?;
        Self::from_passphrase_bytes(val.into_bytes())
    }

    pub fn load_store_key_file(path: &Path) -> Result<Self, String> {
        check_private_file_mode(path, "store key file")?;
        let raw = Zeroizing::new(fs::read(path).map_err(|_| "failed to read store key file")?);
        if raw.len() != 32 {
            return Err("store key file must be exactly 32 raw bytes".into());
        }
        let mut key = [0u8; 32];
        key.copy_from_slice(&raw);
        Self::from_store_key_bytes(key)
    }

    fn mode_byte(&self) -> u8 {
        match self {
            Self::Passphrase(_) => IDENTITY_MODE_PASSPHRASE,
            Self::StoreKey(_) => IDENTITY_MODE_STORE_KEY,
        }
    }
}

fn identity_aad(mode: u8, kdf_meta: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(b"aspis:v2:cli-identity:header:v1");
    h.update([IDENTITY_VERSION, mode, 0, 0]);
    h.update(kdf_meta);
    let digest: [u8; 32] = h.finalize().into();
    let mut s = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    format!("aspis:v2:cli-identity:v1:{s}")
}

fn witness_aad(owner_hex: &str, pool: &str, mint: &str) -> String {
    format!("aspis:v2:cli-witness-store:v3:{owner_hex}:{pool}:{mint}")
}

/// Seal `identity_json` into `identity.enc` using PBKDF2 (passphrase mode) or
/// a raw 32-byte key (store-key mode) plus the browser wallet's `opfs_seal_bytes`.
pub fn seal_identity_bytes(
    identity_json: &[u8],
    secret: &UnlockSecret,
    kdf_rounds: u32,
) -> Result<Vec<u8>, String> {
    let mode = secret.mode_byte();
    let (kdf_meta, mut raw_key) = match secret {
        UnlockSecret::Passphrase(pw) => {
            if !(MIN_PBKDF2_ROUNDS..=MAX_PBKDF2_ROUNDS).contains(&kdf_rounds) {
                return Err(format!(
                    "kdf rounds {kdf_rounds} outside [{MIN_PBKDF2_ROUNDS}, {MAX_PBKDF2_ROUNDS}]"
                ));
            }
            let mut salt = [0u8; KDF_SALT_BYTES];
            getrandom::fill(&mut salt).map_err(|_| "entropy failed for KDF salt".to_string())?;
            let derived = pbkdf2_hmac_sha256_32(pw, &salt, kdf_rounds);
            let mut meta = Vec::with_capacity(KDF_SALT_BYTES + 4);
            meta.extend_from_slice(&salt);
            meta.extend_from_slice(&kdf_rounds.to_le_bytes());
            (meta, derived)
        }
        UnlockSecret::StoreKey(k) => (Vec::new(), *k),
    };
    let wrap_key = ChangeNoteKey::from_bytes(raw_key);
    raw_key.zeroize();
    let aad = identity_aad(mode, &kdf_meta);
    let ct = opfs_seal_bytes(&wrap_key, &aad, identity_json)
        .map_err(|e| format!("identity seal failed: {e:?}"))?;
    let mut out = Vec::with_capacity(8 + kdf_meta.len() + ct.len());
    out.extend_from_slice(&IDENTITY_MAGIC);
    out.push(IDENTITY_VERSION);
    out.push(mode);
    out.extend_from_slice(&[0u8; 2]);
    out.extend_from_slice(&kdf_meta);
    out.extend_from_slice(&ct);
    Ok(out)
}

/// Authenticate and decrypt `identity.enc`. Rejects wrong magic, version, mode,
/// non-zero reserved bytes, out-of-range KDF rounds, wrong secret, or tampering.
pub fn open_identity_bytes(raw: &[u8], secret: &UnlockSecret) -> Result<Zeroizing<Vec<u8>>, String> {
    if raw.len() < 8 {
        return Err("identity store truncated".into());
    }
    if raw[0..4] != IDENTITY_MAGIC {
        return Err("identity store bad magic".into());
    }
    if raw[4] != IDENTITY_VERSION {
        return Err("identity store unsupported version".into());
    }
    let mode = raw[5];
    if raw[6..8] != [0, 0] {
        return Err("identity store non-zero reserved header".into());
    }
    if mode != secret.mode_byte() {
        return Err("identity unlock mode mismatch".into());
    }
    let (kdf_meta, ct, mut raw_key) = match (mode, secret) {
        (IDENTITY_MODE_PASSPHRASE, UnlockSecret::Passphrase(pw)) => {
            let meta_end = 8 + KDF_SALT_BYTES + 4;
            if raw.len() <= meta_end {
                return Err("identity store truncated KDF header".into());
            }
            let salt = &raw[8..8 + KDF_SALT_BYTES];
            let rounds = u32::from_le_bytes(raw[8 + KDF_SALT_BYTES..meta_end].try_into().unwrap());
            if !(MIN_PBKDF2_ROUNDS..=MAX_PBKDF2_ROUNDS).contains(&rounds) {
                return Err("identity store KDF rounds out of range".into());
            }
            let derived = pbkdf2_hmac_sha256_32(pw, salt, rounds);
            (&raw[8..meta_end], &raw[meta_end..], derived)
        }
        (IDENTITY_MODE_STORE_KEY, UnlockSecret::StoreKey(k)) => (&raw[8..8], &raw[8..], *k),
        _ => return Err("identity unlock mode mismatch".into()),
    };
    let wrap_key = ChangeNoteKey::from_bytes(raw_key);
    raw_key.zeroize();
    let aad = identity_aad(mode, kdf_meta);
    let pt = opfs_open_bytes(&wrap_key, &aad, ct)
        .map_err(|_| "identity authentication failed (wrong passphrase/key or tampered file)".to_string())?;
    Ok(Zeroizing::new(pt))
}

pub fn save_identity_encrypted(
    path: &Path,
    identity_json: &[u8],
    secret: &UnlockSecret,
    kdf_rounds: u32,
) -> Result<(), String> {
    let sealed = seal_identity_bytes(identity_json, secret, kdf_rounds)?;
    durable_write(path, &sealed)
}

pub fn load_identity_encrypted(
    path: &Path,
    secret: &UnlockSecret,
) -> Result<Zeroizing<Vec<u8>>, String> {
    check_private_file_mode(path, "identity.enc")?;
    let raw = fs::read(path).map_err(|e| format!("read identity.enc: {e}"))?;
    open_identity_bytes(&raw, secret)
}

// ============================================================================
// Encrypted witness & note store (ASW3 v1 + browser opfs_seal_bytes)
// ============================================================================

pub fn seal_witness_store(
    doc: &Value,
    change_key: &ChangeNoteKey,
    expected_owner: &str,
    expected_pool: &str,
    expected_mint: &str,
) -> Result<Vec<u8>, String> {
    let body = Zeroizing::new(serde_json::to_vec(doc).map_err(|e| format!("serialize store: {e}"))?);
    let aad = witness_aad(expected_owner, expected_pool, expected_mint);
    let ct = opfs_seal_bytes(change_key, &aad, &body)
        .map_err(|e| format!("witness store seal failed: {e:?}"))?;
    let mut raw = Vec::with_capacity(WITNESS_HEADER_BYTES + ct.len());
    raw.extend_from_slice(&WITNESS_MAGIC);
    raw.push(WITNESS_VERSION);
    raw.extend_from_slice(&[0u8; 3]);
    raw.extend_from_slice(&ct);
    Ok(raw)
}

pub fn open_witness_store(
    raw: &[u8],
    change_key: &ChangeNoteKey,
    expected_owner: &str,
    expected_pool: &str,
    expected_mint: &str,
) -> Result<Value, String> {
    if raw.len() < WITNESS_HEADER_BYTES + 4 + 1 + 12 + 16 {
        return Err("witness store truncated".into());
    }
    if raw[0..4] != WITNESS_MAGIC {
        return Err("witness store bad magic".into());
    }
    if raw[4] != WITNESS_VERSION {
        return Err("witness store unsupported version".into());
    }
    if raw[5..8] != [0, 0, 0] {
        return Err("witness store non-zero reserved header".into());
    }
    let aad = witness_aad(expected_owner, expected_pool, expected_mint);
    let pt = Zeroizing::new(
        opfs_open_bytes(change_key, &aad, &raw[WITNESS_HEADER_BYTES..])
            .map_err(|_| "witness store authentication failed".to_string())?,
    );
    let v: Value =
        serde_json::from_slice(&pt).map_err(|_| "corrupt witness store JSON".to_string())?;
    if v.get("version").and_then(Value::as_u64) != Some(3) {
        return Err("witness store payload version mismatch".into());
    }
    if v.get("owner").and_then(Value::as_str) != Some(expected_owner) {
        return Err("witness store owner mismatch".into());
    }
    if v.get("pool").and_then(Value::as_str) != Some(expected_pool) {
        return Err("witness store pool mismatch".into());
    }
    if v.get("mint").and_then(Value::as_str) != Some(expected_mint) {
        return Err("witness store mint mismatch".into());
    }
    Ok(v)
}

pub fn save_witness_store(
    path: &Path,
    doc: &Value,
    change_key: &ChangeNoteKey,
    expected_owner: &str,
    expected_pool: &str,
    expected_mint: &str,
) -> Result<(), String> {
    let raw = seal_witness_store(doc, change_key, expected_owner, expected_pool, expected_mint)?;
    durable_write(path, &raw)
}

pub fn load_witness_store(
    path: &Path,
    change_key: &ChangeNoteKey,
    expected_owner: &str,
    expected_pool: &str,
    expected_mint: &str,
) -> Result<Value, String> {
    check_private_file_mode(path, "witness-store.enc")?;
    let raw = fs::read(path).map_err(|e| format!("read witness store: {e}"))?;
    open_witness_store(&raw, change_key, expected_owner, expected_pool, expected_mint)
}

// ============================================================================
// Intent-logged durable nonce reservation store (nonces.v2.bin + nonces.pending)
// Matches v2-browser-wallet/web/nonce.js and Store.DurableStorage byte-for-byte.
// ============================================================================

fn record_checksum(first72: &[u8]) -> [u8; 8] {
    let digest: [u8; 32] = Sha256::digest(first72).into();
    digest[0..8].try_into().unwrap()
}

pub fn encode_nonce_record(stmt_hash: &[u8; 32], seed: &[u8; 32], index: u64) -> [u8; NONCE_RECORD_BYTES] {
    let mut rec = [0u8; NONCE_RECORD_BYTES];
    rec[0..32].copy_from_slice(stmt_hash);
    rec[32..64].copy_from_slice(seed);
    rec[64..72].copy_from_slice(&index.to_le_bytes());
    let csum = record_checksum(&rec[0..72]);
    rec[72..80].copy_from_slice(&csum);
    rec
}

pub fn validate_nonce_record(rec: &[u8], expected_index: u64) -> bool {
    if rec.len() != NONCE_RECORD_BYTES {
        return false;
    }
    let idx = u64::from_le_bytes(rec[64..72].try_into().unwrap());
    idx == expected_index && rec[72..80] == record_checksum(&rec[0..72])
}

fn write_at_and_sync(file: &mut File, offset: u64, bytes: &[u8]) -> Result<(), String> {
    file.seek(SeekFrom::Start(offset))
        .map_err(|e| format!("nonce seek: {e}"))?;
    file.write_all(bytes)
        .map_err(|e| format!("nonce write: {e}"))?;
    file.sync_all().map_err(|e| format!("nonce fsync: {e}"))
}

fn truncate_and_sync(file: &mut File, len: u64) -> Result<(), String> {
    file.set_len(len).map_err(|e| format!("nonce truncate: {e}"))?;
    file.seek(SeekFrom::Start(0))
        .map_err(|e| format!("nonce seek: {e}"))?;
    file.sync_all().map_err(|e| format!("nonce fsync: {e}"))
}

fn read_exact_at(file: &mut File, offset: u64, buf: &mut [u8]) -> Result<(), String> {
    file.seek(SeekFrom::Start(offset))
        .map_err(|e| format!("nonce seek: {e}"))?;
    file.read_exact(buf)
        .map_err(|e| format!("nonce read: {e}"))
}

pub struct DurableNonceStore {
    log: File,
    intent: File,
    log_path: PathBuf,
    intent_path: PathBuf,
    reservations: BTreeSet<([u8; 32], [u8; 32])>,
    record_count: u64,
    recovered_intent: bool,
    failed: bool,
}

impl DurableNonceStore {
    /// Open (or create on first use) `nonces.v2.bin` and `nonces.pending` under
    /// `store_dir`. Caller must hold the exclusive store `LockGuard`.
    pub fn open(store_dir: &Path) -> Result<Self, String> {
        ensure_private_dir(store_dir)?;
        let log_path = store_dir.join(NONCE_FILE_NAME);
        let intent_path = store_dir.join(NONCE_INTENT_NAME);
        let existed = log_path.exists() && intent_path.exists();

        let mut log = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .mode(0o600)
            .open(&log_path)
            .map_err(|e| format!("open {NONCE_FILE_NAME}: {e}"))?;
        let mut intent = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .mode(0o600)
            .open(&intent_path)
            .map_err(|e| format!("open {NONCE_INTENT_NAME}: {e}"))?;
        fs::set_permissions(&log_path, fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("chmod {NONCE_FILE_NAME}: {e}"))?;
        fs::set_permissions(&intent_path, fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("chmod {NONCE_INTENT_NAME}: {e}"))?;
        if !existed {
            sync_dir(store_dir)?;
        }

        let intent_len = intent
            .metadata()
            .map_err(|e| format!("stat {NONCE_INTENT_NAME}: {e}"))?
            .len();
        if intent_len > NONCE_RECORD_BYTES as u64 {
            return Err("damaged nonce intent".into());
        }

        let mut recovered_intent = false;
        if intent_len == NONCE_RECORD_BYTES as u64 {
            let mut rec = [0u8; NONCE_RECORD_BYTES];
            read_exact_at(&mut intent, 0, &mut rec)?;
            let idx = u64::from_le_bytes(rec[64..72].try_into().unwrap());
            let at = idx
                .checked_mul(NONCE_RECORD_BYTES as u64)
                .ok_or("damaged nonce intent index")?;
            if !validate_nonce_record(&rec, idx) {
                return Err("damaged nonce intent checksum".into());
            }
            let log_len = log
                .metadata()
                .map_err(|e| format!("stat {NONCE_FILE_NAME}: {e}"))?
                .len();
            if log_len < at || log_len > at + NONCE_RECORD_BYTES as u64 {
                return Err("damaged nonce intent position".into());
            }
            let tail = log_len - at;
            if tail == NONCE_RECORD_BYTES as u64 {
                let mut end = [0u8; NONCE_RECORD_BYTES];
                read_exact_at(&mut log, at, &mut end)?;
                if validate_nonce_record(&end, idx) && end != rec {
                    return Err("conflicting nonce intent".into());
                }
                if end != rec {
                    write_at_and_sync(&mut log, at, &rec)?;
                } else {
                    log.sync_all().map_err(|e| format!("nonce fsync: {e}"))?;
                }
            } else {
                // tail == 0 (never written) or 0 < tail < 80 (torn tail): replay intent.
                write_at_and_sync(&mut log, at, &rec)?;
            }
            recovered_intent = true;
        }
        // Note: a short intent (0 < intent_len < 80) could not have authorised a write to the log.

        let log_len = log
            .metadata()
            .map_err(|e| format!("stat {NONCE_FILE_NAME}: {e}"))?
            .len();
        if log_len % (NONCE_RECORD_BYTES as u64) != 0 {
            return Err("damaged nonce log length".into());
        }
        let record_count = log_len / (NONCE_RECORD_BYTES as u64);
        let mut reservations = BTreeSet::new();
        let mut buf = vec![0u8; NONCE_RECORD_BYTES];
        for idx in 0..record_count {
            read_exact_at(&mut log, idx * (NONCE_RECORD_BYTES as u64), &mut buf)?;
            if !validate_nonce_record(&buf, idx) {
                return Err(format!("damaged nonce record at index {idx}"));
            }
            let stmt_hash: [u8; 32] = buf[0..32].try_into().unwrap();
            let seed: [u8; 32] = buf[32..64].try_into().unwrap();
            if !reservations.insert((stmt_hash, seed)) {
                return Err(format!("duplicate nonce record at index {idx}"));
            }
        }

        if intent_len > 0 {
            truncate_and_sync(&mut intent, 0)?;
        }

        Ok(Self {
            log,
            intent,
            log_path,
            intent_path,
            reservations,
            record_count,
            recovered_intent,
            failed: false,
        })
    }

    pub fn record_count(&self) -> u64 {
        self.record_count
    }

    pub fn recovered_intent(&self) -> bool {
        self.recovered_intent
    }

    pub fn intent_len(&self) -> Result<u64, String> {
        Ok(self
            .intent
            .metadata()
            .map_err(|e| format!("stat {}: {e}", self.intent_path.display()))?
            .len())
    }

    pub fn log_len(&self) -> Result<u64, String> {
        Ok(self
            .log
            .metadata()
            .map_err(|e| format!("stat {}: {e}", self.log_path.display()))?
            .len())
    }

    pub fn contains(&self, stmt_hash: &[u8; 32], seed: &[u8; 32]) -> bool {
        self.reservations.contains(&(*stmt_hash, *seed))
    }

    /// Two-phase durable reservation matching `Store.DurableStorage`:
    /// 1. Return `Ok(false)` immediately if `(stmt_hash, seed)` already exists.
    /// 2. Write and `fsync` the 80-byte record to `nonces.pending`.
    /// 3. Write and `fsync` the 80-byte record to `nonces.v2.bin` at `index * 80`.
    /// 4. Truncate and `fsync` `nonces.pending` to 0 bytes.
    ///
    /// On any I/O error, marks the handle `failed` so callers must reopen.
    pub fn reserve(&mut self, stmt_hash: &[u8; 32], seed: &[u8; 32]) -> Result<bool, String> {
        if self.failed {
            return Err("reopen nonce store".into());
        }
        let key = (*stmt_hash, *seed);
        if self.reservations.contains(&key) {
            return Ok(false);
        }
        self.failed = true;
        let idx = self.record_count;
        let at = idx
            .checked_mul(NONCE_RECORD_BYTES as u64)
            .ok_or("nonce store index overflow")?;
        let rec = encode_nonce_record(stmt_hash, seed, idx);
        write_at_and_sync(&mut self.intent, 0, &rec)?;
        write_at_and_sync(&mut self.log, at, &rec)?;
        truncate_and_sync(&mut self.intent, 0)?;
        self.reservations.insert(key);
        self.record_count += 1;
        self.failed = false;
        Ok(true)
    }

    #[cfg(feature = "test-crash-hooks")]
    pub fn write_intent_only_for_crash_test(
        &mut self,
        stmt_hash: &[u8; 32],
        seed: &[u8; 32],
    ) -> Result<(), String> {
        let rec = encode_nonce_record(stmt_hash, seed, self.record_count);
        write_at_and_sync(&mut self.intent, 0, &rec)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn temp_dir(tag: &str) -> PathBuf {
        let ns = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let d = std::env::temp_dir().join(format!("aspis-cli-test-{tag}-{}-{ns}", std::process::id()));
        ensure_private_dir(&d).unwrap();
        d
    }

    fn hx(b: &[u8]) -> String {
        let mut s = String::with_capacity(b.len() * 2);
        for x in b {
            use std::fmt::Write;
            let _ = write!(&mut s, "{x:02x}");
        }
        s
    }

    #[test]
    fn pbkdf2_rfc6070_vector() {
        // RFC 6070 vector 2 (password="password", salt="salt", c=2, dkLen=20 prefix).
        let dk = pbkdf2_hmac_sha256_32(b"password", b"salt", 2);
        // Verified against Python hashlib.pbkdf2_hmac("sha256", b"password", b"salt", 2, 32).
        assert_eq!(
            hx(&dk),
            "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43"
        );
    }

    #[test]
    fn identity_passphrase_and_store_key_roundtrip_and_tamper() {
        let pt = br#"{"version":1,"owner":"aa","nullifier_key":"bb"}"#;
        let pw = UnlockSecret::from_passphrase_bytes(b"correct-horse-battery\n".to_vec()).unwrap();
        let sealed = seal_identity_bytes(pt, &pw, MIN_PBKDF2_ROUNDS).unwrap();
        assert!(!sealed.windows(13).any(|w| w == b"nullifier_key"));
        assert_eq!(&*open_identity_bytes(&sealed, &pw).unwrap(), pt);

        // Wrong passphrase fails closed.
        let bad_pw = UnlockSecret::from_passphrase_bytes(b"wrong-passphrase".to_vec()).unwrap();
        assert!(open_identity_bytes(&sealed, &bad_pw).is_err());

        // Weak rounds rejected on seal and open.
        assert!(seal_identity_bytes(pt, &pw, 1000).is_err());
        let mut weak_hdr = sealed.clone();
        weak_hdr[8 + KDF_SALT_BYTES..8 + KDF_SALT_BYTES + 4]
            .copy_from_slice(&1000u32.to_le_bytes());
        assert!(open_identity_bytes(&weak_hdr, &pw).is_err());

        // Tampering any byte fails closed.
        for pos in [0, 4, 5, 6, 8, 8 + KDF_SALT_BYTES, sealed.len() - 1] {
            let mut flipped = sealed.clone();
            flipped[pos] ^= 0x01;
            assert!(open_identity_bytes(&flipped, &pw).is_err(), "pos={pos}");
        }

        // Store-key mode works and rejects all-zero key and mode mismatch.
        assert!(UnlockSecret::from_store_key_bytes([0u8; 32]).is_err());
        let sk = UnlockSecret::from_store_key_bytes([7u8; 32]).unwrap();
        assert!(open_identity_bytes(&sealed, &sk).is_err());
        let sk_sealed = seal_identity_bytes(pt, &sk, DEFAULT_PBKDF2_ROUNDS).unwrap();
        assert_eq!(&*open_identity_bytes(&sk_sealed, &sk).unwrap(), pt);
    }

    #[test]
    fn witness_store_aead_and_aad_binding() {
        let ck = ChangeNoteKey::from_bytes([0x42; 32]);
        let other_ck = ChangeNoteKey::from_bytes([0x43; 32]);
        let doc = serde_json::json!({
            "version": 3,
            "owner": "ownerA",
            "pool": "poolA",
            "mint": "mintA",
            "recovered_notes": [{"salt": "secret_salt_hex", "value": 1000}],
        });
        let raw = seal_witness_store(&doc, &ck, "ownerA", "poolA", "mintA").unwrap();
        assert!(!raw.windows(15).any(|w| w == b"secret_salt_hex"));
        assert!(!raw.windows(15).any(|w| w == b"recovered_notes"));

        let opened = open_witness_store(&raw, &ck, "ownerA", "poolA", "mintA").unwrap();
        assert_eq!(opened["recovered_notes"][0]["value"], 1000);

        // Wrong key or mismatched AAD binding fails closed.
        assert!(open_witness_store(&raw, &other_ck, "ownerA", "poolA", "mintA").is_err());
        assert!(open_witness_store(&raw, &ck, "ownerB", "poolA", "mintA").is_err());
        assert!(open_witness_store(&raw, &ck, "ownerA", "poolB", "mintA").is_err());
        assert!(open_witness_store(&raw, &ck, "ownerA", "poolA", "mintB").is_err());

        // Header/ciphertext/tag flips and truncation fail closed.
        for pos in [0, 4, 5, 8, 12, 20, raw.len() - 1] {
            let mut f = raw.clone();
            f[pos] ^= 0x80;
            assert!(open_witness_store(&f, &ck, "ownerA", "poolA", "mintA").is_err(), "pos={pos}");
        }
        assert!(open_witness_store(&raw[..20], &ck, "ownerA", "poolA", "mintA").is_err());
    }

    #[test]
    fn durable_nonce_store_intent_recovery_and_refusal() {
        let d = temp_dir("nonce");
        let h1 = [0x11u8; 32];
        let s1 = [0x22u8; 32];
        let h2 = [0x33u8; 32];
        let s2 = [0x44u8; 32];
        let h3 = [0x55u8; 32];
        let s3 = [0x66u8; 32];

        {
            let mut ns = DurableNonceStore::open(&d).unwrap();
            assert_eq!(ns.record_count(), 0);
            assert!(ns.reserve(&h1, &s1).unwrap());
            assert!(!ns.reserve(&h1, &s1).unwrap());
            assert_eq!(ns.record_count(), 1);
            assert_eq!(ns.intent_len().unwrap(), 0);
            assert_eq!(ns.log_len().unwrap(), 80);
        }

        // Case 1: complete intent, log never written (crash between step 2 and 3).
        let rec2 = encode_nonce_record(&h2, &s2, 1);
        fs::write(d.join(NONCE_INTENT_NAME), rec2).unwrap();
        {
            let mut ns = DurableNonceStore::open(&d).unwrap();
            assert!(ns.recovered_intent());
            assert_eq!(ns.record_count(), 2);
            assert_eq!(ns.intent_len().unwrap(), 0);
            assert_eq!(ns.log_len().unwrap(), 160);
            assert!(!ns.reserve(&h1, &s1).unwrap());
            assert!(!ns.reserve(&h2, &s2).unwrap());
        }

        // Case 2: torn 40-byte log tail with complete 80-byte intent.
        let rec3 = encode_nonce_record(&h3, &s3, 2);
        let mut log_bytes = fs::read(d.join(NONCE_FILE_NAME)).unwrap();
        log_bytes.extend_from_slice(&rec3[..40]);
        log_bytes[160 + 10] ^= 0xff; // corrupt torn tail
        fs::write(d.join(NONCE_FILE_NAME), &log_bytes).unwrap();
        fs::write(d.join(NONCE_INTENT_NAME), rec3).unwrap();
        {
            let mut ns = DurableNonceStore::open(&d).unwrap();
            assert!(ns.recovered_intent());
            assert_eq!(ns.record_count(), 3);
            assert_eq!(ns.intent_len().unwrap(), 0);
            assert_eq!(ns.log_len().unwrap(), 240);
            assert!(!ns.reserve(&h3, &s3).unwrap());
        }

        // Case 3: short intent (< 80 bytes) cannot authorize a write; cleared on reopen.
        fs::write(d.join(NONCE_INTENT_NAME), &rec3[..17]).unwrap();
        {
            let ns = DurableNonceStore::open(&d).unwrap();
            assert!(!ns.recovered_intent());
            assert_eq!(ns.record_count(), 3);
            assert_eq!(ns.intent_len().unwrap(), 0);
        }

        // Case 4: conflicting intent against committed record fails closed.
        let bad = encode_nonce_record(&h3, &[0x99u8; 32], 2);
        fs::write(d.join(NONCE_INTENT_NAME), bad).unwrap();
        assert!(DurableNonceStore::open(&d).is_err());
        fs::write(d.join(NONCE_INTENT_NAME), []).unwrap();

        // Case 5: corrupt checksum in log fails closed.
        let orig = fs::read(d.join(NONCE_FILE_NAME)).unwrap();
        let mut bad_log = orig.clone();
        bad_log[5] ^= 0x01;
        fs::write(d.join(NONCE_FILE_NAME), &bad_log).unwrap();
        assert!(DurableNonceStore::open(&d).is_err());
        fs::write(d.join(NONCE_FILE_NAME), &orig).unwrap();

        // Case 6: duplicate record in log fails closed.
        let mut dup_log = orig.clone();
        let dup_rec = encode_nonce_record(&h1, &s1, 3);
        dup_log.extend_from_slice(&dup_rec);
        fs::write(d.join(NONCE_FILE_NAME), &dup_log).unwrap();
        assert!(DurableNonceStore::open(&d).is_err());

        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn private_file_mode_rejects_group_or_world_readable() {
        let d = temp_dir("perm");
        let p = d.join("pw");
        fs::write(&p, b"secret").unwrap();
        fs::set_permissions(&p, fs::Permissions::from_mode(0o644)).unwrap();
        assert!(UnlockSecret::load_passphrase_file(&p).is_err());
        fs::set_permissions(&p, fs::Permissions::from_mode(0o600)).unwrap();
        assert!(UnlockSecret::load_passphrase_file(&p).is_ok());
        let _ = fs::remove_dir_all(&d);
    }
}
