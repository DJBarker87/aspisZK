//! Wallet storage: the [`Store`] trait, a file store and an in-memory store, and the encrypted
//! record formats the CLI wallet uses.
//!
//! A wallet keeps four objects in its store:
//!
//! | Object | Content | Format |
//! |---|---|---|
//! | `identity.enc` | key material | `ASID` v1: PBKDF2-HMAC-SHA256 (passphrase) or a raw 32-byte key, then the browser wallet's `opfs_seal_bytes` (ChaCha20-Poly1305) |
//! | `witness-store.enc` | notes, scan cursor, journals | `ASW3` v1, sealed under the wallet's change key and bound to `(owner, pool, mint)` |
//! | `nonces.v2.bin` | proving-nonce reservations | 80-byte records, browser format |
//! | `nonces.pending` | reservation intent | one 80-byte record or empty |
//!
//! Only `nonces.*` hold plaintext, and those hold statement hashes and public proving seeds, not
//! keys. [`FileStore`] writes these objects as `0600` files in a `0700` directory (on Unix) with
//! durable atomic replacement, so a store directory opens in either this library or
//! `cli_wallet_v2`. [`MemoryStore`] keeps them in memory and writes nothing.

use std::collections::{BTreeSet, HashMap};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};

use aspis_pq_notes::ChangeNoteKey;
use hmac::{Hmac, KeyInit as _, Mac as _};
use serde_json::Value;
use sha2::{Digest as _, Sha256};
use v2_browser_wallet::envelope_v2::{opfs_open_bytes, opfs_seal_bytes};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use crate::error::{Error, Result};

pub(crate) const IDENTITY_FILE: &str = "identity.enc";
pub(crate) const WITNESS_FILE: &str = "witness-store.enc";
const IDENTITY_MAGIC: [u8; 4] = *b"ASID";
const IDENTITY_VERSION: u8 = 1;
const IDENTITY_MODE_PASSPHRASE: u8 = 1;
const IDENTITY_MODE_STORE_KEY: u8 = 2;
/// PBKDF2 rounds used for passphrase-protected identities unless the caller chooses others.
pub const DEFAULT_PBKDF2_ROUNDS: u32 = 200_000;
/// Smallest accepted PBKDF2 round count.
pub const MIN_PBKDF2_ROUNDS: u32 = 100_000;
/// Largest accepted PBKDF2 round count.
pub const MAX_PBKDF2_ROUNDS: u32 = 5_000_000;
const KDF_SALT_BYTES: usize = 32;
const WITNESS_MAGIC: [u8; 4] = *b"ASW3";
const WITNESS_VERSION: u8 = 1;
const WITNESS_HEADER_BYTES: usize = 8;
const NONCE_FILE_NAME: &str = "nonces.v2.bin";
const NONCE_INTENT_NAME: &str = "nonces.pending";
const NONCE_RECORD_BYTES: usize = 80;

type HmacSha256 = Hmac<Sha256>;

// ============================================================================
// Store trait
// ============================================================================

/// An exclusive lock on a store, released when dropped.
pub struct StoreLock {
    _inner: Box<dyn std::any::Any + Send>,
}

impl StoreLock {
    /// Wrap the guard of a custom [`Store`] implementation.
    pub fn new<T: Send + 'static>(guard: T) -> Self {
        Self { _inner: Box::new(guard) }
    }
}

/// Named binary objects with durable writes and one exclusive lock.
///
/// Every write must be durable when the call returns (the nonce log relies on it to never reuse
/// a proving seed after a crash). [`Store::replace`] must be atomic: a reader sees the old or
/// the new bytes, never a mixture.
///
/// ```
/// use aspis_pay::store::{MemoryStore, Store};
/// let s = MemoryStore::new();
/// let _guard = s.lock().unwrap();
/// s.replace("a", b"one").unwrap();
/// s.write_at("a", 3, b"two").unwrap();
/// assert_eq!(&s.read("a").unwrap().unwrap()[..], b"onetwo");
/// s.truncate("a", 3).unwrap();
/// assert_eq!(&s.read("a").unwrap().unwrap()[..], b"one");
/// assert!(s.read("missing").unwrap().is_none());
/// ```
pub trait Store: Send + Sync {
    /// The whole object, or `None` when it does not exist.
    fn read(&self, name: &str) -> Result<Option<Zeroizing<Vec<u8>>>>;
    /// Atomically and durably replace (or create) an object.
    fn replace(&self, name: &str, bytes: &[u8]) -> Result<()>;
    /// Durably write `bytes` at `offset`, creating the object and extending it as needed.
    fn write_at(&self, name: &str, offset: u64, bytes: &[u8]) -> Result<()>;
    /// Durably truncate an object to `len` bytes (no-op when it does not exist).
    fn truncate(&self, name: &str, len: u64) -> Result<()>;
    /// Block until this caller holds the store's exclusive lock.
    fn lock(&self) -> Result<StoreLock>;
}

/// A store directory on the file system (the CLI wallet's layout).
///
/// On Unix the directory is created with mode `0700` and every file with mode `0600`; reading a
/// file that is group- or world-accessible fails. Locking uses an exclusive OS file lock on
/// `.lock`, which works between processes.
///
/// ```no_run
/// use aspis_pay::store::FileStore;
/// let store = FileStore::new("my-wallet").unwrap();
/// ```
#[derive(Clone, Debug)]
pub struct FileStore {
    dir: PathBuf,
}

impl FileStore {
    /// Open (creating if needed) the store directory `dir`.
    pub fn new(dir: impl Into<PathBuf>) -> Result<Self> {
        let dir = dir.into();
        ensure_private_dir(&dir)?;
        Ok(Self { dir })
    }

    /// The store directory.
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    fn path(&self, name: &str) -> Result<PathBuf> {
        if name.is_empty() || name.contains(['/', '\\']) || name.starts_with('.') {
            return Err(Error::Store(format!("invalid object name {name:?}")));
        }
        Ok(self.dir.join(name))
    }
}

fn store_err(what: &str, name: &str, e: std::io::Error) -> Error {
    Error::Store(format!("{what} {name}: {e}"))
}

#[cfg(unix)]
fn private_open_options() -> OpenOptions {
    use std::os::unix::fs::OpenOptionsExt;
    let mut o = OpenOptions::new();
    o.mode(0o600);
    o
}

#[cfg(not(unix))]
fn private_open_options() -> OpenOptions {
    OpenOptions::new()
}

#[cfg(unix)]
fn set_private_mode(path: &Path) -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(path, fs::Permissions::from_mode(0o600))
        .map_err(|e| Error::Store(format!("chmod 0600 {}: {e}", file_label(path))))
}

#[cfg(not(unix))]
fn set_private_mode(_path: &Path) -> Result<()> {
    Ok(())
}

fn file_label(path: &Path) -> String {
    path.file_name().and_then(|n| n.to_str()).unwrap_or("file").to_string()
}

/// Create `path` as a private directory (`0700` on Unix).
pub(crate) fn ensure_private_dir(path: &Path) -> Result<()> {
    let mut b = fs::DirBuilder::new();
    b.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        b.mode(0o700);
        b.create(path).map_err(|e| Error::Store(format!("mkdir {}: {e}", path.display())))?;
        fs::set_permissions(path, fs::Permissions::from_mode(0o700))
            .map_err(|e| Error::Store(format!("chmod 0700 {}: {e}", path.display())))?;
    }
    #[cfg(not(unix))]
    b.create(path).map_err(|e| Error::Store(format!("mkdir {}: {e}", path.display())))?;
    Ok(())
}

fn sync_dir(path: &Path) -> Result<()> {
    #[cfg(unix)]
    {
        let d = File::open(path).map_err(|e| Error::Store(format!("open dir {}: {e}", path.display())))?;
        d.sync_all().map_err(|e| Error::Store(format!("sync dir {}: {e}", path.display())))?;
    }
    #[cfg(not(unix))]
    let _ = path;
    Ok(())
}

/// Refuse a secret file that other users can read (`0600` or `0400` required on Unix).
pub fn check_private_file_mode(path: &Path, label: &str) -> Result<()> {
    let meta = fs::metadata(path).map_err(|_| Error::Store(format!("cannot stat {label}")))?;
    if !meta.is_file() {
        return Err(Error::Store(format!("{label} is not a regular file")));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = meta.permissions().mode() & 0o777;
        if mode & 0o077 != 0 {
            return Err(Error::Store(format!(
                "{label} permissions {mode:#o} are too broad (require 0600 or 0400)"
            )));
        }
    }
    Ok(())
}

impl Store for FileStore {
    fn read(&self, name: &str) -> Result<Option<Zeroizing<Vec<u8>>>> {
        let p = self.path(name)?;
        if !p.exists() {
            return Ok(None);
        }
        check_private_file_mode(&p, name)?;
        Ok(Some(Zeroizing::new(fs::read(&p).map_err(|e| store_err("read", name, e))?)))
    }

    fn replace(&self, name: &str, bytes: &[u8]) -> Result<()> {
        let p = self.path(name)?;
        let tmp = self.dir.join(format!(".{name}.tmp.{}", std::process::id()));
        let mut f = private_open_options()
            .create(true)
            .truncate(true)
            .write(true)
            .open(&tmp)
            .map_err(|e| store_err("open tmp for", name, e))?;
        f.write_all(bytes).map_err(|e| store_err("write tmp for", name, e))?;
        f.sync_all().map_err(|e| store_err("sync tmp for", name, e))?;
        drop(f);
        set_private_mode(&tmp)?;
        fs::rename(&tmp, &p).map_err(|e| store_err("rename", name, e))?;
        sync_dir(&self.dir)
    }

    fn write_at(&self, name: &str, offset: u64, bytes: &[u8]) -> Result<()> {
        use std::io::{Seek, SeekFrom};
        let p = self.path(name)?;
        let existed = p.exists();
        let mut f = private_open_options()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(&p)
            .map_err(|e| store_err("open", name, e))?;
        set_private_mode(&p)?;
        if !existed {
            sync_dir(&self.dir)?;
        }
        f.seek(SeekFrom::Start(offset)).map_err(|e| store_err("seek", name, e))?;
        f.write_all(bytes).map_err(|e| store_err("write", name, e))?;
        f.sync_all().map_err(|e| store_err("fsync", name, e))
    }

    fn truncate(&self, name: &str, len: u64) -> Result<()> {
        let p = self.path(name)?;
        if !p.exists() {
            return Ok(());
        }
        let f = OpenOptions::new().write(true).open(&p).map_err(|e| store_err("open", name, e))?;
        f.set_len(len).map_err(|e| store_err("truncate", name, e))?;
        f.sync_all().map_err(|e| store_err("fsync", name, e))
    }

    fn lock(&self) -> Result<StoreLock> {
        let p = self.dir.join(".lock");
        let f = private_open_options()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(&p)
            .map_err(|e| Error::Store(format!("open lock: {e}")))?;
        f.lock().map_err(|e| Error::Store(format!("lock store: {e}")))?;
        Ok(StoreLock::new(f))
    }
}

/// A store kept in process memory. Nothing is written to disk; the wallet is gone when the
/// store is dropped (keep the backup phrase).
///
/// ```
/// use aspis_pay::store::MemoryStore;
/// let s = MemoryStore::new();
/// let copy = s.clone(); // clones share the same objects
/// # let _ = copy;
/// ```
#[derive(Clone, Default)]
pub struct MemoryStore {
    inner: Arc<MemInner>,
}

#[derive(Default)]
struct MemInner {
    objects: Mutex<HashMap<String, Zeroizing<Vec<u8>>>>,
    locked: Mutex<bool>,
    cv: Condvar,
}

struct MemGuard(Arc<MemInner>);

impl Drop for MemGuard {
    fn drop(&mut self) {
        if let Ok(mut l) = self.0.locked.lock() {
            *l = false;
        }
        self.0.cv.notify_one();
    }
}

impl MemoryStore {
    /// An empty store.
    pub fn new() -> Self {
        Self::default()
    }

    fn objects(&self) -> Result<std::sync::MutexGuard<'_, HashMap<String, Zeroizing<Vec<u8>>>>> {
        self.inner.objects.lock().map_err(|_| Error::Store("memory store poisoned".into()))
    }
}

impl Store for MemoryStore {
    fn read(&self, name: &str) -> Result<Option<Zeroizing<Vec<u8>>>> {
        Ok(self.objects()?.get(name).cloned())
    }
    fn replace(&self, name: &str, bytes: &[u8]) -> Result<()> {
        self.objects()?.insert(name.to_string(), Zeroizing::new(bytes.to_vec()));
        Ok(())
    }
    fn write_at(&self, name: &str, offset: u64, bytes: &[u8]) -> Result<()> {
        let mut m = self.objects()?;
        let v = m.entry(name.to_string()).or_default();
        let off = usize::try_from(offset).map_err(|_| Error::Store("offset".into()))?;
        if v.len() < off + bytes.len() {
            v.resize(off + bytes.len(), 0);
        }
        v[off..off + bytes.len()].copy_from_slice(bytes);
        Ok(())
    }
    fn truncate(&self, name: &str, len: u64) -> Result<()> {
        if let Some(v) = self.objects()?.get_mut(name) {
            let len = usize::try_from(len).map_err(|_| Error::Store("length".into()))?;
            v.truncate(len);
        }
        Ok(())
    }
    fn lock(&self) -> Result<StoreLock> {
        let mut l = self.inner.locked.lock().map_err(|_| Error::Store("memory store poisoned".into()))?;
        while *l {
            l = self.inner.cv.wait(l).map_err(|_| Error::Store("memory store poisoned".into()))?;
        }
        *l = true;
        Ok(StoreLock::new(MemGuard(self.inner.clone())))
    }
}

// ============================================================================
// Unlock secret and PBKDF2
// ============================================================================

/// RFC 8018 PBKDF2-HMAC-SHA256 producing a 32-byte key.
fn pbkdf2_hmac_sha256_32(password: &[u8], salt: &[u8], rounds: u32) -> [u8; 32] {
    let mut prf = HmacSha256::new_from_slice(password).expect("HMAC accepts any key length");
    prf.update(salt);
    prf.update(&1u32.to_be_bytes());
    let mut u: [u8; 32] = prf.finalize().into_bytes().into();
    let mut t = u;
    for _ in 1..rounds.max(1) {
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

/// The secret that unlocks a wallet's `identity.enc`.
///
/// ```
/// use aspis_pay::Unlock;
/// assert!(Unlock::passphrase("correct horse").is_ok());
/// assert!(Unlock::passphrase("\n").is_err());
/// assert!(Unlock::store_key([0u8; 32]).is_err());
/// ```
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub enum Unlock {
    /// A passphrase, stretched with PBKDF2-HMAC-SHA256.
    Passphrase(Vec<u8>),
    /// A raw, non-zero 32-byte key (no stretching).
    StoreKey([u8; 32]),
}

impl std::fmt::Debug for Unlock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Unlock::Passphrase(_) => "Unlock::Passphrase(..)",
            Unlock::StoreKey(_) => "Unlock::StoreKey(..)",
        })
    }
}

impl Unlock {
    /// A passphrase; trailing newlines are removed and an empty passphrase is refused.
    pub fn passphrase(p: impl Into<Vec<u8>>) -> Result<Self> {
        let mut bytes = p.into();
        while bytes.ends_with(b"\n") || bytes.ends_with(b"\r") {
            bytes.pop();
        }
        if bytes.is_empty() {
            bytes.zeroize();
            return Err(Error::InvalidInput("passphrase must not be empty".into()));
        }
        Ok(Self::Passphrase(bytes))
    }

    /// A raw 32-byte store key; the all-zero key is refused.
    pub fn store_key(mut key: [u8; 32]) -> Result<Self> {
        if key == [0u8; 32] {
            key.zeroize();
            return Err(Error::InvalidInput("store key must not be all zeroes".into()));
        }
        Ok(Self::StoreKey(key))
    }

    /// Read a passphrase file (must be `0600`/`0400` on Unix).
    pub fn passphrase_file(path: &Path) -> Result<Self> {
        check_private_file_mode(path, "passphrase file")?;
        let raw = Zeroizing::new(
            fs::read(path).map_err(|_| Error::InvalidInput("failed to read passphrase file".into()))?,
        );
        Self::passphrase(raw.to_vec())
    }

    /// Read a 32-byte store key file (must be `0600`/`0400` on Unix).
    pub fn store_key_file(path: &Path) -> Result<Self> {
        check_private_file_mode(path, "store key file")?;
        let raw = Zeroizing::new(
            fs::read(path).map_err(|_| Error::InvalidInput("failed to read store key file".into()))?,
        );
        if raw.len() != 32 {
            return Err(Error::InvalidInput("store key file must be exactly 32 raw bytes".into()));
        }
        let mut key = [0u8; 32];
        key.copy_from_slice(&raw);
        Self::store_key(key)
    }

    fn mode_byte(&self) -> u8 {
        match self {
            Self::Passphrase(_) => IDENTITY_MODE_PASSPHRASE,
            Self::StoreKey(_) => IDENTITY_MODE_STORE_KEY,
        }
    }
}

// ============================================================================
// Identity and witness store sealing
// ============================================================================

fn identity_aad(mode: u8, kdf_meta: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(b"aspis:v2:cli-identity:header:v1");
    h.update([IDENTITY_VERSION, mode, 0, 0]);
    h.update(kdf_meta);
    let digest: [u8; 32] = h.finalize().into();
    let mut s = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    format!("aspis:v2:cli-identity:v1:{s}")
}

fn witness_aad(owner_hex: &str, pool: &str, mint: &str) -> String {
    format!("aspis:v2:cli-witness-store:v3:{owner_hex}:{pool}:{mint}")
}

pub(crate) fn seal_identity_bytes(identity_json: &[u8], secret: &Unlock, kdf_rounds: u32) -> Result<Vec<u8>> {
    let mode = secret.mode_byte();
    let (kdf_meta, mut raw_key) = match secret {
        Unlock::Passphrase(pw) => {
            if !(MIN_PBKDF2_ROUNDS..=MAX_PBKDF2_ROUNDS).contains(&kdf_rounds) {
                return Err(Error::InvalidInput(format!(
                    "kdf rounds {kdf_rounds} outside [{MIN_PBKDF2_ROUNDS}, {MAX_PBKDF2_ROUNDS}]"
                )));
            }
            let mut salt = [0u8; KDF_SALT_BYTES];
            getrandom::fill(&mut salt).map_err(|_| Error::Store("entropy failed for KDF salt".into()))?;
            let derived = pbkdf2_hmac_sha256_32(pw, &salt, kdf_rounds);
            let mut meta = Vec::with_capacity(KDF_SALT_BYTES + 4);
            meta.extend_from_slice(&salt);
            meta.extend_from_slice(&kdf_rounds.to_le_bytes());
            (meta, derived)
        }
        Unlock::StoreKey(k) => (Vec::new(), *k),
    };
    let wrap_key = ChangeNoteKey::from_bytes(raw_key);
    raw_key.zeroize();
    let aad = identity_aad(mode, &kdf_meta);
    let ct = opfs_seal_bytes(&wrap_key, &aad, identity_json)
        .map_err(|e| Error::Store(format!("identity seal failed: {e:?}")))?;
    let mut out = Vec::with_capacity(8 + kdf_meta.len() + ct.len());
    out.extend_from_slice(&IDENTITY_MAGIC);
    out.push(IDENTITY_VERSION);
    out.push(mode);
    out.extend_from_slice(&[0u8; 2]);
    out.extend_from_slice(&kdf_meta);
    out.extend_from_slice(&ct);
    Ok(out)
}

pub(crate) fn open_identity_bytes(raw: &[u8], secret: &Unlock) -> Result<Zeroizing<Vec<u8>>> {
    let e = |s: &str| Error::Store(s.to_string());
    if raw.len() < 8 {
        return Err(e("identity store truncated"));
    }
    if raw[0..4] != IDENTITY_MAGIC {
        return Err(e("identity store bad magic"));
    }
    if raw[4] != IDENTITY_VERSION {
        return Err(e("identity store unsupported version"));
    }
    let mode = raw[5];
    if raw[6..8] != [0, 0] {
        return Err(e("identity store non-zero reserved header"));
    }
    if mode != secret.mode_byte() {
        return Err(e("identity unlock mode mismatch"));
    }
    let (kdf_meta, ct, mut raw_key) = match (mode, secret) {
        (IDENTITY_MODE_PASSPHRASE, Unlock::Passphrase(pw)) => {
            let meta_end = 8 + KDF_SALT_BYTES + 4;
            if raw.len() <= meta_end {
                return Err(e("identity store truncated KDF header"));
            }
            let salt = &raw[8..8 + KDF_SALT_BYTES];
            let mut rb = [0u8; 4];
            rb.copy_from_slice(&raw[8 + KDF_SALT_BYTES..meta_end]);
            let rounds = u32::from_le_bytes(rb);
            if !(MIN_PBKDF2_ROUNDS..=MAX_PBKDF2_ROUNDS).contains(&rounds) {
                return Err(e("identity store KDF rounds out of range"));
            }
            let derived = pbkdf2_hmac_sha256_32(pw, salt, rounds);
            (&raw[8..meta_end], &raw[meta_end..], derived)
        }
        (IDENTITY_MODE_STORE_KEY, Unlock::StoreKey(k)) => (&raw[8..8], &raw[8..], *k),
        _ => return Err(e("identity unlock mode mismatch")),
    };
    let wrap_key = ChangeNoteKey::from_bytes(raw_key);
    raw_key.zeroize();
    let aad = identity_aad(mode, kdf_meta);
    let pt = opfs_open_bytes(&wrap_key, &aad, ct)
        .map_err(|_| e("identity authentication failed (wrong passphrase/key or tampered file)"))?;
    Ok(Zeroizing::new(pt))
}

pub(crate) fn seal_witness_store(
    doc: &Value,
    change_key: &ChangeNoteKey,
    owner: &str,
    pool: &str,
    mint: &str,
) -> Result<Vec<u8>> {
    let body = Zeroizing::new(serde_json::to_vec(doc).map_err(|e| Error::Store(format!("serialize store: {e}")))?);
    let aad = witness_aad(owner, pool, mint);
    let ct = opfs_seal_bytes(change_key, &aad, &body)
        .map_err(|e| Error::Store(format!("witness store seal failed: {e:?}")))?;
    let mut raw = Vec::with_capacity(WITNESS_HEADER_BYTES + ct.len());
    raw.extend_from_slice(&WITNESS_MAGIC);
    raw.push(WITNESS_VERSION);
    raw.extend_from_slice(&[0u8; 3]);
    raw.extend_from_slice(&ct);
    Ok(raw)
}

pub(crate) fn open_witness_store(
    raw: &[u8],
    change_key: &ChangeNoteKey,
    owner: &str,
    pool: &str,
    mint: &str,
) -> Result<Value> {
    let e = |s: &str| Error::Store(s.to_string());
    if raw.len() < WITNESS_HEADER_BYTES + 4 + 1 + 12 + 16 {
        return Err(e("witness store truncated"));
    }
    if raw[0..4] != WITNESS_MAGIC {
        return Err(e("witness store bad magic"));
    }
    if raw[4] != WITNESS_VERSION {
        return Err(e("witness store unsupported version"));
    }
    if raw[5..8] != [0, 0, 0] {
        return Err(e("witness store non-zero reserved header"));
    }
    let aad = witness_aad(owner, pool, mint);
    let pt = Zeroizing::new(
        opfs_open_bytes(change_key, &aad, &raw[WITNESS_HEADER_BYTES..])
            .map_err(|_| e("witness store authentication failed"))?,
    );
    let v: Value = serde_json::from_slice(&pt).map_err(|_| e("corrupt witness store JSON"))?;
    if v.get("version").and_then(Value::as_u64) != Some(3) {
        return Err(e("witness store payload version mismatch"));
    }
    if v.get("owner").and_then(Value::as_str) != Some(owner) {
        return Err(e("witness store owner mismatch"));
    }
    if v.get("pool").and_then(Value::as_str) != Some(pool) {
        return Err(e("witness store pool mismatch"));
    }
    if v.get("mint").and_then(Value::as_str) != Some(mint) {
        return Err(e("witness store mint mismatch"));
    }
    Ok(v)
}

// ============================================================================
// Two-phase durable nonce log (nonces.v2.bin + nonces.pending), browser format
// ============================================================================

fn record_checksum(first72: &[u8]) -> [u8; 8] {
    let digest: [u8; 32] = Sha256::digest(first72).into();
    let mut out = [0u8; 8];
    out.copy_from_slice(&digest[0..8]);
    out
}

pub(crate) fn encode_nonce_record(stmt_hash: &[u8; 32], seed: &[u8; 32], index: u64) -> [u8; NONCE_RECORD_BYTES] {
    let mut rec = [0u8; NONCE_RECORD_BYTES];
    rec[0..32].copy_from_slice(stmt_hash);
    rec[32..64].copy_from_slice(seed);
    rec[64..72].copy_from_slice(&index.to_le_bytes());
    let csum = record_checksum(&rec[0..72]);
    rec[72..80].copy_from_slice(&csum);
    rec
}

fn record_index(rec: &[u8]) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&rec[64..72]);
    u64::from_le_bytes(b)
}

pub(crate) fn validate_nonce_record(rec: &[u8], expected_index: u64) -> bool {
    rec.len() == NONCE_RECORD_BYTES
        && record_index(rec) == expected_index
        && rec[72..80] == record_checksum(&rec[0..72])
}

/// The proving-nonce reservation log. The caller holds the store lock.
pub(crate) struct NonceLog {
    store: Arc<dyn Store>,
    reservations: BTreeSet<([u8; 32], [u8; 32])>,
    record_count: u64,
    recovered_intent: bool,
    failed: bool,
}

impl NonceLog {
    /// Open the log, replaying a complete intent record and validating every record.
    pub(crate) fn open(store: Arc<dyn Store>) -> Result<Self> {
        let e = |s: String| Error::Store(s);
        let intent = store.read(NONCE_INTENT_NAME)?.map(|v| v.to_vec()).unwrap_or_default();
        if store.read(NONCE_FILE_NAME)?.is_none() {
            store.write_at(NONCE_FILE_NAME, 0, &[])?;
        }
        if intent.is_empty() {
            store.write_at(NONCE_INTENT_NAME, 0, &[])?;
        }
        if intent.len() > NONCE_RECORD_BYTES {
            return Err(e("damaged nonce intent".into()));
        }
        let mut recovered_intent = false;
        if intent.len() == NONCE_RECORD_BYTES {
            let idx = record_index(&intent);
            let at = idx
                .checked_mul(NONCE_RECORD_BYTES as u64)
                .ok_or_else(|| e("damaged nonce intent index".into()))?;
            if !validate_nonce_record(&intent, idx) {
                return Err(e("damaged nonce intent checksum".into()));
            }
            let log = store.read(NONCE_FILE_NAME)?.map(|v| v.to_vec()).unwrap_or_default();
            let log_len = log.len() as u64;
            if log_len < at || log_len > at + NONCE_RECORD_BYTES as u64 {
                return Err(e("damaged nonce intent position".into()));
            }
            if log_len - at == NONCE_RECORD_BYTES as u64 {
                let end = &log[at as usize..];
                if validate_nonce_record(end, idx) && end != intent.as_slice() {
                    return Err(e("conflicting nonce intent".into()));
                }
                if end != intent.as_slice() {
                    store.write_at(NONCE_FILE_NAME, at, &intent)?;
                }
            } else {
                // Never written, or a torn tail: replay the intent.
                store.write_at(NONCE_FILE_NAME, at, &intent)?;
            }
            recovered_intent = true;
        }
        let log = store.read(NONCE_FILE_NAME)?.map(|v| v.to_vec()).unwrap_or_default();
        if log.len() % NONCE_RECORD_BYTES != 0 {
            return Err(e("damaged nonce log length".into()));
        }
        let record_count = (log.len() / NONCE_RECORD_BYTES) as u64;
        let mut reservations = BTreeSet::new();
        for (idx, rec) in log.chunks_exact(NONCE_RECORD_BYTES).enumerate() {
            if !validate_nonce_record(rec, idx as u64) {
                return Err(e(format!("damaged nonce record at index {idx}")));
            }
            let mut stmt = [0u8; 32];
            let mut seed = [0u8; 32];
            stmt.copy_from_slice(&rec[0..32]);
            seed.copy_from_slice(&rec[32..64]);
            if !reservations.insert((stmt, seed)) {
                return Err(e(format!("duplicate nonce record at index {idx}")));
            }
        }
        if !intent.is_empty() {
            store.truncate(NONCE_INTENT_NAME, 0)?;
        }
        Ok(Self { store, reservations, record_count, recovered_intent, failed: false })
    }

    pub(crate) fn record_count(&self) -> u64 {
        self.record_count
    }

    pub(crate) fn recovered_intent(&self) -> bool {
        self.recovered_intent
    }

    pub(crate) fn log_len(&self) -> Result<u64> {
        Ok(self.store.read(NONCE_FILE_NAME)?.map(|v| v.len() as u64).unwrap_or(0))
    }

    pub(crate) fn intent_len(&self) -> Result<u64> {
        Ok(self.store.read(NONCE_INTENT_NAME)?.map(|v| v.len() as u64).unwrap_or(0))
    }

    /// Two-phase reservation: intent, log record, clear intent. `Ok(false)` when the pair is
    /// already reserved. Any I/O error poisons the handle.
    pub(crate) fn reserve(&mut self, stmt_hash: &[u8; 32], seed: &[u8; 32]) -> Result<bool> {
        if self.failed {
            return Err(Error::Store("reopen nonce store".into()));
        }
        let key = (*stmt_hash, *seed);
        if self.reservations.contains(&key) {
            return Ok(false);
        }
        self.failed = true;
        let idx = self.record_count;
        let at = idx
            .checked_mul(NONCE_RECORD_BYTES as u64)
            .ok_or_else(|| Error::Store("nonce store index overflow".into()))?;
        let rec = encode_nonce_record(stmt_hash, seed, idx);
        self.store.write_at(NONCE_INTENT_NAME, 0, &rec)?;
        self.store.write_at(NONCE_FILE_NAME, at, &rec)?;
        self.store.truncate(NONCE_INTENT_NAME, 0)?;
        self.reservations.insert(key);
        self.record_count += 1;
        self.failed = false;
        Ok(true)
    }

    /// Crash-test helper: write the intent record only.
    #[cfg(feature = "test-hooks")]
    pub(crate) fn write_intent_only(&mut self, stmt_hash: &[u8; 32], seed: &[u8; 32]) -> Result<()> {
        let rec = encode_nonce_record(stmt_hash, seed, self.record_count);
        self.store.write_at(NONCE_INTENT_NAME, 0, &rec)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tmpdir(tag: &str) -> PathBuf {
        let p = std::env::temp_dir().join(format!("aspis-pay-store-{tag}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&p);
        p
    }

    #[test]
    fn identity_round_trip_and_wrong_secret() {
        let pw = Unlock::passphrase("pw one").unwrap();
        let sealed = seal_identity_bytes(b"{\"a\":1}", &pw, MIN_PBKDF2_ROUNDS).unwrap();
        assert_eq!(&open_identity_bytes(&sealed, &pw).unwrap()[..], b"{\"a\":1}");
        assert!(open_identity_bytes(&sealed, &Unlock::passphrase("pw two").unwrap()).is_err());
        let mut bad = sealed.clone();
        let n = bad.len();
        bad[n - 1] ^= 1;
        assert!(open_identity_bytes(&bad, &pw).is_err());
        let key = Unlock::store_key([5u8; 32]).unwrap();
        assert!(open_identity_bytes(&sealed, &key).is_err());
        let sk = seal_identity_bytes(b"x", &key, 0).unwrap();
        assert_eq!(&open_identity_bytes(&sk, &key).unwrap()[..], b"x");
    }

    #[test]
    fn pbkdf2_matches_rfc7914_vector() {
        // RFC 7914 section 11: PBKDF2-HMAC-SHA256("passwd", "salt", 1), first 32 bytes.
        let k = pbkdf2_hmac_sha256_32(b"passwd", b"salt", 1);
        assert_eq!(
            k[..8],
            [0x55, 0xac, 0x04, 0x6e, 0x56, 0xe3, 0x08, 0x9f]
        );
    }

    fn nonce_cycle(store: Arc<dyn Store>) {
        let _g = store.lock().unwrap();
        let mut log = NonceLog::open(store.clone()).unwrap();
        assert!(log.reserve(&[1; 32], &[2; 32]).unwrap());
        assert!(!log.reserve(&[1; 32], &[2; 32]).unwrap());
        assert!(log.reserve(&[1; 32], &[3; 32]).unwrap());
        assert_eq!(log.record_count(), 2);
        // A complete intent with no log record is replayed on reopen.
        let rec = encode_nonce_record(&[4; 32], &[5; 32], 2);
        store.write_at(NONCE_INTENT_NAME, 0, &rec).unwrap();
        let mut log2 = NonceLog::open(store.clone()).unwrap();
        assert!(log2.recovered_intent());
        assert_eq!(log2.record_count(), 3);
        assert!(!log2.reserve(&[4; 32], &[5; 32]).unwrap());
        assert_eq!(log2.intent_len().unwrap(), 0);
        // A torn tail with a complete intent is repaired.
        let rec3 = encode_nonce_record(&[6; 32], &[7; 32], 3);
        store.write_at(NONCE_FILE_NAME, 240, &rec3[..40]).unwrap();
        store.write_at(NONCE_INTENT_NAME, 0, &rec3).unwrap();
        let log3 = NonceLog::open(store.clone()).unwrap();
        assert_eq!(log3.record_count(), 4);
        // A conflicting intent fails closed.
        let other = encode_nonce_record(&[8; 32], &[9; 32], 3);
        store.write_at(NONCE_INTENT_NAME, 0, &other).unwrap();
        assert!(NonceLog::open(store.clone()).is_err());
    }

    #[test]
    fn nonce_log_on_memory_and_file_stores() {
        nonce_cycle(Arc::new(MemoryStore::new()));
        let d = tmpdir("nonce");
        nonce_cycle(Arc::new(FileStore::new(&d).unwrap()));
        let _ = fs::remove_dir_all(&d);
    }

    #[cfg(unix)]
    #[test]
    fn file_store_modes() {
        use std::os::unix::fs::PermissionsExt;
        let d = tmpdir("modes");
        let s = FileStore::new(&d).unwrap();
        s.replace("x", b"1").unwrap();
        s.write_at("y", 0, b"2").unwrap();
        for n in ["x", "y"] {
            assert_eq!(fs::metadata(d.join(n)).unwrap().permissions().mode() & 0o777, 0o600);
        }
        assert_eq!(fs::metadata(&d).unwrap().permissions().mode() & 0o777, 0o700);
        fs::set_permissions(d.join("x"), fs::Permissions::from_mode(0o644)).unwrap();
        assert!(s.read("x").is_err());
        assert!(s.read("../x").is_err());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn memory_lock_is_exclusive() {
        let s = MemoryStore::new();
        let g = s.lock().unwrap();
        let s2 = s.clone();
        let t = std::thread::spawn(move || {
            let _g2 = s2.lock().unwrap();
            s2.replace("after", b"1").unwrap();
        });
        std::thread::sleep(std::time::Duration::from_millis(50));
        assert!(s.read("after").unwrap().is_none());
        drop(g);
        t.join().unwrap();
        assert!(s.read("after").unwrap().is_some());
    }
}
