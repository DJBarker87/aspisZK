//! Status: target not yet established. E2 operational trust boundary.
//! Provision exactly one private directory per device. Never redirect, share,
//! roll back, truncate or remove its contents. OS/admin compromise and backup
//! rollback cannot be ruled out by this API. The locked directory must remain
//! at the same path while a publication call runs (StdFs is path-based).
use crate::Error;
use fs2::FileExt;
use sha2::{Digest as _, Sha256};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
use std::{
    fs::{self, File, OpenOptions},
    path::{Component, Path, PathBuf},
};

pub struct DeviceLedger {
    path: PathBuf,
    lock: File,
    inventory: File,
    #[cfg(unix)]
    identity: (u64, u64),
}
impl DeviceLedger {
    /// Opens an existing, explicitly provisioned directory. Does not create a
    /// fresh ledger as a fallback for missing state. Lock file is never removed.
    pub fn open(path: &Path) -> Result<Self, Error> {
        let anchor = path.join("wallet.inventory");
        if !anchor.exists() {
            Self::provision_anchor(&anchor)?;
        }
        Self::open_anchored(path, &anchor)
    }
    /// Explicit one-time enrollment. Never use as recovery for a missing anchor.
    pub fn provision_anchor(anchor: &Path) -> Result<(), Error> {
        check_path(anchor.parent().ok_or(Error::Failed)?)?;
        let file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(anchor)
            .map_err(|_| Error::Failed)?;
        file.sync_all().map_err(|_| Error::Failed)?;
        File::open(anchor.parent().ok_or(Error::Failed)?)
            .and_then(|f| f.sync_all())
            .map_err(|_| Error::Failed)
    }
    /// Anchor must live in independently retained device state for rollback
    /// detection across restoration of the entire ledger directory. Enrol once,
    /// never restore both anchor and ledger from an older backup.
    pub fn open_anchored(path: &Path, anchor: &Path) -> Result<Self, Error> {
        check_path(path)?;
        check_path(anchor.parent().ok_or(Error::Failed)?)?;
        let metadata = fs::metadata(path).map_err(|_| Error::Failed)?;
        #[cfg(unix)]
        if metadata.permissions().mode() & 0o077 != 0 {
            return Err(Error::Failed);
        }
        let lock_path = path.join("wallet.lock");
        if let Ok(meta) = fs::symlink_metadata(&lock_path) {
            if !meta.is_file() || meta.file_type().is_symlink() {
                return Err(Error::Failed);
            }
        }
        let mut options = OpenOptions::new();
        options.read(true).write(true).create(true).truncate(false);
        #[cfg(unix)]
        options.mode(0o600);
        let lock = options.open(lock_path).map_err(|_| Error::Failed)?;
        lock.try_lock_exclusive().map_err(|_| Error::Failed)?;
        lock.sync_all().map_err(|_| Error::Failed)?;
        File::open(path)
            .and_then(|file| file.sync_all())
            .map_err(|_| Error::Failed)?;
        if let Ok(meta) = fs::symlink_metadata(anchor) {
            if !meta.is_file() || meta.file_type().is_symlink() {
                return Err(Error::Failed);
            }
        }
        let inventory = OpenOptions::new()
            .read(true)
            .append(true)
            .mode(0o600)
            .open(anchor)
            .map_err(|_| Error::Failed)?;
        inventory.try_lock_exclusive().map_err(|_| Error::Failed)?;
        inventory.sync_all().map_err(|_| Error::Failed)?;
        File::open(anchor.parent().ok_or(Error::Failed)?)
            .and_then(|f| f.sync_all())
            .map_err(|_| Error::Failed)?;
        let ledger = Self {
            path: path.to_owned(),
            lock,
            inventory,
            #[cfg(unix)]
            identity: (metadata.dev(), metadata.ino()),
        };
        ledger.checked_path()?;
        Ok(ledger)
    }
    /// Verify and sync the append-only inventory without proving or publication.
    pub fn verify(&self) -> Result<(), Error> {
        self.checked_path().map(|_| ())
    }
    pub(crate) fn checked_path(&self) -> Result<PathBuf, Error> {
        check_path(&self.path)?;
        #[cfg(unix)]
        {
            let meta = fs::metadata(&self.path).map_err(|_| Error::Failed)?;
            if (meta.dev(), meta.ino()) != self.identity || meta.permissions().mode() & 0o077 != 0 {
                return Err(Error::Failed);
            }
        }
        self.check_inventory()?;
        // Keep the lock's ownership visibly live across the prover call.
        let _ = &self.lock;
        Ok(self.path.clone())
    }
    fn check_inventory(&self) -> Result<(), Error> {
        // Read via cloned descriptor after rewind; writing always appends.
        use std::io::{Seek, SeekFrom};
        let mut f = self.inventory.try_clone().map_err(|_| Error::Failed)?;
        f.seek(SeekFrom::Start(0)).map_err(|_| Error::Failed)?;
        let mut old = Vec::new();
        f.read_to_end(&mut old).map_err(|_| Error::Failed)?;
        const WIDTH: usize = 69 + 8 + 32;
        if old.len() % WIDTH != 0 {
            return Err(Error::Failed);
        }
        let mut known = std::collections::BTreeMap::new();
        for record in old.chunks_exact(WIDTH) {
            let name = std::str::from_utf8(&record[..69]).map_err(|_| Error::Failed)?;
            if !valid_name(name) || known.insert(name.to_owned(), record.to_vec()).is_some() {
                return Err(Error::Failed);
            }
        }
        let mut current = std::collections::BTreeMap::new();
        for entry in fs::read_dir(&self.path).map_err(|_| Error::Failed)? {
            let entry = entry.map_err(|_| Error::Failed)?;
            let name = entry.file_name().into_string().map_err(|_| Error::Failed)?;
            if !name.ends_with(".burn") {
                continue;
            }
            let meta = fs::symlink_metadata(entry.path()).map_err(|_| Error::Failed)?;
            if !valid_name(&name) || !meta.is_file() || meta.file_type().is_symlink() {
                return Err(Error::Failed);
            }
            let data = fs::read(entry.path()).map_err(|_| Error::Failed)?;
            let mut record = name.as_bytes().to_vec();
            record.extend_from_slice(&(data.len() as u64).to_le_bytes());
            record.extend_from_slice(&Sha256::digest(&data));
            current.insert(name, record);
        }
        for (name, record) in &known {
            if current.get(name) != Some(record) {
                return Err(Error::Failed);
            }
        }
        for (name, record) in current {
            if !known.contains_key(&name) {
                f.write_all(&record).map_err(|_| Error::Failed)?;
            }
        }
        f.sync_all().map_err(|_| Error::Failed)?;
        Ok(())
    }
}
fn valid_name(name: &str) -> bool {
    name.len() == 69
        && name.ends_with(".burn")
        && name.as_bytes()[..64]
            .iter()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(b))
}
fn check_path(path: &Path) -> Result<(), Error> {
    if !path.is_absolute() {
        return Err(Error::Failed);
    }
    let mut current = PathBuf::new();
    for c in path.components() {
        match c {
            Component::RootDir | Component::Normal(_) => current.push(c.as_os_str()),
            _ => return Err(Error::Failed),
        }
        let meta = fs::symlink_metadata(&current).map_err(|_| Error::Failed)?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(Error::Failed);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e2_missing_ledger_is_not_recreated() {
        let missing = std::env::temp_dir().join(format!("wallet-missing-{}", std::process::id()));
        assert!(!missing.exists());
        assert!(DeviceLedger::open(&missing).is_err());
        assert!(!missing.exists());
    }
    #[test]
    fn e2_durable_reservation_global_and_partial() {
        use aspis_prover::state_only_entropy::DurableStateOnlyMaskNonceStore;
        let root = std::env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("wallet-reservation-{}", std::process::id()));
        let mut store = DurableStateOnlyMaskNonceStore::open(&root).unwrap();
        assert_eq!(store.reserve_fallible([1; 32], [2; 32]).unwrap(), true);
        drop(store);
        let mut reopened = DurableStateOnlyMaskNonceStore::open(&root).unwrap();
        assert_eq!(reopened.reserve_fallible([3; 32], [2; 32]).unwrap(), false);
        let name = fs::read_dir(&root)
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .file_name();
        let crash = root.with_extension("partial");
        fs::create_dir(&crash).unwrap();
        // Separate planted crash fixture, never truncate an existing reservation.
        fs::write(crash.join(name), b"partial").unwrap();
        let mut crashed = DurableStateOnlyMaskNonceStore::open(&crash).unwrap();
        assert_eq!(crashed.reserve_fallible([4; 32], [2; 32]).unwrap(), false);
    }
    #[test]
    fn e2_exclusive_lock_and_no_redirect() {
        let path = std::env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("wallet-ledger-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        #[cfg(unix)]
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
        let first = DeviceLedger::open(&path).unwrap();
        assert!(DeviceLedger::open(&path).is_err());
        DeviceLedger::provision_anchor(&path.join("other-anchor")).unwrap();
        assert!(DeviceLedger::open_anchored(&path, &path.join("other-anchor")).is_err());
        assert_eq!(first.checked_path().unwrap(), path);
        drop(first);
        #[cfg(unix)]
        {
            let link = path.with_extension("link");
            std::os::unix::fs::symlink(&path, &link).unwrap();
            assert!(DeviceLedger::open(&link).is_err());
            // Retain test directories: no key/ledger cleanup API exists.
        }
    }
}

#[cfg(test)]
#[path = "ledger_tests.rs"]
mod operational_tests;
