//! Status: target not yet established. E2 operational trust boundary.
//! Provision exactly one private directory per device. Never redirect, share,
//! roll back, truncate or remove its contents. OS/admin compromise and backup
//! rollback cannot be ruled out by this API. The locked directory must remain
//! at the same path while a publication call runs (StdFs is path-based).
use crate::Error;
use fs2::FileExt;
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
use std::{
    fs::{self, File, OpenOptions},
    path::{Component, Path, PathBuf},
};

pub struct DeviceLedger {
    path: PathBuf,
    lock: File,
    #[cfg(unix)]
    identity: (u64, u64),
}
impl DeviceLedger {
    /// Opens an existing, explicitly provisioned directory. Does not create a
    /// fresh ledger as a fallback for missing state. Lock file is never removed.
    pub fn open(path: &Path) -> Result<Self, Error> {
        check_path(path)?;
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
        Ok(Self {
            path: path.to_owned(),
            lock,
            #[cfg(unix)]
            identity: (metadata.dev(), metadata.ino()),
        })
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
        // Keep the lock's ownership visibly live across the prover call.
        let _ = &self.lock;
        Ok(self.path.clone())
    }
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
