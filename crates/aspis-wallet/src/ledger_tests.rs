//! Status: target not yet established. Real subprocess kills at each filesystem
//! effect in the pinned generic ledger. Fixtures have no funded keys; retained.
use super::*;
use aspis_prover::state_only_entropy::{
    DurableStateOnlyMaskNonceStore, NonceLedger, NonceLedgerFs,
};
use std::os::unix::fs::DirBuilderExt;
use std::{
    io,
    process::{Command, Stdio},
    time::{Duration, Instant},
};
struct KillFs {
    root: PathBuf,
    step: usize,
    kill_at: usize,
    count: std::sync::Arc<std::sync::atomic::AtomicUsize>,
}
impl KillFs {
    fn step(&mut self) {
        self.step += 1;
        self.count
            .store(self.step, std::sync::atomic::Ordering::SeqCst);
        if self.step == self.kill_at {
            fs::write(self.root.join("reached"), self.step.to_string()).unwrap();
            loop {
                std::thread::park();
            }
        }
    }
}
impl NonceLedgerFs for KillFs {
    type File = File;
    type Error = io::Error;
    type ErrorKind = io::ErrorKind;
    fn create_dir_all(&mut self) -> io::Result<()> {
        fs::create_dir_all(&self.root)?;
        self.step();
        Ok(())
    }
    fn is_dir(&mut self) -> io::Result<bool> {
        let v = self.root.is_dir();
        self.step();
        Ok(v)
    }
    fn not_a_directory(m: &'static str) -> io::Error {
        io::Error::other(m)
    }
    fn create_new(&mut self, name: &[u8; 69], mode: u32) -> io::Result<File> {
        let f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(mode)
            .open(self.root.join(std::str::from_utf8(name).unwrap()))?;
        self.step();
        Ok(f)
    }
    fn write_all(&mut self, f: &mut File, bytes: &[u8]) -> io::Result<()> {
        f.write_all(bytes)?;
        self.step();
        Ok(())
    }
    fn sync_file(&mut self, f: &File) -> io::Result<()> {
        f.sync_all()?;
        self.step();
        Ok(())
    }
    fn sync_dir(&mut self) -> io::Result<()> {
        File::open(&self.root)?.sync_all()?;
        self.step();
        Ok(())
    }
    fn error_kind(e: &io::Error) -> io::ErrorKind {
        e.kind()
    }
    fn already_exists(e: &io::Error) -> bool {
        e.kind() == io::ErrorKind::AlreadyExists
    }
}
#[test]
fn e2_kill_child() {
    let Ok(root) = std::env::var("WALLET3_KILL_ROOT") else {
        return;
    };
    let at = std::env::var("WALLET3_KILL_AT").unwrap().parse().unwrap();
    let mut store = NonceLedger::open_in(KillFs {
        root: root.into(),
        step: 0,
        kill_at: at,
        count: Default::default(),
    })
    .unwrap();
    assert!(store.reserve_fallible([1; 32], [2; 32]).unwrap());
    panic!("kill point not reached");
}
#[test]
fn e2_kill_every_ledger_step() {
    for step in 1..=8 {
        let root = std::env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("wallet3-kill-{}-{step}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
        let mut child = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "ledger::operational_tests::e2_kill_child",
                "--nocapture",
            ])
            .env("WALLET3_KILL_ROOT", &root)
            .env("WALLET3_KILL_AT", step.to_string())
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        let start = Instant::now();
        while !root.join("reached").exists() {
            if start.elapsed() > Duration::from_secs(10) {
                child.kill().unwrap();
                panic!("child did not reach step {step}");
            }
            assert!(child.try_wait().unwrap().is_none());
            std::thread::sleep(Duration::from_millis(10));
        }
        child.kill().unwrap();
        assert!(!child.wait().unwrap().success());
        let mut reopened = DurableStateOnlyMaskNonceStore::open(&root).unwrap();
        // No publication happened before any kill. After create_new, even an
        // empty/partial record permanently refuses a second reservation.
        assert_eq!(
            reopened.reserve_fallible([3; 32], [2; 32]).unwrap(),
            step < 3,
            "step {step}"
        );
    }
}
#[test]
fn e2_anchor_detects_older_backup_and_changed_record() {
    let root = std::env::temp_dir()
        .canonicalize()
        .unwrap()
        .join(format!("wallet3-anchor-{}", std::process::id()));
    fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
    let live = root.join("live");
    let old = root.join("older");
    fs::DirBuilder::new().mode(0o700).create(&live).unwrap();
    fs::DirBuilder::new().mode(0o700).create(&old).unwrap();
    let anchor = root.join("independent-anchor");
    assert!(DeviceLedger::open_anchored(&live, &anchor).is_err());
    DeviceLedger::provision_anchor(&anchor).unwrap();
    assert!(DeviceLedger::provision_anchor(&anchor).is_err());
    let ledger = DeviceLedger::open_anchored(&live, &anchor).unwrap();
    let mut store = DurableStateOnlyMaskNonceStore::open(&live).unwrap();
    assert!(store.reserve_fallible([1; 32], [2; 32]).unwrap());
    ledger.checked_path().unwrap();
    drop(ledger);
    // Restore is represented by another directory missing the recorded file;
    // never truncate or remove a real reservation even in the fixture.
    assert!(DeviceLedger::open_anchored(&old, &anchor).is_err());
    let bad = root.join("changed");
    fs::DirBuilder::new().mode(0o700).create(&bad).unwrap();
    let name = fs::read_dir(&live)
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .find(|n| n.to_str().unwrap().ends_with(".burn"))
        .unwrap();
    fs::write(bad.join(name), b"partial").unwrap();
    assert!(DeviceLedger::open_anchored(&bad, &anchor).is_err());
    assert!(DeviceLedger::open_anchored(&live, &anchor).is_ok());
}
#[test]
fn e2_sync_precedes_successful_reservation() {
    // Same real-effect adapter, with no kill. A success must have traversed
    // create, three writes, file sync, directory sync in that order.
    let root = std::env::temp_dir()
        .canonicalize()
        .unwrap()
        .join(format!("wallet3-sync-{}", std::process::id()));
    let count = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let mut store = NonceLedger::open_in(KillFs {
        root,
        step: 0,
        kill_at: usize::MAX,
        count: count.clone(),
    })
    .unwrap();
    assert!(store.reserve_fallible([1; 32], [2; 32]).unwrap());
    assert_eq!(count.load(std::sync::atomic::Ordering::SeqCst), 8);
}
