// Status: target not yet established. No real prover work or transport.
mod support;
use aspis_wallet::{ledger::DeviceLedger, upload::RetainBase, Error};
use solana_program::pubkey::Pubkey;
use std::{os::unix::fs::DirBuilderExt, process::Command};
fn main() {
    if std::env::var_os("WALLET6_PANIC_CHILD").is_some() {
        aspis_wallet::install_silent_panic_hook(); // WALLET6 hook plant
        struct Panic;
        impl RetainBase for Panic {
            fn retain(&mut self, _: Pubkey, _: &[u8;32]) -> Result<(), Error> {
                panic!("forced panic inside PreparedSpend::prove retention boundary")
            }
        }
        let root = std::env::temp_dir().canonicalize().unwrap().join(format!("wallet6-panic-{}", std::process::id()));
        std::fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
        let ledger = DeviceLedger::open(&root).unwrap();
        let mut prepared = support::redemption(1, 1, 0, 2).unwrap();
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            prepared.prove(&ledger, Pubkey::new_from_array([88;32]), &mut Panic)
        }));
        std::process::exit(if outcome.is_err() { 73 } else { 74 });
    }
    let out = Command::new(std::env::current_exe().unwrap())
        .env("WALLET6_PANIC_CHILD", "1").output().unwrap();
    assert_eq!(out.status.code(), Some(73));
    assert!(out.stdout.is_empty(), "child stdout: {:?}", out.stdout);
    assert!(out.stderr.is_empty(), "child stderr: {:?}", out.stderr);
    println!("wallet6_quiet_panic: exit=73 stdout=0 stderr=0 PASS");
}
