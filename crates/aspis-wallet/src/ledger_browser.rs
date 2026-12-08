//! Browser-only ledger seam (wasm32). The host callback must commit before returning true.
use crate::Error;
use aspis_prover::state_only_hiding::{InMemoryStateOnlyMaskNonceStore, StateOnlyMaskNonceStore};
use std::cell::RefCell;

#[derive(Default)]
pub struct DeviceLedger {
    pub(crate) store: RefCell<BrowserNonceStore>,
}
pub enum BrowserNonceStore {
    Memory(InMemoryStateOnlyMaskNonceStore),
    Durable(fn(&[u8; 32], &[u8; 32]) -> bool),
}
impl Default for BrowserNonceStore {
    fn default() -> Self {
        Self::Memory(InMemoryStateOnlyMaskNonceStore::default())
    }
}
impl StateOnlyMaskNonceStore for BrowserNonceStore {
    fn reserve(&mut self, statement: [u8; 32], nonce: [u8; 32]) -> bool {
        match self {
            Self::Memory(store) => store.reserve(statement, nonce),
            Self::Durable(commit) => commit(&statement, &nonce),
        }
    }
}
impl DeviceLedger {
    pub fn with_reserver(commit: fn(&[u8; 32], &[u8; 32]) -> bool) -> Self {
        Self { store: RefCell::new(BrowserNonceStore::Durable(commit)) }
    }
    pub fn verify(&self) -> Result<(), Error> {
        Ok(())
    }
    /// The native ledger's path check has no meaning here; only the unused native `prove` body names it.
    pub(crate) fn checked_path(&self) -> Result<std::path::PathBuf, Error> {
        Err(Error::Failed)
    }
}
