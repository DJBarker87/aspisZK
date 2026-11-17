//! Status: target not yet established.
//! Pre-release wallet core. There is deliberately no RPC or submission API:
//! HW-SPEC conflicts with the pinned deposit/upload/ciphertext interfaces.
//! See WALLET-DESIGN.md. Retain all generated notes securely before funding;
//! at-rest storage, compromised devices and device side channels are out of scope.
#![forbid(unsafe_code)]

pub mod envelope;
pub use envelope::*;
// This module explicitly implements the one-transaction carrier; no legacy
// transaction builders, lane state machines or relayers are imported.
#[path = "../../aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs"]
pub mod ciphertext_carrier;
pub mod delivery;
pub mod ledger;
pub mod notes;
pub mod spend;
pub mod terminal;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Failed,
    InvalidValue,
    InvalidAsset,
    InvalidCommitment,
    InvalidBinding,
    InvalidPublication,
    ReproofLimit,
    UnsupportedPinnedBroadcast,
}

/// The only production randomness implementation. The generic sampler is
/// crate-private so deterministic fixtures cannot be passed to the public API.
pub(crate) trait Random {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error>;
}
pub(crate) struct OsRandom;
impl Random for OsRandom {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error> {
        getrandom::fill(bytes).map_err(|_| Error::Failed)
    }
}

/// Explicit release blocker rather than a silently nonconforming upload path.
pub fn broadcast_supported() -> Result<(), Error> {
    Err(Error::UnsupportedPinnedBroadcast)
}

#[cfg(test)]
mod pinned_conflicts;
