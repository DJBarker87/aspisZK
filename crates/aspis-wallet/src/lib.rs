//! Status: target not yet established.
//! Pre-release wallet submission core. HW-SPEC section 10 governs deposits
//! and seed-derived uploads; release gates remain explicit.
//! See WALLET-DESIGN.md. Retain all generated notes securely before funding;
//! at-rest storage, compromised devices and device side channels are out of scope.
#![forbid(unsafe_code)]

pub mod quiet;
pub use quiet::install_silent_panic_hook;
pub mod envelope;
pub use envelope::*;
pub use aspis_pq_notes as pq_notes;
pub use aspis_pq_notes::{
    AddressError, ChangeNoteKey, EnvelopeError, PqAddress, PqWalletKeys, XWingDecapsulationKey,
    XWingPublicKey, ASC8_V2_TRANSFER_CARRIER_BYTES, ASC8_V2_WITHDRAWAL_CARRIER_BYTES,
    CHANGE_ENVELOPE_BYTES, RECIPIENT_ENVELOPE_BYTES,
};

pub fn validate_recipient_envelope_v2(payload: &[u8]) -> Result<(), Error> {
    aspis_pq_notes::validate_recipient_envelope(payload).map_err(|_| Error::InvalidBinding)
}

pub fn validate_change_envelope_v2(payload: &[u8]) -> Result<(), Error> {
    aspis_pq_notes::validate_change_envelope(payload).map_err(|_| Error::InvalidBinding)
}

// This module explicitly implements the one-transaction carrier; no legacy
// transaction builders, lane state machines or relayers are imported.
#[path = "../../aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs"]
pub mod ciphertext_carrier;
pub mod delivery;
pub mod deposit;
pub mod keeper;
#[cfg(not(target_arch = "wasm32"))] pub mod ledger;
pub mod native;
pub mod notes;
pub mod received;
pub mod session;
pub mod relayer;
pub mod spend;
pub mod submission;
pub mod transaction_v1;
pub mod terminal;
pub mod units;
pub mod upload;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Failed,
    TransactionV1Unsupported,
    TransactionV1Compile,
    TransactionV1TooLarge,
    TransactionV1TooManyKeys,
    TransactionV1LookupForbidden,
    InvalidValue,
    InvalidAsset,
    InvalidCommitment,
    InvalidBinding,
    InvalidPublication,
    ReproofLimit,
    ProverCallBudgetExceeded,
    SessionAllowance,
    OutputLaneUnprovisioned,
    UnsupportedPinnedBroadcast,
    /// The sealed ciphertexts of a prepared spend were already used by an earlier prover call.
    DeliveryConsumed,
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

/// Release remains blocked until every required path gate has complete evidence.
pub fn broadcast_supported() -> Result<(), Error> {
    Err(Error::UnsupportedPinnedBroadcast)
}

#[cfg(test)]
mod pinned_conflicts;

/// Maximum library prover entry calls authorized for one payment session.
pub const MAX_PROVER_CALLS_PER_PAYMENT_SESSION: u32 = 2;
pub(crate) fn validate_call_budget(calls: u32) -> Result<(), Error> {
    if calls > MAX_PROVER_CALLS_PER_PAYMENT_SESSION {
        return Err(Error::ProverCallBudgetExceeded);
    }
    if calls == 0 { return Err(Error::ReproofLimit); }
    Ok(())
}

// Browser seam (wasm32 only): the device-ledger type backed by a host callback instead of files.
#[cfg(target_arch = "wasm32")]
#[path = "ledger_browser.rs"]
pub mod ledger;
