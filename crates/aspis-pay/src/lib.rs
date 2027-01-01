//! `aspis-pay`: private payments in the Aspis V2 pool on Solana.
//!
//! A [`Wallet`] holds post-quantum note keys in a [`Store`](store::Store), scans the pool,
//! deposits SOL or SPL tokens, pays other Aspis addresses privately (splitting across notes
//! when one note is not enough), withdraws to any Solana address, and rebuilds its history.
//! Proofs are STARKs generated locally by the pinned `aspis-r1-cost-probe` prover; settlement
//! goes through a relayer, a Kora gateway or the caller's own fee payer.
//!
//! Every [`Wallet`] method returns a [`Task`], a future that runs the call on its own thread,
//! so the library works under any executor (or none: see [`block_on`] and the `blocking`
//! feature). Network access goes through an [`HttpTransport`](transport::HttpTransport); signing
//! of Solana transactions through a [`Signer`].
//!
//! ```no_run
//! use aspis_pay::*;
//!
//! fn main() -> Result<()> {
//!     let payer = Keypair::from_file("payer.json".as_ref())?; // funded devnet key
//!     block_on(async {
//!         let (alice, _created) = Wallet::builder() // _created.backup_phrase: show once
//!             .cluster(Cluster::Devnet, Asset::Sol)
//!             .rpc_url("https://api.devnet.solana.com")
//!             .file_store("alice-wallet")? // or .memory_store(): nothing on disk
//!             .unlock(Unlock::passphrase("correct horse battery staple")?)
//!             .create(SeedMode::Random)
//!             .await?;
//!         alice.deposit(&payer, DepositOptions::units(60)).await?; // 0.06 SOL
//!         alice.pay("aspis1...", 25, PayOptions::default()).await?; // waits for the keeper's checkpoint
//!         alice.withdraw("<solana address>", 10, WithdrawOptions::default()).await?; // via relayer
//!         println!("{} units left", alice.balance().await?.units(1));
//!         Ok(())
//!     })
//! }
//! ```
#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod cluster;
mod ctx;
mod engine;
pub mod error;
pub mod events;
mod history;
pub mod signer;
pub mod store;
pub mod transport;
mod wallet;

#[cfg(feature = "blocking")]
pub mod blocking;

pub use cluster::{Asset, Cluster, Deployment, TxFormat};
pub use error::{Error, Result};
pub use events::{Event, Stage};
pub use signer::{Keypair, Signer};
pub use solana_program::pubkey::Pubkey;
pub use store::Unlock;
pub use v2_browser_wallet::deposit_limits_v2::DepositLimitsMode;
pub use wallet::*;

/// Report of a split payment that stopped part-way ([`Error::SplitStopped`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SplitStopReport {
    /// 1-based part where it stopped.
    pub stopped_at_part: usize,
    /// Error of that part.
    pub error: String,
    /// The stop record (`split_result: "stopped"`, settled and outcome-unknown parts, remaining
    /// amount).
    pub record: serde_json::Value,
}

/// Default maximum relayer fee, in pool units, for Automatic relayer selection.
pub const DEFAULT_MAX_RELAYER_FEE: u32 = engine::DEFAULT_MAX_RELAYER_FEE;

#[cfg(test)]
mod tests;
