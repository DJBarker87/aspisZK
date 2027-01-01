//! Blocking facade (feature `blocking`): the same calls as [`crate::Wallet`], returning results
//! directly instead of futures.
//!
//! ```no_run
//! use aspis_pay::{blocking, Unlock};
//! # fn main() -> Result<(), aspis_pay::Error> {
//! let w = blocking::Wallet::open(
//!     aspis_pay::Wallet::builder().file_store("w")?.unlock(Unlock::passphrase("pw")?),
//! )?;
//! println!("{}", w.info()?.address());
//! # Ok(()) }
//! ```

use std::sync::Arc;

use crate::wallet::*;
use crate::{block_on, Result, Signer, Unlock};

/// A wallet whose calls block the current thread until they finish.
#[derive(Clone, Debug)]
pub struct Wallet(pub crate::Wallet);

impl Wallet {
    /// Create a new wallet (see [`WalletBuilder::create`]).
    pub fn create(builder: WalletBuilder, seed: SeedMode) -> Result<(Self, Created)> {
        block_on(builder.create(seed)).map(|(w, c)| (Wallet(w), c))
    }

    /// Open an existing wallet (see [`WalletBuilder::open`]).
    pub fn open(builder: WalletBuilder) -> Result<Self> {
        block_on(builder.open()).map(Wallet)
    }

    /// The async wallet.
    pub fn as_async(&self) -> &crate::Wallet {
        &self.0
    }
}

macro_rules! blocking_api {
    ($( $(#[$m:meta])* fn $name:ident($($a:ident : $t:ty),*) -> $r:ty; )*) => {
        impl Wallet {
            $(
                $(#[$m])*
                pub fn $name(&self $(, $a: $t)*) -> Result<$r> {
                    block_on(self.0.$name($($a),*))
                }
            )*
        }
    };
}

blocking_api! {
    /// See [`crate::Wallet::info`].
    fn info() -> WalletInfo;
    /// See [`crate::Wallet::address`].
    fn address(index: u32) -> AddressInfo;
    /// See [`crate::Wallet::new_address`].
    fn new_address() -> AddressInfo;
    /// See [`crate::Wallet::issue_address`].
    fn issue_address() -> AddressInfo;
    /// See [`crate::Wallet::sync`].
    fn sync() -> SyncReport;
    /// See [`crate::Wallet::balance`].
    fn balance() -> Balance;
    /// See [`crate::Wallet::deposit_with`].
    fn deposit_with(payer: Arc<dyn Signer>, options: DepositOptions) -> DepositReceipt;
    /// See [`crate::Wallet::checkpoint`].
    fn checkpoint(policy: CheckpointPolicy) -> Document;
    /// See [`crate::Wallet::pay`].
    fn pay(to: &str, units: u32, options: PayOptions) -> PaymentOutcome;
    /// See [`crate::Wallet::withdraw`].
    fn withdraw(destination: &str, units: u32, options: WithdrawOptions) -> PaymentOutcome;
    /// See [`crate::Wallet::resume_split`].
    fn resume_split(settings: SpendSettings, submission: Submission) -> PaymentOutcome;
    /// See [`crate::Wallet::split_status`].
    fn split_status() -> Document;
    /// See [`crate::Wallet::abandon_split`].
    fn abandon_split() -> bool;
    /// See [`crate::Wallet::history`].
    fn history(options: HistoryOptions) -> History;
    /// See [`crate::Wallet::export_incoming_viewing_key`].
    fn export_incoming_viewing_key(owners: Option<u32>) -> ViewingKey;
    /// See [`crate::Wallet::export_full_viewing_key`].
    fn export_full_viewing_key(owners: Option<u32>) -> ViewingKey;
    /// See [`crate::Wallet::relayers`].
    fn relayers() -> RelayerList;
    /// See [`crate::Wallet::set_relayers`].
    fn set_relayers(relayers: Option<Vec<String>>) -> RelayerList;
    /// See [`crate::Wallet::rekey`].
    fn rekey(new_unlock: Unlock) -> Document;
    /// See [`crate::Wallet::migrate`].
    fn migrate(to: &str, options: PayOptions) -> Document;
    /// See [`crate::Wallet::nonce_status`].
    fn nonce_status() -> Document;
    /// See [`crate::Wallet::disclose_payment`].
    fn disclose_payment(signature: &str, payee_address: Option<&str>, payees: Option<String>) -> DisclosurePackage;
    /// See [`crate::Wallet::disclose_note`].
    fn disclose_note(commitment: &str, signature: &str) -> DisclosurePackage;
}
