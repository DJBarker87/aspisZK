//! The public wallet API: builder, wallet handle, options and results.

use std::fmt;
use std::future::Future;
use std::path::PathBuf;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};

use serde_json::Value;
use zeroize::Zeroizing;

use crate::cluster::{Asset, Cluster, Deployment, TxFormat, NATIVE_SOL_MINT};
use crate::ctx::{Ctx, EventSink, Hooks, Opts};
use crate::engine;
use crate::error::{Error, Result};
use crate::events::Event;
use crate::signer::{Keypair, Signer};
use crate::store::{FileStore, MemoryStore, Store, Unlock, DEFAULT_PBKDF2_ROUNDS};
use crate::transport::HttpTransport;

// =============================================================================================
// Task: a runtime-agnostic future
// =============================================================================================

struct Shared<T> {
    value: Option<T>,
    waker: Option<Waker>,
}

/// A call running on its own thread. Await it under any executor, or pass it to [`block_on`].
///
/// ```
/// let t = aspis_pay::Task::spawn(|| 2 + 2);
/// assert_eq!(aspis_pay::block_on(t), 4);
/// ```
#[must_use = "a Task does nothing visible unless awaited"]
pub struct Task<T> {
    shared: Arc<Mutex<Shared<T>>>,
}

/// Stack size of call threads (proving runs on them).
const CALL_STACK_BYTES: usize = 64 << 20;

impl<T: Send + 'static> Task<T> {
    /// Run `f` on a new thread with a 64 MiB stack.
    pub fn spawn(f: impl FnOnce() -> T + Send + 'static) -> Self {
        let shared = Arc::new(Mutex::new(Shared { value: None, waker: None }));
        let s2 = shared.clone();
        let started = std::thread::Builder::new()
            .name("aspis-pay".into())
            .stack_size(CALL_STACK_BYTES)
            .spawn(move || {
                let v = f();
                let w = match s2.lock() {
                    Ok(mut s) => {
                        s.value = Some(v);
                        s.waker.take()
                    }
                    Err(_) => None,
                };
                if let Some(w) = w {
                    w.wake();
                }
            });
        if let Err(e) = started {
            panic!("aspis-pay: cannot start call thread: {e}");
        }
        Task { shared }
    }
}

impl<T> Future for Task<T> {
    type Output = T;
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<T> {
        let mut s = match self.shared.lock() {
            Ok(s) => s,
            Err(p) => p.into_inner(),
        };
        match s.value.take() {
            Some(v) => Poll::Ready(v),
            None => {
                s.waker = Some(cx.waker().clone());
                Poll::Pending
            }
        }
    }
}

/// Drive a future to completion on the current thread (no executor needed).
///
/// ```
/// assert_eq!(aspis_pay::block_on(async { 7 }), 7);
/// ```
pub fn block_on<F: Future>(fut: F) -> F::Output {
    struct ThreadWaker(std::thread::Thread);
    impl std::task::Wake for ThreadWaker {
        fn wake(self: Arc<Self>) {
            self.0.unpark();
        }
    }
    let waker = Waker::from(Arc::new(ThreadWaker(std::thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut fut = std::pin::pin!(fut);
    loop {
        if let Poll::Ready(v) = fut.as_mut().poll(&mut cx) {
            return v;
        }
        std::thread::park();
    }
}

// =============================================================================================
// Result documents
// =============================================================================================

macro_rules! document_type {
    ($(#[$m:meta])* $name:ident) => {
        $(#[$m])*
        #[derive(Clone, PartialEq)]
        pub struct $name(pub(crate) Value);

        impl $name {
            /// The JSON document, exactly as `cli_wallet_v2` prints it.
            pub fn document(&self) -> &Value {
                &self.0
            }
            /// Take the JSON document.
            pub fn into_document(self) -> Value {
                self.0
            }
        }
    };
}

macro_rules! debug_document {
    ($name:ident) => {
        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}({})", stringify!($name), self.0)
            }
        }
    };
}

fn s(v: &Value, k: &str) -> String {
    v[k].as_str().unwrap_or("").to_string()
}

document_type!(
    /// Public facts about a wallet: address, fingerprint, scheme, watch-only flag.
    WalletInfo
);
debug_document!(WalletInfo);
impl WalletInfo {
    /// Default receiving address (`aspis1...`).
    pub fn address(&self) -> String {
        s(&self.0, "address")
    }
    /// Address fingerprint, for reading aloud.
    pub fn fingerprint(&self) -> String {
        s(&self.0, "fingerprint")
    }
    /// Seed mode the wallet was created with (`random`, `solflare-password`, `signature-only`,
    /// `watch-only`).
    pub fn mode(&self) -> String {
        s(&self.0, "mode")
    }
    /// Whether the wallet holds only viewing keys.
    pub fn watch_only(&self) -> bool {
        self.0["watch_only"].as_bool().unwrap_or(false)
    }
}

document_type!(
    /// One receiving address and its index.
    AddressInfo
);
debug_document!(AddressInfo);
impl AddressInfo {
    /// The address (`aspis1...`).
    pub fn address(&self) -> String {
        s(&self.0, "address")
    }
    /// Address index (`index` or `issue_index`).
    pub fn index(&self) -> Option<u64> {
        self.0["index"].as_u64().or_else(|| self.0["issue_index"].as_u64())
    }
    /// Fingerprint of the address.
    pub fn fingerprint(&self) -> String {
        s(&self.0, "fingerprint")
    }
}

/// A balance per asset, in pool units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssetTotal {
    /// Asset id (1 = native SOL in the V2 pools).
    pub asset_id: u32,
    /// Spendable units.
    pub units: u64,
}

fn totals_of(display: &Value) -> Vec<AssetTotal> {
    display["totals"]
        .as_array()
        .map(|a| {
            a.iter()
                .filter_map(|t| {
                    let asset_id = t["asset"].as_u64()? as u32;
                    let units = t["value"].as_str().and_then(|v| v.parse().ok()).or_else(|| t["value"].as_u64())?;
                    Some(AssetTotal { asset_id, units })
                })
                .collect()
        })
        .unwrap_or_default()
}

document_type!(
    /// Result of [`Wallet::sync`].
    SyncReport
);
debug_document!(SyncReport);
impl SyncReport {
    /// Last finalized slot scanned.
    pub fn through_slot(&self) -> u64 {
        self.0["through_slot"].as_u64().unwrap_or(0)
    }
    /// Spendable totals after the sync.
    pub fn totals(&self) -> Vec<AssetTotal> {
        totals_of(&self.0["display"])
    }
}

document_type!(
    /// Result of [`Wallet::balance`] (from the last sync, no network access).
    Balance
);
debug_document!(Balance);
impl Balance {
    /// Spendable totals.
    pub fn totals(&self) -> Vec<AssetTotal> {
        totals_of(&self.0["display"])
    }
    /// Units of `asset_id` (0 when absent).
    pub fn units(&self, asset_id: u32) -> u64 {
        self.totals().iter().filter(|t| t.asset_id == asset_id).map(|t| t.units).sum()
    }
    /// Notes with their status (`spendable`, `spent`, `pending`...).
    pub fn notes(&self) -> Vec<Value> {
        self.0["display"]["notes"].as_array().cloned().unwrap_or_default()
    }
    /// Submissions whose outcome is not known yet.
    pub fn pending_spends(&self) -> u64 {
        self.0["pending_spends"].as_u64().unwrap_or(0)
    }
}

document_type!(
    /// Result of [`Wallet::deposit`].
    DepositReceipt
);
debug_document!(DepositReceipt);
impl DepositReceipt {
    /// Deposit transaction signature.
    pub fn signature(&self) -> String {
        s(&self.0, "signature")
    }
    /// Compute units consumed.
    pub fn compute_units(&self) -> Option<u64> {
        self.0["compute_units"].as_u64()
    }
    /// Lane the note went to.
    pub fn lane(&self) -> Option<u64> {
        self.0["lane"].as_u64()
    }
    /// Checkpoint sequence that covers the deposit, when [`DepositOptions::checkpoint`] ran.
    pub fn checkpoint_sequence(&self) -> Option<u64> {
        self.0["checkpoint"]["checkpoint_sequence"].as_u64()
    }
}

document_type!(
    /// Receipt of one settled transfer or withdrawal.
    PaymentReceipt
);
debug_document!(PaymentReceipt);
impl PaymentReceipt {
    /// Verification and settlement transaction signature.
    pub fn verify_signature(&self) -> Option<String> {
        self.0["verify_sig"].as_str().map(String::from)
    }
    /// Compute units of the verification and settlement transaction.
    pub fn verify_compute_units(&self) -> Option<u64> {
        self.0["verify_cu"].as_u64()
    }
    /// Relayer fee paid, in pool units.
    pub fn fee(&self) -> u64 {
        self.0["fee"].as_u64().unwrap_or(0)
    }
    /// Seconds spent proving.
    pub fn proof_seconds(&self) -> f64 {
        self.0["proof_seconds"].as_f64().unwrap_or(0.0)
    }
    /// Relayer or Kora gateway used (`None` for self-submission).
    pub fn relayer_used(&self) -> Option<String> {
        self.0["relayer_used"].as_str().map(String::from)
    }
    /// Transactions sent (stage, signature, compute units).
    pub fn transactions(&self) -> Vec<Value> {
        self.0["txs"].as_array().cloned().unwrap_or_default()
    }
}

/// Result of [`Wallet::pay`] and [`Wallet::withdraw`].
#[derive(Clone, Debug, PartialEq)]
pub enum PaymentOutcome {
    /// One note covered amount and fee.
    Single(PaymentReceipt),
    /// The payment was split into several parts, all settled.
    Split {
        /// Receipt of each part, in order.
        parts: Vec<PaymentReceipt>,
        /// The completion record (`split_result: "complete"`).
        summary: Value,
    },
}

impl PaymentOutcome {
    /// Receipts of every part (one for a single payment).
    pub fn receipts(&self) -> Vec<&PaymentReceipt> {
        match self {
            PaymentOutcome::Single(r) => vec![r],
            PaymentOutcome::Split { parts, .. } => parts.iter().collect(),
        }
    }
    /// Signature of the last settlement transaction.
    pub fn verify_signature(&self) -> Option<String> {
        self.receipts().last().and_then(|r| r.verify_signature())
    }
}

document_type!(
    /// Sent and received history ([`Wallet::history`]).
    History
);
debug_document!(History);
impl History {
    /// Received notes (deposits, payments, change excluded).
    pub fn incoming(&self) -> Vec<Value> {
        self.0["incoming"].as_array().cloned().unwrap_or_default()
    }
    /// Payments and withdrawals sent, with payee when known.
    pub fn outgoing(&self) -> Vec<Value> {
        self.0["outgoing"].as_array().cloned().unwrap_or_default()
    }
}

/// An exported viewing key. Treat it as secret: it reveals every note the wallet receives
/// (and, for a full viewing key, every spend).
#[derive(Clone)]
pub struct ViewingKey {
    key: Zeroizing<String>,
    doc: Value,
}

impl fmt::Debug for ViewingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ViewingKey").finish_non_exhaustive()
    }
}

impl ViewingKey {
    /// The key text (`aspisivk2:...` or `aspisfvk2:...`).
    pub fn expose(&self) -> &str {
        &self.key
    }
    /// Number of owner keys included.
    pub fn owners(&self) -> u64 {
        self.doc["owners"].as_u64().unwrap_or(0)
    }
    /// The public part of the export record (owner count, issue range), without the key.
    pub fn public_document(&self) -> Value {
        let mut d = self.doc.clone();
        if let Some(o) = d.as_object_mut() {
            o.remove("ivk");
            o.remove("fvk");
        }
        d
    }
}

document_type!(
    /// Relayer list in use ([`Wallet::relayers`]).
    RelayerList
);
debug_document!(RelayerList);
impl RelayerList {
    /// Relayer URLs, in order.
    pub fn urls(&self) -> Vec<String> {
        self.0["relayers"]
            .as_array()
            .map(|a| a.iter().filter_map(|v| v.as_str().map(String::from)).collect())
            .unwrap_or_default()
    }
    /// Whether the list was set for this wallet (otherwise the cluster default).
    pub fn custom(&self) -> bool {
        self.0["custom"].as_bool().unwrap_or(false)
    }
}

document_type!(
    /// A disclosure package proving one note's payee and amount against the chain.
    DisclosurePackage
);
debug_document!(DisclosurePackage);

document_type!(
    /// Result of [`verify_disclosure`].
    DisclosureVerification
);
debug_document!(DisclosureVerification);

document_type!(
    /// Any other JSON result (nonce log status, split journal, migration count...).
    Document
);
debug_document!(Document);

// =============================================================================================
// Options
// =============================================================================================

/// How a new wallet gets its keys.
#[derive(Clone)]
pub enum SeedMode {
    /// A fresh random master seed. Its 24-word backup phrase is returned once in
    /// [`Created::backup_phrase`].
    Random,
    /// Like `Random`, but `confirm` sees the phrase before anything is stored and can refuse.
    RandomConfirmed(Arc<dyn Fn(&str) -> Result<()> + Send + Sync>),
    /// Restore from a 24-word backup phrase.
    Phrase(Zeroizing<String>),
    /// Master seed from a Solana wallet's signature on the fixed wallet-key message and a
    /// password (Argon2id), as the browser wallet's Solflare + password mode.
    WalletPassword {
        /// The Solana wallet (any [`Signer`], e.g. a hardware wallet).
        signer: Arc<dyn Signer>,
        /// The password.
        password: Zeroizing<String>,
    },
    /// Retired mode: the Solana key's seed is the account seed (single address).
    SignatureOnly(Keypair),
    /// Watch-only wallet from an incoming (`aspisivk2:`) or full (`aspisfvk2:`) viewing key.
    ViewingKey(Zeroizing<String>),
}

impl fmt::Debug for SeedMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            SeedMode::Random => "Random",
            SeedMode::RandomConfirmed(_) => "RandomConfirmed",
            SeedMode::Phrase(_) => "Phrase(..)",
            SeedMode::WalletPassword { .. } => "WalletPassword(..)",
            SeedMode::SignatureOnly(_) => "SignatureOnly(..)",
            SeedMode::ViewingKey(_) => "ViewingKey(..)",
        })
    }
}

/// Result of [`WalletBuilder::create`].
#[derive(Clone, Debug)]
pub struct Created {
    /// Public facts of the new wallet.
    pub info: WalletInfo,
    /// The backup phrase of a new random wallet; shown once, never stored in plaintext.
    pub backup_phrase: Option<Zeroizing<String>>,
}

/// Options of [`Wallet::deposit`].
#[derive(Clone, Debug)]
pub struct DepositOptions {
    /// Amount in pool units (SOL pools: 1 unit = 1,000,000 lamports).
    pub units: u32,
    /// Lane (0-7); a random lane when `None`.
    pub lane: Option<u8>,
    /// Address index to receive the note (default: the next unused address).
    pub address_index: Option<u32>,
    /// SPL source token account (default: the payer's associated token account).
    pub source_token_account: Option<String>,
    /// Deposit cosigner URL for sponsored SPL deposits.
    pub cosigner: Option<String>,
    /// After the deposit, checkpoint the pool with the same payer if no checkpoint covers it
    /// yet (default `false`: the devnet and Edgenet pools run always-on keepers, and a payment
    /// waits for the checkpoint covering its note; see [`CheckpointPolicy`]). The payer funds
    /// the checkpoint account's rent.
    pub checkpoint: bool,
    /// Whether deposits append the per-pool limits PDA (`Auto` detects from on-chain ProgramData).
    pub deposit_limits: v2_browser_wallet::deposit_limits_v2::DepositLimitsMode,
}

impl DepositOptions {
    /// Deposit `units` with defaults.
    ///
    /// ```
    /// let o = aspis_pay::DepositOptions::units(25);
    /// assert!(!o.checkpoint);
    /// ```
    pub fn units(units: u32) -> Self {
        Self {
            units,
            lane: None,
            address_index: None,
            source_token_account: None,
            cosigner: None,
            checkpoint: false,
            deposit_limits: v2_browser_wallet::deposit_limits_v2::DepositLimitsMode::Auto,
        }
    }
}

/// Who submits a private transfer.
#[derive(Clone, Default)]
pub enum Submission {
    /// Probe the wallet's relayers and use the cheapest responsive one under the fee cap.
    #[default]
    Automatic,
    /// Probe these relayers instead of the wallet's list.
    Relayers(Vec<String>),
    /// A Kora gateway.
    Kora(String),
    /// Pay the network fees from this signer (links the signer to the payment's timing).
    SelfSubmit(Arc<dyn Signer>),
}

impl fmt::Debug for Submission {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Submission::Automatic => f.write_str("Automatic"),
            Submission::Relayers(r) => f.debug_tuple("Relayers").field(r).finish(),
            Submission::Kora(_) => f.write_str("Kora(..)"),
            Submission::SelfSubmit(s) => write!(f, "SelfSubmit({})", s.pubkey()),
        }
    }
}

/// How a withdrawal is submitted.
#[derive(Clone, Default)]
pub enum WithdrawMode {
    /// The cheapest responsive relayer under the fee cap; never falls back to a wallet payer.
    #[default]
    Automatic,
    /// Probe these relayers instead of the wallet's list.
    Relayers(Vec<String>),
    /// A Kora gateway.
    Kora(String),
    /// The destination pays the network fees itself; `signer` must be the destination key.
    DestinationPays(Arc<dyn Signer>),
    /// Another wallet pays the fees. That payer becomes publicly linked to the destination, so
    /// `acknowledge_linkage` must be `true` or the call fails with
    /// [`Error::LinkageNotAcknowledged`].
    PayFromWallet {
        /// Fee payer.
        payer: Arc<dyn Signer>,
        /// Explicit acknowledgement of the public payer-destination link.
        acknowledge_linkage: bool,
    },
}

impl fmt::Debug for WithdrawMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WithdrawMode::Automatic => f.write_str("Automatic"),
            WithdrawMode::Relayers(r) => f.debug_tuple("Relayers").field(r).finish(),
            WithdrawMode::Kora(_) => f.write_str("Kora(..)"),
            WithdrawMode::DestinationPays(s) => write!(f, "DestinationPays({})", s.pubkey()),
            WithdrawMode::PayFromWallet { payer, acknowledge_linkage } => {
                write!(f, "PayFromWallet({}, acknowledged={acknowledge_linkage})", payer.pubkey())
            }
        }
    }
}

/// What to do when no single note covers amount plus fee.
#[derive(Clone, Default)]
pub enum SplitPolicy {
    /// Plan a split and fail with [`Error::SplitNotApproved`] (the plan arrives as
    /// [`Event::SplitPlan`]); nothing is sent. The CLI's non-interactive behaviour.
    #[default]
    RequireApproval,
    /// Send split payments without asking. Each part pays its own fee and an observer sees
    /// several payments close together.
    Approve,
    /// Ask the callback with the plan view; `Ok(())` sends.
    Ask(Arc<dyn Fn(&Value) -> Result<()> + Send + Sync>),
    /// Never split: use one note or fail with [`Error::InsufficientFunds`].
    Never,
}

impl fmt::Debug for SplitPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            SplitPolicy::RequireApproval => "RequireApproval",
            SplitPolicy::Approve => "Approve",
            SplitPolicy::Ask(_) => "Ask(..)",
            SplitPolicy::Never => "Never",
        })
    }
}

/// How a payment gets a checkpoint covering recent deposits.
///
/// A payment proves its input note against the pool's latest checkpoint, so that checkpoint must
/// cover the note being spent; newer notes of other users do not matter. Until it does, the
/// wallet treats this as a wait state: it polls with backoff up to `wait_secs` (default 60) and
/// reports [`Event::CheckpointWaiting`]; the always-on demo keepers cover a deposit within
/// seconds. Checkpointing (`AS2C`) is permissionless: with `payer` set the wallet sends one
/// itself ([`Event::CheckpointSent`]), and a checkpoint landed first by someone else counts as
/// success. Only after the wait does the
/// call fail, with [`Error::CheckpointPending`].
#[derive(Clone)]
pub struct CheckpointPolicy {
    /// Fee payer for a checkpoint transaction.
    pub payer: Option<Arc<dyn Signer>>,
    /// Seconds to wait for a checkpoint when the wallet does not send one.
    pub wait_secs: u64,
    /// External keeper run (the CLI's `--keeper`), returning the keeper's JSON outcome.
    pub keeper: Option<Arc<dyn Fn() -> Result<Value> + Send + Sync>>,
}

impl Default for CheckpointPolicy {
    fn default() -> Self {
        Self { payer: None, wait_secs: 60, keeper: None }
    }
}

impl CheckpointPolicy {
    /// Wait up to 60 s for a checkpoint and, if none appears at once, send one from `payer`
    /// (checkpointing is permissionless). A checkpoint sent by someone else first counts as
    /// success.
    ///
    /// ```
    /// let k = std::sync::Arc::new(aspis_pay::Keypair::from_seed([1; 32]));
    /// let p = aspis_pay::CheckpointPolicy::checkpoint_if_needed(k);
    /// assert!(p.payer.is_some());
    /// ```
    pub fn checkpoint_if_needed(payer: Arc<dyn Signer>) -> Self {
        Self { payer: Some(payer), ..Self::default() }
    }
}

impl fmt::Debug for CheckpointPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CheckpointPolicy")
            .field("payer", &self.payer.as_ref().map(|p| p.pubkey()))
            .field("wait_secs", &self.wait_secs)
            .field("keeper", &self.keeper.is_some())
            .finish()
    }
}

/// Settings shared by payments and withdrawals.
#[derive(Clone, Debug, Default)]
pub struct SpendSettings {
    /// Maximum relayer fee in pool units for Automatic selection (default
    /// [`crate::DEFAULT_MAX_RELAYER_FEE`]).
    pub max_fee: Option<u32>,
    /// Require exactly this fee (fails if the chosen route charges something else).
    pub expect_fee: Option<u32>,
    /// Expiry window of the payment in slots (default 900).
    pub expiry_window: Option<u64>,
    /// Spend this note (commitment hex) instead of choosing one; disables splitting.
    pub note_commitment: Option<String>,
    /// Split behaviour.
    pub split: SplitPolicy,
    /// Checkpoint behaviour.
    pub checkpoint: CheckpointPolicy,
    /// Accept destination facts read over RPC when the relayer's `/account-facts` fails.
    pub allow_rpc_destination_facts: bool,
    /// Emit a `cli_profile` timing note.
    pub profile: bool,
}

/// Options of [`Wallet::pay`].
#[derive(Clone, Debug, Default)]
pub struct PayOptions {
    /// Submission route.
    pub submission: Submission,
    /// In Automatic mode, self-submit from this payer when no relayer is usable.
    pub fallback_payer: Option<Arc<dyn Signer>>,
    /// Shared settings.
    pub settings: SpendSettings,
}

/// Options of [`Wallet::withdraw`].
#[derive(Clone, Debug, Default)]
pub struct WithdrawOptions {
    /// Submission route.
    pub mode: WithdrawMode,
    /// Shared settings.
    pub settings: SpendSettings,
}

/// Options of [`Wallet::history`].
#[derive(Clone, Debug, Default)]
pub struct HistoryOptions {
    /// Candidate payees (`aspis1...` addresses, optionally followed by a label) used to name
    /// the recipient of each transfer; one per line, `#` comments allowed.
    pub payees: Option<String>,
}

// =============================================================================================
// Builder
// =============================================================================================

/// Configures and opens or creates a [`Wallet`].
///
/// ```
/// use aspis_pay::{Asset, Cluster, Unlock, Wallet};
/// let b = Wallet::builder()
///     .cluster(Cluster::Devnet, Asset::Sol)
///     .memory_store()
///     .unlock(Unlock::passphrase("pw").unwrap());
/// # let _ = b;
/// ```
#[derive(Clone)]
pub struct WalletBuilder {
    deployment: Deployment,
    relayers: Option<Vec<String>>,
    tx_format: TxFormat,
    store: Option<Arc<dyn Store>>,
    transport: Option<Arc<dyn HttpTransport>>,
    rpc_url: Option<Arc<Zeroizing<String>>>,
    events: Option<EventSink>,
    unlock: Option<Unlock>,
    kdf_rounds: u32,
    hooks: Hooks,
}

impl Default for WalletBuilder {
    fn default() -> Self {
        Self {
            deployment: Cluster::Devnet.deployment(Asset::Sol),
            relayers: None,
            tx_format: TxFormat::Ed25519,
            store: None,
            transport: None,
            rpc_url: None,
            events: None,
            unlock: None,
            kdf_rounds: DEFAULT_PBKDF2_ROUNDS,
            hooks: Hooks::default(),
        }
    }
}

impl fmt::Debug for WalletBuilder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WalletBuilder").field("deployment", &self.deployment).finish_non_exhaustive()
    }
}

impl WalletBuilder {
    /// Use a cluster preset (default: devnet SOL). For `Cluster::Custom`, `asset` is ignored and
    /// the custom relayer list is stored in the new wallet.
    pub fn cluster(mut self, cluster: Cluster, asset: Asset) -> Self {
        self.deployment = cluster.deployment(asset);
        self.tx_format = cluster.tx_format();
        self.relayers = match &cluster {
            Cluster::Custom { relayers, .. } => Some(relayers.clone()),
            _ => None,
        };
        self
    }

    /// Use an explicit deployment (Ed25519 transactions).
    pub fn deployment(mut self, d: Deployment) -> Self {
        self.tx_format = d.tx_format();
        self.deployment = d;
        self
    }

    /// RPC endpoint. Treat it as secret; the library never prints or stores it.
    pub fn rpc_url(mut self, url: impl Into<String>) -> Self {
        self.rpc_url = Some(Arc::new(Zeroizing::new(url.into())));
        self
    }

    /// Custom HTTP transport (default: [`crate::transport::UreqTransport`]).
    pub fn transport(mut self, t: impl HttpTransport + 'static) -> Self {
        self.transport = Some(Arc::new(t));
        self
    }

    /// Custom HTTP transport, shared.
    pub fn transport_arc(mut self, t: Arc<dyn HttpTransport>) -> Self {
        self.transport = Some(t);
        self
    }

    /// Store the wallet in `store`.
    pub fn store(mut self, store: impl Store + 'static) -> Self {
        self.store = Some(Arc::new(store));
        self
    }

    /// Store the wallet in `store`, shared.
    pub fn store_arc(mut self, store: Arc<dyn Store>) -> Self {
        self.store = Some(store);
        self
    }

    /// Store the wallet in a directory (created `0700`; interchangeable with `cli_wallet_v2`).
    pub fn file_store(self, dir: impl Into<PathBuf>) -> Result<Self> {
        Ok(self.store(FileStore::new(dir)?))
    }

    /// Keep the wallet in memory only.
    pub fn memory_store(self) -> Self {
        self.store(MemoryStore::new())
    }

    /// Secret that seals the wallet's identity in the store.
    pub fn unlock(mut self, unlock: Unlock) -> Self {
        self.unlock = Some(unlock);
        self
    }

    /// PBKDF2 rounds for a passphrase-sealed new wallet or rekey (default 200,000).
    pub fn kdf_rounds(mut self, rounds: u32) -> Self {
        self.kdf_rounds = rounds;
        self
    }

    /// Progress callback (called on the call's thread).
    pub fn on_event(mut self, f: impl Fn(&Event) + Send + Sync + 'static) -> Self {
        self.events = Some(Arc::new(f));
        self
    }

    /// Crash-test hooks for the CLI's recovery suites.
    #[cfg(feature = "test-hooks")]
    #[doc(hidden)]
    pub fn test_hooks(mut self, crash_at: Option<Arc<dyn Fn(&str) + Send + Sync>>, split_fail_part: Option<usize>) -> Self {
        self.hooks.crash_at = crash_at;
        self.hooks.split_fail_part = split_fail_part;
        self
    }

    fn ctx(&self) -> Result<Ctx> {
        let store = self.store.clone().ok_or_else(|| Error::InvalidInput("no store configured".into()))?;
        let net: Arc<dyn HttpTransport> = match &self.transport {
            Some(t) => t.clone(),
            None => default_transport()?,
        };
        Ok(Ctx { store, net, rpc_url: self.rpc_url.clone(), events: self.events.clone(), hooks: self.hooks.clone() })
    }

    fn base_opts(&self) -> Result<Opts> {
        let unlock = self.unlock.clone().ok_or_else(|| Error::InvalidInput("no unlock secret configured".into()))?;
        Ok(Opts { unlock: Some(unlock), ..Opts::default() })
    }

    /// Create a new wallet in an empty store.
    pub fn create(self, seed: SeedMode) -> Task<Result<(Wallet, Created)>> {
        Task::spawn(move || self.create_blocking(seed))
    }

    pub(crate) fn create_blocking(self, seed: SeedMode) -> Result<(Wallet, Created)> {
        let cx = self.ctx()?;
        if engine::store_has_wallet(&cx)? {
            return Err(Error::Store("this store already holds a wallet; open it instead".into()));
        }
        let d = &self.deployment;
        let mut o = self.base_opts()?;
        o.pool = Some(d.pool.to_string());
        o.mint = Some(d.mint.to_string());
        o.registry = Some(d.registry.to_string());
        o.verifier = Some(d.verifier.to_string());
        o.upload = Some(d.upload.to_string());
        o.token_program = d.token_program.map(|p| p.to_string());
        o.asset_id = d.asset_id.map(|a| a.to_string());
        o.unit = d.unit.map(|u| u.to_string());
        o.domain_hex = d.domain_hex.clone();
        o.expected_genesis = d.expected_genesis.clone();
        o.kdf_rounds = Some(self.kdf_rounds.to_string());
        match seed {
            SeedMode::Random => o.mode = Some("random".into()),
            SeedMode::RandomConfirmed(f) => {
                o.mode = Some("random".into());
                o.confirm_phrase = Some(f);
            }
            SeedMode::Phrase(p) => {
                o.mode = Some("random".into());
                o.phrase = Some(p);
            }
            SeedMode::WalletPassword { signer, password } => {
                o.mode = Some("solflare-password".into());
                o.key_signer = Some(signer);
                o.wallet_password = Some(password);
            }
            SeedMode::SignatureOnly(k) => {
                o.mode = Some("signature-only".into());
                o.key_signer = Some(Arc::new(k));
            }
            SeedMode::ViewingKey(k) => o.viewing_key = Some(k),
        }
        let (info, phrase) = engine::cmd_init(&cx, &o)?;
        let wallet = Wallet { inner: Arc::new(Inner { cx, base: self.base_opts()?, tx_format: self.tx_format, kdf_rounds: self.kdf_rounds }) };
        if let Some(r) = &self.relayers {
            wallet.inner.set_relayers(Some(r.clone()))?;
        }
        Ok((wallet, Created { info: WalletInfo(info), backup_phrase: phrase }))
    }

    /// Open the wallet in the store (checks the unlock secret).
    pub fn open(self) -> Task<Result<Wallet>> {
        Task::spawn(move || self.open_blocking())
    }

    /// Open without checking the unlock secret now; the first call fails if it is wrong. Saves
    /// one key-derivation pass for one-shot callers such as the CLI.
    pub fn open_deferred(self) -> Result<Wallet> {
        let cx = self.ctx()?;
        let base = self.base_opts()?;
        Ok(Wallet { inner: Arc::new(Inner { cx, base, tx_format: self.tx_format, kdf_rounds: self.kdf_rounds }) })
    }

    pub(crate) fn open_blocking(self) -> Result<Wallet> {
        let cx = self.ctx()?;
        let base = self.base_opts()?;
        engine::cmd_address(&cx, &base)?;
        Ok(Wallet { inner: Arc::new(Inner { cx, base, tx_format: self.tx_format, kdf_rounds: self.kdf_rounds }) })
    }
}

fn default_transport() -> Result<Arc<dyn HttpTransport>> {
    #[cfg(feature = "ureq-transport")]
    {
        Ok(Arc::new(crate::transport::UreqTransport::new()))
    }
    #[cfg(not(feature = "ureq-transport"))]
    {
        Err(Error::InvalidInput("no HTTP transport: enable feature `ureq-transport` or call WalletBuilder::transport".into()))
    }
}

// =============================================================================================
// Wallet
// =============================================================================================

pub(crate) struct Inner {
    pub(crate) cx: Ctx,
    pub(crate) base: Opts,
    pub(crate) tx_format: TxFormat,
    pub(crate) kdf_rounds: u32,
}

/// An open wallet. Cheap to clone; clones share the store and serialize on its lock.
#[derive(Clone)]
pub struct Wallet {
    pub(crate) inner: Arc<Inner>,
}

impl fmt::Debug for Wallet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Wallet").finish_non_exhaustive()
    }
}

fn spend_opts(base: &Opts, to: &str, units: u32, st: &SpendSettings) -> Opts {
    let mut o = base.clone();
    o.to = Some(to.to_string());
    o.amount = Some(units.to_string());
    o.max_fee = st.max_fee;
    o.expect_fee = st.expect_fee.map(|f| f.to_string());
    o.expiry_window = st.expiry_window.map(|w| w.to_string());
    o.note_commitment = st.note_commitment.clone();
    match &st.split {
        SplitPolicy::RequireApproval => {}
        SplitPolicy::Approve => o.approve_split = true,
        SplitPolicy::Ask(f) => o.approve = Some(f.clone()),
        SplitPolicy::Never => o.no_split = true,
    }
    o.checkpoint_payer = st.checkpoint.payer.clone();
    o.checkpoint_wait_secs = Some(st.checkpoint.wait_secs);
    o.keeper = st.checkpoint.keeper.clone();
    o.allow_rpc_destination = st.allow_rpc_destination_facts;
    o.profile = st.profile;
    o
}

impl Inner {
    fn require_network(&self) -> Result<()> {
        Cluster::require_ed25519(self.tx_format)
    }

    /// Refuse spending operations on a watch-only wallet before any network call.
    fn require_spending(&self) -> Result<()> {
        self.require_network()?;
        if self.info()?.watch_only() {
            return Err(Error::WatchOnly);
        }
        Ok(())
    }

    pub(crate) fn info(&self) -> Result<WalletInfo> {
        engine::cmd_address(&self.cx, &self.base).map(WalletInfo)
    }

    pub(crate) fn address(&self, index: u32) -> Result<AddressInfo> {
        let mut o = self.base.clone();
        o.index = Some(index.to_string());
        engine::cmd_address(&self.cx, &o).map(AddressInfo)
    }

    pub(crate) fn new_address(&self) -> Result<AddressInfo> {
        engine::cmd_new_address(&self.cx, &self.base).map(AddressInfo)
    }

    pub(crate) fn issue_address(&self) -> Result<AddressInfo> {
        engine::cmd_issue_address(&self.cx, &self.base).map(AddressInfo)
    }

    pub(crate) fn sync(&self) -> Result<SyncReport> {
        self.require_network()?;
        engine::cmd_scan(&self.cx, &self.base).map(SyncReport)
    }

    pub(crate) fn balance(&self) -> Result<Balance> {
        engine::cmd_balance(&self.cx, &self.base).map(Balance)
    }

    pub(crate) fn deposit(&self, payer: Arc<dyn Signer>, d: &DepositOptions) -> Result<DepositReceipt> {
        self.require_spending()?;
        let mut o = self.base.clone();
        o.payer = Some(payer.clone());
        o.amount = Some(d.units.to_string());
        o.lane = d.lane.map(|l| l.to_string());
        o.address = d.address_index.map(|a| a.to_string());
        o.source_ata = d.source_token_account.clone();
        o.cosigner = d.cosigner.clone();
        o.deposit_limits_mode = d.deposit_limits;
        let mut doc = engine::cmd_deposit(&self.cx, &o)?;
        if d.checkpoint {
            let mut c = self.base.clone();
            c.checkpoint_payer = Some(payer);
            c.checkpoint_wait_secs = Some(60);
            match engine::cmd_checkpoint(&self.cx, &c) {
                Ok(cp) => doc["checkpoint"] = cp,
                Err(e) => self.cx.note(format!("note: deposit settled; checkpoint not confirmed yet ({e})")),
            }
        }
        Ok(DepositReceipt(doc))
    }

    pub(crate) fn checkpoint(&self, policy: &CheckpointPolicy) -> Result<Document> {
        self.require_network()?;
        let mut o = self.base.clone();
        o.checkpoint_payer = policy.payer.clone();
        o.checkpoint_wait_secs = Some(policy.wait_secs);
        o.keeper = policy.keeper.clone();
        engine::cmd_checkpoint(&self.cx, &o).map(Document)
    }

    fn spend(&self, o: Opts, is_withdrawal: bool) -> Result<PaymentOutcome> {
        let parts: Arc<Mutex<Vec<PaymentReceipt>>> = Arc::new(Mutex::new(Vec::new()));
        let mut cx = self.cx.clone();
        let p2 = parts.clone();
        let user = self.cx.events.clone();
        cx.events = Some(Arc::new(move |e: &Event| {
            if let Event::SplitPartSettled { receipt, .. } = e {
                if let Ok(mut v) = p2.lock() {
                    v.push(PaymentReceipt(receipt.clone()));
                }
            }
            if let Some(u) = &user {
                u(e);
            }
        }));
        let doc = engine::cmd_spend(&cx, &o, is_withdrawal)?;
        if doc.get("split_result").is_some() {
            let parts = parts.lock().map(|v| v.clone()).unwrap_or_default();
            Ok(PaymentOutcome::Split { parts, summary: doc })
        } else {
            Ok(PaymentOutcome::Single(PaymentReceipt(doc)))
        }
    }

    pub(crate) fn pay(&self, to: &str, units: u32, p: &PayOptions) -> Result<PaymentOutcome> {
        self.require_spending()?;
        let mut o = spend_opts(&self.base, to, units, &p.settings);
        match &p.submission {
            Submission::Automatic => o.payer = p.fallback_payer.clone(),
            Submission::Relayers(r) => {
                o.relayer_entries = Some(r.clone());
                o.payer = p.fallback_payer.clone();
            }
            Submission::Kora(k) => o.kora = Some(k.clone()),
            Submission::SelfSubmit(s) => {
                o.self_submit = true;
                o.payer = Some(s.clone());
            }
        }
        self.spend(o, false)
    }

    pub(crate) fn withdraw(&self, destination: &str, units: u32, w: &WithdrawOptions) -> Result<PaymentOutcome> {
        if let WithdrawMode::PayFromWallet { payer, acknowledge_linkage: false } = &w.mode {
            if payer.pubkey().to_string() != destination {
                return Err(Error::LinkageNotAcknowledged(engine::WITHDRAWAL_LINKAGE_WARNING.to_string()
                    + " Set acknowledge_linkage to pay from this wallet anyway."));
            }
        }
        self.require_spending()?;
        let mut o = spend_opts(&self.base, destination, units, &w.settings);
        match &w.mode {
            WithdrawMode::Automatic => {}
            WithdrawMode::Relayers(r) => o.relayer_entries = Some(r.clone()),
            WithdrawMode::Kora(k) => o.kora = Some(k.clone()),
            WithdrawMode::DestinationPays(s) => {
                o.destination_pays = true;
                o.payer = Some(s.clone());
            }
            WithdrawMode::PayFromWallet { payer, acknowledge_linkage } => {
                o.self_submit = true;
                o.payer = Some(payer.clone());
                o.allow_withdrawal_self_submit = *acknowledge_linkage;
            }
        }
        self.spend(o, true)
    }

    pub(crate) fn resume_split(&self, settings: &SpendSettings, submission: &Submission) -> Result<PaymentOutcome> {
        self.require_spending()?;
        let mut o = spend_opts(&self.base, "", 0, settings);
        o.to = None;
        o.amount = None;
        match submission {
            Submission::Automatic => {}
            Submission::Relayers(r) => o.relayer_entries = Some(r.clone()),
            Submission::Kora(k) => o.kora = Some(k.clone()),
            Submission::SelfSubmit(s) => {
                o.self_submit = true;
                o.payer = Some(s.clone());
            }
        }
        let parts: Arc<Mutex<Vec<PaymentReceipt>>> = Arc::new(Mutex::new(Vec::new()));
        let mut cx = self.cx.clone();
        let p2 = parts.clone();
        let user = self.cx.events.clone();
        cx.events = Some(Arc::new(move |e: &Event| {
            if let Event::SplitPartSettled { receipt, .. } = e {
                if let Ok(mut v) = p2.lock() {
                    v.push(PaymentReceipt(receipt.clone()));
                }
            }
            if let Some(u) = &user {
                u(e);
            }
        }));
        let doc = engine::cmd_resume_split(&cx, &o)?;
        let parts = parts.lock().map(|v| v.clone()).unwrap_or_default();
        Ok(PaymentOutcome::Split { parts, summary: doc })
    }

    pub(crate) fn split_status(&self) -> Result<Document> {
        engine::cmd_split_status(&self.cx, &self.base).map(Document)
    }

    pub(crate) fn abandon_split(&self) -> Result<bool> {
        Ok(engine::cmd_abandon_split(&self.cx, &self.base)?["abandoned"].as_bool().unwrap_or(false))
    }

    pub(crate) fn history(&self, h: &HistoryOptions) -> Result<History> {
        let mut o = self.base.clone();
        o.payee_list = h.payees.clone();
        engine::cmd_history(&self.cx, &o).map(History)
    }

    pub(crate) fn export_ivk(&self, owners: Option<u32>) -> Result<ViewingKey> {
        let mut o = self.base.clone();
        o.owners = owners.map(|n| n.to_string());
        let doc = engine::cmd_export_ivk(&self.cx, &o)?;
        Ok(ViewingKey { key: Zeroizing::new(doc["ivk"].as_str().unwrap_or("").to_string()), doc })
    }

    pub(crate) fn export_fvk(&self, owners: Option<u32>) -> Result<ViewingKey> {
        let mut o = self.base.clone();
        o.owners = owners.map(|n| n.to_string());
        let doc = engine::cmd_export_fvk(&self.cx, &o)?;
        Ok(ViewingKey { key: Zeroizing::new(doc["fvk"].as_str().unwrap_or("").to_string()), doc })
    }

    pub(crate) fn set_relayers(&self, list: Option<Vec<String>>) -> Result<RelayerList> {
        let mut o = self.base.clone();
        match list {
            None => o.reset_default = true,
            Some(l) if l.is_empty() => o.clear = true,
            Some(l) => o.set = Some(l.join(",")),
        }
        engine::cmd_relayers(&self.cx, &o).map(RelayerList)
    }

    pub(crate) fn relayers(&self) -> Result<RelayerList> {
        engine::cmd_relayers(&self.cx, &self.base).map(RelayerList)
    }

    pub(crate) fn rekey(&self, new: Unlock) -> Result<Document> {
        let mut o = self.base.clone();
        o.new_unlock = Some(new);
        o.kdf_rounds = Some(self.kdf_rounds.to_string());
        engine::cmd_rekey(&self.cx, &o).map(Document)
    }

    pub(crate) fn migrate(&self, to: &str, p: &PayOptions) -> Result<Document> {
        self.require_spending()?;
        let mut o = spend_opts(&self.base, to, 0, &p.settings);
        o.amount = None;
        match &p.submission {
            Submission::Automatic => o.payer = p.fallback_payer.clone(),
            Submission::Relayers(r) => o.relayer_entries = Some(r.clone()),
            Submission::Kora(k) => o.kora = Some(k.clone()),
            Submission::SelfSubmit(s) => {
                o.self_submit = true;
                o.payer = Some(s.clone());
            }
        }
        engine::cmd_migrate(&self.cx, &o).map(Document)
    }

    pub(crate) fn nonce_status(&self) -> Result<Document> {
        engine::cmd_nonce_status(&self.cx, &self.base).map(Document)
    }

    pub(crate) fn disclose_payment(&self, signature: &str, payee_address: Option<&str>, payees: Option<String>) -> Result<DisclosurePackage> {
        let mut o = self.base.clone();
        o.signature = Some(signature.to_string());
        o.payee_address = payee_address.map(String::from);
        o.payee_list = payees;
        engine::cmd_disclose(&self.cx, &o).map(DisclosurePackage)
    }

    pub(crate) fn disclose_note(&self, commitment: &str, signature: &str) -> Result<DisclosurePackage> {
        let mut o = self.base.clone();
        o.note_commitment = Some(commitment.to_string());
        o.note_signature = Some(signature.to_string());
        engine::cmd_disclose(&self.cx, &o).map(DisclosurePackage)
    }
}

macro_rules! async_api {
    ($( $(#[$m:meta])* fn $name:ident(&self $(, $a:ident : $t:ty)*) -> $r:ty => [$($prep:stmt;)*] |$i:ident| $body:expr; )*) => {
        impl Wallet {
            $(
                $(#[$m])*
                pub fn $name(&self $(, $a: $t)*) -> Task<Result<$r>> {
                    $($prep)*
                    let $i = self.inner.clone();
                    Task::spawn(move || $body)
                }
            )*
        }
    };
}

impl Wallet {
    /// A builder (devnet SOL by default).
    pub fn builder() -> WalletBuilder {
        WalletBuilder::default()
    }
}

async_api! {
    /// Public facts of the wallet (offline).
    fn info(&self) -> WalletInfo => [] |i| i.info();
    /// Receiving address at `index` (offline).
    fn address(&self, index: u32) -> AddressInfo => [] |i| i.address(index);
    /// Hand out the next unused receiving address (offline).
    fn new_address(&self) -> AddressInfo => [] |i| i.new_address();
    /// Next address from the issue range; works in watch-only wallets (offline).
    fn issue_address(&self) -> AddressInfo => [] |i| i.issue_address();
    /// Scan the pool for new notes and spends, authenticating lanes and roots.
    fn sync(&self) -> SyncReport => [] |i| i.sync();
    /// Balance from the last sync (offline).
    fn balance(&self) -> Balance => [] |i| i.balance();
    /// Deposit from `payer` into this wallet (SOL or the pool's SPL mint). With
    /// [`DepositOptions::checkpoint`] the same payer checkpoints the pool afterwards.
    fn deposit(&self, payer: &(impl Signer + Clone + 'static), options: DepositOptions) -> DepositReceipt => [let payer: Arc<dyn Signer> = Arc::new(payer.clone());] |i| i.deposit(payer, &options);
    /// Deposit from a shared signer.
    fn deposit_with(&self, payer: Arc<dyn Signer>, options: DepositOptions) -> DepositReceipt => [] |i| i.deposit(payer, &options);
    /// Bring the pool's checkpoint up to date (permissionless when `policy.payer` is set).
    fn checkpoint(&self, policy: CheckpointPolicy) -> Document => [] |i| i.checkpoint(&policy);
    /// Pay `units` privately to an `aspis1...` address. Syncs first.
    fn pay(&self, to: &str, units: u32, options: PayOptions) -> PaymentOutcome => [let to = to.to_string();] |i| i.pay(&to, units, &options);
    /// Withdraw `units` to a Solana address (SOL) or token account (SPL). Syncs first.
    fn withdraw(&self, destination: &str, units: u32, options: WithdrawOptions) -> PaymentOutcome => [let d = destination.to_string();] |i| i.withdraw(&d, units, &options);
    /// Continue an interrupted split payment.
    fn resume_split(&self, settings: SpendSettings, submission: Submission) -> PaymentOutcome => [] |i| i.resume_split(&settings, &submission);
    /// The unfinished split payment's journal, if any (offline).
    fn split_status(&self) -> Document => [] |i| i.split_status();
    /// Discard an unfinished split payment's journal; returns whether there was one.
    fn abandon_split(&self) -> bool => [] |i| i.abandon_split();
    /// Sent and received history from scanned data (offline). Works for restored wallets.
    fn history(&self, options: HistoryOptions) -> History => [] |i| i.history(&options);
    /// Export the incoming viewing key (`owners` receiving addresses, default 64).
    fn export_incoming_viewing_key(&self, owners: Option<u32>) -> ViewingKey => [] |i| i.export_ivk(owners);
    /// Export the full viewing key (also detects spends).
    fn export_full_viewing_key(&self, owners: Option<u32>) -> ViewingKey => [] |i| i.export_fvk(owners);
    /// Relayers used in Automatic mode.
    fn relayers(&self) -> RelayerList => [] |i| i.relayers();
    /// Set the relayer list (`Some(vec![])` disables relayers, `None` restores the cluster
    /// default).
    fn set_relayers(&self, relayers: Option<Vec<String>>) -> RelayerList => [] |i| i.set_relayers(relayers);
    /// Re-seal the identity under a new unlock secret. Open the wallet again with the new secret.
    fn rekey(&self, new_unlock: Unlock) -> Document => [] |i| i.rekey(new_unlock);
    /// Move every spendable note to `to` (one transfer per note).
    fn migrate(&self, to: &str, options: PayOptions) -> Document => [let to = to.to_string();] |i| i.migrate(&to, &options);
    /// Audit the proving-nonce log.
    fn nonce_status(&self) -> Document => [] |i| i.nonce_status();
    /// Disclosure package for a payment this wallet sent.
    fn disclose_payment(&self, signature: &str, payee_address: Option<&str>, payees: Option<String>) -> DisclosurePackage => [let sig = signature.to_string(); let pa = payee_address.map(String::from);] |i| i.disclose_payment(&sig, pa.as_deref(), payees);
    /// Disclosure package for a note this wallet holds.
    fn disclose_note(&self, commitment: &str, signature: &str) -> DisclosurePackage => [let c = commitment.to_string(); let sg = signature.to_string();] |i| i.disclose_note(&c, &sg);
}

/// Verify a disclosure package against the chain (`tx_json` if given, otherwise fetched with
/// `getTransaction` from `rpc_url`). `pool` restricts the accepted pool program.
pub fn verify_disclosure(
    package_json: &str,
    tx_json: Option<Value>,
    rpc_url: Option<&str>,
    pool: Option<&str>,
    transport: Option<Arc<dyn HttpTransport>>,
) -> Task<Result<DisclosureVerification>> {
    let package = package_json.to_string();
    let rpc = rpc_url.map(|u| Arc::new(Zeroizing::new(u.to_string())));
    let pool = pool.map(String::from);
    Task::spawn(move || {
        let net = match transport {
            Some(t) => t,
            None => default_transport()?,
        };
        let cx = Ctx { store: Arc::new(MemoryStore::new()), net, rpc_url: rpc, events: None, hooks: Hooks::default() };
        let o = Opts { package: Some(package), tx_json, pool, ..Opts::default() };
        engine::cmd_verify_disclosure(&cx, &o).map(DisclosureVerification)
    })
}

/// Whether `mint` is the native-SOL mint.
pub fn is_native_sol(mint: &crate::Pubkey) -> bool {
    *mint == NATIVE_SOL_MINT
}

/// Inspect a pool's on-chain deposit-limits capability, current `ASDL` account, and vault balance.
pub fn read_deposit_limits(
    rpc_url: &str,
    pool: crate::Pubkey,
    mint: crate::Pubkey,
    mode: v2_browser_wallet::deposit_limits_v2::DepositLimitsMode,
    transport: Option<Arc<dyn HttpTransport>>,
) -> Task<Result<Document>> {
    let rpc = Some(Arc::new(Zeroizing::new(rpc_url.to_string())));
    Task::spawn(move || {
        let net = match transport {
            Some(t) => t,
            None => default_transport()?,
        };
        let cx = Ctx { store: Arc::new(MemoryStore::new()), net, rpc_url: rpc, events: None, hooks: Hooks::default() };
        engine::cmd_deposit_limits(&cx, pool, mint, mode).map(Document)
    })
}

/// Admin call: submit `AS2L` (SetDepositLimits) signed by the Pool program's upgrade authority.
///
/// `max_deposit` and `max_total` are in the pool mint's base units (lamports for native SOL);
/// `0` means no limit.
pub fn set_deposit_limits(
    rpc_url: &str,
    pool: crate::Pubkey,
    mint: crate::Pubkey,
    authority: Arc<dyn Signer>,
    paused: bool,
    max_deposit: u64,
    max_total: u64,
    transport: Option<Arc<dyn HttpTransport>>,
) -> Task<Result<Document>> {
    let rpc = Some(Arc::new(Zeroizing::new(rpc_url.to_string())));
    Task::spawn(move || {
        let net = match transport {
            Some(t) => t,
            None => default_transport()?,
        };
        let cx = Ctx { store: Arc::new(MemoryStore::new()), net, rpc_url: rpc, events: None, hooks: Hooks::default() };
        engine::cmd_set_deposit_limits(&cx, pool, mint, authority.as_ref(), paused, max_deposit, max_total)
            .map(Document)
    })
}

impl WalletBuilder {
    /// Audit the store's proving-nonce log without unlocking the wallet (blocking).
    pub fn nonce_status_blocking(&self) -> Result<Document> {
        engine::cmd_nonce_status(&self.ctx()?, &Opts::default()).map(Document)
    }

    #[cfg(feature = "test-hooks")]
    #[doc(hidden)]
    pub fn __test_try_reserve(&self, pair: Vec<u8>) -> Result<Value> {
        let o = Opts { pair: Some(pair), ..Opts::default() };
        engine::cmd_test_try_reserve(&self.ctx()?, &o)
    }

    #[cfg(feature = "test-hooks")]
    #[doc(hidden)]
    pub fn __test_crash_intent(&self) -> Result<Value> {
        engine::cmd_test_crash_intent(&self.ctx()?, &Opts::default())
    }
}

// Test-only commands for the CLI's nonce crash suites.
