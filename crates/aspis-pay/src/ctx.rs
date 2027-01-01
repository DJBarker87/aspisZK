//! Per-call context (store, transport, RPC URL, event sink) and the engine's option set.

use std::sync::Arc;
use std::time::Duration;

use serde_json::Value;
use zeroize::Zeroizing;

use crate::error::{Error, Result};
use crate::events::Event;
use crate::signer::Signer;
use crate::store::{Store, Unlock};
use crate::transport::{HttpRequest, HttpTransport, Method};

/// Callback receiving progress events.
pub type EventSink = Arc<dyn Fn(&Event) + Send + Sync>;

/// External checkpoint runner (the CLI's `--keeper`): runs one keeper pass and returns its
/// JSON outcome document (`{"outcome": "finalized", "sequence": N}` etc.).
pub(crate) type KeeperFn = Arc<dyn Fn() -> Result<Value> + Send + Sync>;

/// Approval callback for split payments: receives the plan view; `Ok(())` sends the parts.
pub(crate) type ApproveFn = Arc<dyn Fn(&Value) -> Result<()> + Send + Sync>;

/// Backup-phrase confirmation callback, called before a new random wallet is stored.
pub(crate) type ConfirmPhraseFn = Arc<dyn Fn(&str) -> Result<()> + Send + Sync>;

/// Test hooks used by the CLI crash-recovery suites.
#[derive(Clone, Default)]
pub(crate) struct Hooks {
    #[cfg(feature = "test-hooks")]
    pub crash_at: Option<Arc<dyn Fn(&str) + Send + Sync>>,
    #[cfg(feature = "test-hooks")]
    pub split_fail_part: Option<usize>,
}

/// Everything a call needs besides its options.
#[derive(Clone)]
pub(crate) struct Ctx {
    pub store: Arc<dyn Store>,
    pub net: Arc<dyn HttpTransport>,
    pub rpc_url: Option<Arc<Zeroizing<String>>>,
    pub events: Option<EventSink>,
    pub hooks: Hooks,
}

impl Ctx {
    pub(crate) fn note(&self, text: String) {
        self.emit(Event::Note(text));
    }

    pub(crate) fn emit(&self, e: Event) {
        if let Some(f) = &self.events {
            f(&e);
        }
    }

    pub(crate) fn rpc_url(&self) -> Result<String> {
        self.rpc_url
            .as_ref()
            .map(|u| u.trim().to_string())
            .ok_or_else(|| Error::InvalidInput("no RPC URL configured".into()))
    }

    pub(crate) fn http(
        &self,
        url: &str,
        method: &str,
        content_type: Option<&str>,
        body: Option<&[u8]>,
        timeout_secs: u64,
    ) -> Result<(u16, Vec<u8>)> {
        let method = match method {
            "GET" => Method::Get,
            "POST" => Method::Post,
            other => return Err(Error::Transport(format!("unsupported HTTP method {other}"))),
        };
        let r = self
            .net
            .request(HttpRequest {
                method,
                url,
                content_type,
                body,
                timeout: Duration::from_secs(timeout_secs),
            })
            .map_err(Error::Transport)?;
        Ok((r.status, r.body))
    }

    #[cfg(feature = "test-hooks")]
    pub(crate) fn crash_at(&self, point: &str) {
        if let Some(f) = &self.hooks.crash_at {
            f(point);
        }
    }
}

/// Missing-option error, as the CLI reports it.
pub(crate) fn req<'a>(v: Option<&'a str>, flag: &str) -> Result<&'a str> {
    v.ok_or_else(|| Error::InvalidInput(format!("missing {flag}")))
}

/// Options of one engine call. Field names follow the CLI flags they come from.
#[derive(Clone, Default)]
pub(crate) struct Opts {
    // unlock secrets
    pub unlock: Option<Unlock>,
    pub new_unlock: Option<Unlock>,
    pub kdf_rounds: Option<String>,
    // init / restore
    pub pool: Option<String>,
    pub mint: Option<String>,
    pub registry: Option<String>,
    pub verifier: Option<String>,
    pub upload: Option<String>,
    pub token_program: Option<String>,
    pub asset_id: Option<String>,
    pub unit: Option<String>,
    pub domain_hex: Option<String>,
    pub expected_genesis: Option<String>,
    pub mode: Option<String>,
    pub viewing_key: Option<Zeroizing<String>>,
    pub phrase: Option<Zeroizing<String>>,
    pub key_signer: Option<Arc<dyn Signer>>,
    pub wallet_password: Option<Zeroizing<String>>,
    pub confirm_phrase: Option<ConfirmPhraseFn>,
    // addresses / keys
    pub index: Option<String>,
    pub owners: Option<String>,
    // deposit / spend
    pub payer: Option<Arc<dyn Signer>>,
    pub to: Option<String>,
    pub amount: Option<String>,
    pub lane: Option<String>,
    pub cosigner: Option<String>,
    pub source_ata: Option<String>,
    pub address: Option<String>,
    pub deposit_limits_mode: v2_browser_wallet::deposit_limits_v2::DepositLimitsMode,
    pub note_commitment: Option<String>,
    pub expect_fee: Option<String>,
    pub max_fee: Option<u32>,
    pub expiry_window: Option<String>,
    pub keeper: Option<KeeperFn>,
    pub checkpoint_payer: Option<Arc<dyn Signer>>,
    pub checkpoint_wait_secs: Option<u64>,
    /// `--relayer`, `--relayers` and `--relayers-file` entries in command-line order (each a
    /// URL or a comma/whitespace-separated list); `Some` even when empty overrides the store.
    pub relayer_entries: Option<Vec<String>>,
    pub kora: Option<String>,
    pub self_submit: bool,
    pub destination_pays: bool,
    pub confirm_withdrawal_link: bool,
    pub allow_withdrawal_self_submit: bool,
    pub allow_rpc_destination: bool,
    pub no_split: bool,
    pub approve_split: bool,
    pub approve: Option<ApproveFn>,
    // relayers command
    pub set: Option<String>,
    pub clear: bool,
    pub reset_default: bool,
    // history / disclosure
    pub payee_list: Option<String>,
    pub signature: Option<String>,
    pub payee_address: Option<String>,
    pub note_signature: Option<String>,
    pub package: Option<String>,
    pub tx_json: Option<Value>,
    /// Emit the `cli_profile` timing note after a payment.
    pub profile: bool,
    // test hooks
    pub pair: Option<Vec<u8>>,
}

impl Opts {
    pub(crate) fn unlock(&self) -> Result<Unlock> {
        self.unlock
            .clone()
            .ok_or_else(|| Error::InvalidInput("supply exactly one of --passphrase-file, --passphrase-env, or --store-key-file".into()))
    }
}
