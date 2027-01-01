//! The error type of every fallible call in this crate.

use std::fmt;

/// Every way a call into `aspis-pay` can fail.
///
/// Variants that carry a `String` carry a human-readable message (the same text the CLI wallet
/// prints); the variant says what kind of failure happened, so callers branch on the variant.
///
/// ```
/// use aspis_pay::Error;
/// let e = Error::InsufficientFunds { needed: 30, largest_note: 20 };
/// assert!(matches!(e, Error::InsufficientFunds { .. }));
/// assert!(e.to_string().contains("30"));
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// An argument was rejected before anything was sent (bad address, amount out of range,
    /// conflicting options).
    InvalidInput(String),
    /// The store could not be read, written, locked or decrypted (wrong passphrase, tampered
    /// file, missing wallet).
    Store(String),
    /// The HTTP transport failed (connection, TLS, timeout). The URL is never included.
    Transport(String),
    /// The JSON-RPC endpoint answered with an error or an unexpected document.
    Rpc {
        /// JSON-RPC method name.
        method: String,
        /// What went wrong.
        detail: String,
    },
    /// A relayer, Kora gateway or cosigner refused or failed the request.
    Relayer(String),
    /// Every responsive relayer asked for more than the configured maximum fee.
    RelayerFeeAboveCap {
        /// Cheapest fee offered, in pool units.
        cheapest: u32,
        /// The configured cap, in pool units.
        cap: u32,
    },
    /// No relayer could be used and the operation does not fall back to self-submission.
    NoRelayer(String),
    /// No unspent note (or set of notes, when splitting is allowed) covers the amount and fee.
    InsufficientFunds {
        /// Amount plus fee, in pool units.
        needed: u64,
        /// Value of the largest spendable note, in pool units.
        largest_note: u64,
    },
    /// The wallet holds only viewing keys and cannot deposit or spend.
    WatchOnly,
    /// A withdrawal fee payer would be publicly linked to the destination and the caller did
    /// not acknowledge it ([`crate::WithdrawMode::PayFromWallet`]).
    LinkageNotAcknowledged(String),
    /// The pool has deposits newer than its latest checkpoint and none appeared within the
    /// waiting time; pass a checkpoint signer or wait longer.
    CheckpointPending {
        /// Seconds waited.
        waited_secs: u64,
    },
    /// A split payment was not approved; nothing was sent.
    SplitNotApproved,
    /// A split payment stopped part-way; nothing is resent automatically.
    SplitStopped(Box<crate::SplitStopReport>),
    /// An earlier split payment is unfinished; resume or abandon it first.
    SplitUnfinished {
        /// Units still to send.
        remaining: u64,
    },
    /// A payment was submitted but its outcome is not known yet. New payments stay blocked
    /// until a sync shows the input spent or its lane advanced.
    OutcomeUnknown(String),
    /// Proving or local proof verification failed.
    Proving(String),
    /// A signer refused or failed to sign.
    Signer(String),
    /// Chain data, a statement or a settlement did not match what the wallet expected.
    Protocol(String),
    /// A deposit was refused by the pool's on-chain deposit limits (paused, above single limit,
    /// above total cap, or invalid limits account).
    DepositLimitRefused(String),
    /// The operation is not available for this cluster or wallet kind.
    Unsupported(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::InvalidInput(s) => f.write_str(s),
            Error::Store(s) => f.write_str(s),
            Error::Transport(s) => f.write_str(s),
            Error::Rpc { method, detail } => write!(f, "RPC {method} {detail}"),
            Error::Relayer(s) => f.write_str(s),
            Error::RelayerFeeAboveCap { cheapest, cap } => write!(
                f,
                "every responsive relayer charges more than the maximum fee: cheapest {cheapest} > cap {cap} units"
            ),
            Error::NoRelayer(s) => f.write_str(s),
            Error::InsufficientFunds { needed, largest_note } => write!(
                f,
                "insufficient funds: need {needed} units (amount + fee), largest unspent note {largest_note}"
            ),
            Error::WatchOnly => {
                f.write_str("watch-only wallet (incoming viewing key) cannot build a spend or deposit")
            }
            Error::LinkageNotAcknowledged(s) => f.write_str(s),
            Error::CheckpointPending { waited_secs } => write!(
                f,
                "no pool checkpoint covers the note being spent yet (waited {waited_secs} s): lanes have uncheckpointed deposits; run keeper_v2, pass --keeper <bin>:<cfg>, raise the wait, or set a checkpoint payer (anyone may checkpoint)"
            ),
            Error::SplitNotApproved => f.write_str("split payment not approved; nothing was sent"),
            Error::SplitStopped(r) => write!(f, "split payment stopped at part {}: {}", r.stopped_at_part, r.error),
            Error::SplitUnfinished { remaining } => write!(
                f,
                "an earlier split payment is unfinished ({remaining} still to send); run resume-split or abandon-split first"
            ),
            Error::OutcomeUnknown(s) => f.write_str(s),
            Error::Proving(s) => f.write_str(s),
            Error::Signer(s) => f.write_str(s),
            Error::Protocol(s) => f.write_str(s),
            Error::DepositLimitRefused(s) => f.write_str(s),
            Error::Unsupported(s) => f.write_str(s),
        }
    }
}

impl std::error::Error for Error {}

impl From<String> for Error {
    fn from(s: String) -> Self {
        Error::Protocol(s)
    }
}

impl From<&str> for Error {
    fn from(s: &str) -> Self {
        Error::Protocol(s.to_string())
    }
}

/// `Result` with [`Error`].
pub type Result<T> = std::result::Result<T, Error>;

impl From<Error> for String {
    fn from(e: Error) -> Self {
        e.to_string()
    }
}
