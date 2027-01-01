//! Progress events delivered to the callback set with [`crate::WalletBuilder::on_event`].

use serde_json::Value;

/// Stage of a payment or withdrawal part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Stage {
    /// Reading the pool's lanes and checking the checkpoint.
    Preparing,
    /// Generating the STARK proof.
    Proving,
    /// Proof generated and checked locally.
    Proved,
    /// Uploading the proof (relayer, Kora or self-submission staging accounts).
    Uploading,
    /// Verification and settlement transaction sent.
    Settling,
    /// Settlement finalized and checked against the expected afterstate.
    Settled,
}

/// A progress event.
///
/// ```
/// use aspis_pay::Event;
/// let e = Event::Note("note: hello".into());
/// assert!(matches!(e, Event::Note(_)));
/// ```
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum Event {
    /// A human-readable notice or warning (privacy notes, linkage warnings, fallbacks).
    Note(String),
    /// Sync progress: new pool transactions fetched so far in this sync, out of `total`.
    Sync {
        /// Transactions processed so far.
        processed: u64,
        /// New transactions found by this sync.
        total: u64,
    },
    /// The pool has deposits newer than its latest checkpoint.
    CheckpointNeeded,
    /// A checkpoint transaction was sent by this wallet.
    CheckpointSent {
        /// Transaction signature.
        signature: String,
    },
    /// Waiting for someone to checkpoint the pool.
    CheckpointWaiting {
        /// Seconds waited so far.
        waited_secs: u64,
    },
    /// The pool is checkpointed at `sequence`.
    CheckpointReady {
        /// Checkpoint sequence.
        sequence: u64,
    },
    /// A payment part moved to a new stage.
    Payment {
        /// Stage reached.
        stage: Stage,
    },
    /// `migrate` moved one note; `receipt` is that transfer's payment receipt.
    MigratedNote {
        /// The transfer's receipt document.
        receipt: Value,
    },
    /// A split payment's plan (shown before approval).
    SplitPlan(Value),
    /// One part of a split payment settled; `receipt` is that part's payment receipt.
    SplitPartSettled {
        /// 1-based part number.
        part: usize,
        /// Number of parts.
        of: usize,
        /// The part's receipt document.
        receipt: Value,
    },
}
