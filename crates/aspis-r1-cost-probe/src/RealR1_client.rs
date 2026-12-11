//! Host-side proof-account caller selected in LOG D162.
#[cfg(feature = "full-check")]
use aspis_core::{digest::LegacyHashFn, Digest32, HashFn};
#[cfg(feature = "full-check")]
use aspis_prover::state_only_entropy::DurableStateOnlyMaskNonceStore;
use aspis_prover::{state_only_entropy::{StateOnlyAttemptSecrets, EntropySource, OsEntropy}, state_only_hiding::StateOnlyMaskNonceStore};
use aspis_statement::pool_v1::{
    pair_forest_semantic_terminal::r0::Public,
    pair_forest_trace::PoolV1PairForestMergedC1CompilationV1,
};
use crate::{prover::{self, RetriedProof}, transport::Variant, verifier::Error};

/// Request the public key of a retained proof account for each entered attempt.
/// The client keeps the keys, including rejected attempts, and uses the key at
/// `result.attempts - 1` for the published proof account. This function handles
/// public keys only; it never creates, funds, deletes or uploads an account.
///
/// Keys may be chosen after prior attempts. The supplied durable ledger is
/// shared across calls; duplicate keys fail closed, even after rejection.
/// Only the two private 32-byte seeds come from the OS (E1); reservation uses
/// the existing atomic, persistent ledger (E2). Errors and the eight-attempt
/// cap are exactly those of `prove_masked_retrying_with`.
#[cfg(feature = "full-check")]
pub fn prove_for_proof_accounts(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    hash: HashFn,
    nonce_store: &mut DurableStateOnlyMaskNonceStore,
    proof_account: impl FnMut(usize) -> [u8; 32],
) -> Result<RetriedProof, Error> {
    // pv-r3a: shell. The per-attempt secrets source is the named provider
    // `ProofAccountAttemptSecrets` (was a closure around `proof_account` handed to
    // `prover::prove_masked_retrying_with`, whose body is the two lines below with
    // that closure as the provider). `times` is declared last so that it is dropped
    // first and the caller's `proof_account` after it, as before
    // (evidence/pv-aspis-r3a-20261114/notes/02-prove_for_proof_accounts.md).
    let mut provider = ProofAccountAttemptSecrets { proof_account, entropy: OsEntropy {} };
    let mut times = prover::CheckTimesShell::default();
    prover::prove_masked_retrying_from_timed(public, compiled, Variant::S2, hash, nonce_store, &mut provider, &mut times.log)
}

/// pv-r3a: `prove_for_proof_accounts` without a hash argument and for any nonce store: the client entry at
/// `prover::HostSha256` (SHA-256, the function behind `aspis_prover::HOST_HASH`). With `nonce_store` a
/// `DurableStateOnlyMaskNonceStore` it does what `prove_for_proof_accounts(.., aspis_prover::HOST_HASH, ..)`
/// does, except for how the P_R1 check is run (below)
/// (evidence/pv-aspis-r3a-20261114/notes/15-pointer-free-entries.md).
/// pv-r4c: this is the entry of the client of record and it carries no telemetry: no `CheckTimesShell`, no
/// write to this thread's check-time store, no wall clock, no panic hook. Each attempt's P_R1 verdict is
/// `prover::NonDegenerateCheck` (two challenge components nonzero).
/// Until pv-r4c it owned a `CheckTimesShell` and called `prove_for_proof_accounts_sha256_timed`, which is kept
/// for the measurement tools and tests (evidence/pv-aspis-r4c-20261115/README.md).
pub fn prove_for_proof_accounts_sha256<S: StateOnlyMaskNonceStore, F: FnMut(usize) -> [u8; 32]>(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    nonce_store: &mut S,
    proof_account: F,
) -> Result<RetriedProof, Error> {
    let mut provider = ProofAccountAttemptSecrets { proof_account, entropy: OsEntropy {} };
    prove_for_proof_accounts_sha256_core(public, compiled, nonce_store, &mut provider)
}

/// pv-r4c: the client entry of record for an explicit key provider: the retry loop of R1 (variant S2) at
/// `prover::HostSha256` with the check `prover::NonDegenerateCheck`. No function pointer, no thread-local state, no
/// duration record: this is the form to translate. It differs from `prove_for_proof_accounts_sha256_timed`
/// only in the last argument.
pub fn prove_for_proof_accounts_sha256_core<S: StateOnlyMaskNonceStore, F: FnMut(usize) -> [u8; 32], E: EntropySource>(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    nonce_store: &mut S,
    provider: &mut ProofAccountAttemptSecrets<F, E>,
) -> Result<RetriedProof, Error> {
    let mut check = prover::NonDegenerateCheck;
    prover::prove_masked_retrying_from_timed_with_digest(public, compiled, Variant::S2, prover::HostSha256, nonce_store, provider, &mut check)
}

/// pv-r3a: the pointer-free client entry without thread-local state: the retry loop of R1 (variant S2) at
/// `prover::HostSha256` with the caller's key provider; the durations of the P_R1 checks are appended to
/// `times`. No function pointer, no closure, no concrete store type: this is the form to translate.
#[cfg(feature = "full-check")]
pub fn prove_for_proof_accounts_sha256_timed<S: StateOnlyMaskNonceStore, F: FnMut(usize) -> [u8; 32]>(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    nonce_store: &mut S,
    provider: &mut ProofAccountAttemptSecrets<F>,
    times: &mut prover::CheckTimesLog,
) -> Result<RetriedProof, Error> {
    prover::prove_masked_retrying_from_timed_with_digest(public, compiled, Variant::S2, prover::HostSha256, nonce_store, provider, times)
}

/// pv-r3a: the secrets provider of `prove_for_proof_accounts`. For every entered
/// attempt `k` it asks the caller's `proof_account` for that attempt's public key,
/// once, and draws the two private seeds from the OS for it; an OS failure or a
/// zero key is `Error::Entropy`.
pub struct ProofAccountAttemptSecrets<F: FnMut(usize) -> [u8; 32], E: EntropySource = OsEntropy> {
    pub entropy: E,
    pub proof_account: F,
}
impl<F: FnMut(usize) -> [u8; 32], E: EntropySource> prover::AttemptSecretsProvider for ProofAccountAttemptSecrets<F, E> {
    fn attempt_secrets(&mut self, k: usize) -> Result<StateOnlyAttemptSecrets, Error> {
        StateOnlyAttemptSecrets::generate_for_mask_nonce_with_entropy((self.proof_account)(k), &mut self.entropy).map_err(|_| Error::Entropy)
    }
}

/// pv-aspis-rw: first-order form of `prove_for_proof_accounts`, for callers
/// that fix the eight proof-account keys before proving. `nonces[k]` is the
/// public key of the proof account of attempt `k`. It behaves as
/// `prove_for_proof_accounts` does when given a `proof_account` that returns
/// `nonces[k]` and has no other effect: the same retry loop, the same
/// reservation in the durable ledger before any mask or salt is derived, the
/// same errors and the same eight-attempt cap; attempt `k` reads `nonces[k]`
/// only when it is entered, and its two private seeds are drawn from the OS at
/// that moment, as before. `prove_for_proof_accounts` itself is unchanged: it
/// asks its callback for a key only when an attempt is entered, which a
/// callback can observe, so it is not defined through this function
/// (evidence/pv-aspis-rewrite-20261111/notes/08-prove_for_proof_accounts.md).
#[cfg(feature = "full-check")]
pub fn prove_for_proof_account_nonces(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    hash: HashFn,
    nonce_store: &mut DurableStateOnlyMaskNonceStore,
    nonces: &[[u8; 32]; prover::ATTEMPT_CAP],
) -> Result<RetriedProof, Error> {
    // Shell: the check times of the call reach this thread's store when
    // `times` is dropped, as with every other public entry point.
    let mut times = prover::CheckTimesShell::default();
    prove_for_proof_account_nonces_timed(public, compiled, hash, nonce_store, nonces, &mut times.log)
}

/// pv-aspis-rw: `prove_for_proof_account_nonces` without thread-local state and
/// without a function-typed argument; the durations of the P_R1 checks are
/// appended to `times`.
#[cfg(feature = "full-check")]
#[inline(always)]
pub fn prove_for_proof_account_nonces_timed(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    hash: HashFn,
    nonce_store: &mut DurableStateOnlyMaskNonceStore,
    nonces: &[[u8; 32]; prover::ATTEMPT_CAP],
    times: &mut prover::CheckTimesLog,
) -> Result<RetriedProof, Error> {
    // pv-hashfn shell: the body is `prove_for_proof_account_nonces_timed_with_digest`.
    prove_for_proof_account_nonces_timed_with_digest(public, compiled, LegacyHashFn(hash), nonce_store, nonces, times)
}

/// pv-hashfn: `prove_for_proof_account_nonces_timed` with the hash as a `Digest32`
/// value (the former body). This is the form to translate: no function pointer,
/// no closure and no thread-local state.
/// pv-r3a: generic in the nonce store `S` (was the concrete `DurableStateOnlyMaskNonceStore`).
#[cfg(feature = "full-check")]
pub fn prove_for_proof_account_nonces_timed_with_digest<H: Digest32, S: StateOnlyMaskNonceStore>(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    hash: H,
    nonce_store: &mut S,
    nonces: &[[u8; 32]; prover::ATTEMPT_CAP],
    times: &mut prover::CheckTimesLog,
) -> Result<RetriedProof, Error> {
    let mut provider = ProofAccountNonces { nonces: *nonces };
    prover::prove_masked_retrying_from_timed_with_digest(public, compiled, Variant::S2, hash, nonce_store, &mut provider, times)
}

/// pv-aspis-rw: the secrets provider of `prove_for_proof_account_nonces`.
/// The retry loop calls it only for `k < ATTEMPT_CAP`.
#[cfg(feature = "full-check")]
struct ProofAccountNonces {
    nonces: [[u8; 32]; prover::ATTEMPT_CAP],
}
#[cfg(feature = "full-check")]
impl prover::AttemptSecretsProvider for ProofAccountNonces {
    fn attempt_secrets(&mut self, k: usize) -> Result<StateOnlyAttemptSecrets, Error> {
        StateOnlyAttemptSecrets::generate_for_mask_nonce(self.nonces[k]).map_err(|_| Error::Entropy)
    }
}

#[cfg(all(test, feature = "full-check"))]
#[path = "RealR1_client_tests.rs"]
mod tests;

#[path = "RealR1_publication.rs"]
pub mod publication;
pub use publication::{prove_for_publication, prove_for_publication_durable,
    prove_for_publication_in, prove_for_publication_os, Publication, PublicationError,
    DurablePublicationError};
