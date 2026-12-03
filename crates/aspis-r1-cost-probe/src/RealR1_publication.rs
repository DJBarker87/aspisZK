//! Publication framing and retained public account selection.
use alloc::vec::Vec;
use aspis_prover::{
    state_only_entropy::{EntropySource, NonceLedger, NonceLedgerDirectory, NonceLedgerFs,
        OsEntropy, StateOnlyAttemptSecrets, StdFs},
    state_only_hiding::StateOnlyMaskNonceStore,
};
use aspis_statement::pool_v1::{
    pair_forest_semantic_terminal::r0::Public,
    pair_forest_trace::PoolV1PairForestMergedC1CompilationV1,
    encode_pool_v1_pair_verified_afterstate_v1, PoolV1PairVerifierTransportErrorV1,
    PoolV1PairVerifiedAfterstateV1,
};
use crate::{prover, transport::Variant, verifier::{Error, candidate::one_tx}};

pub struct Publication {
    pub proof: Vec<u8>,
    pub selected_account_index: usize,
    pub attempts: usize,
    pub audit: prover::MaskedFixtureAudit,
}

#[derive(Debug)]
pub enum PublicationError {
    Prover(Error),
    Afterstate(PoolV1PairVerifierTransportErrorV1),
    InvalidSuccessfulCount,
    PackedLength,
}

/// Owns public account keys and the entropy world; both survive each attempt.
pub struct PublicationSecrets<E: EntropySource> {
    keys: [[u8; 32]; 8],
    entered: usize,
    entropy: E,
}
impl<E: EntropySource> prover::AttemptSecretsProvider for PublicationSecrets<E> {
    fn attempt_secrets(&mut self, k: usize) -> Result<StateOnlyAttemptSecrets, Error> {
        assert_eq!(k, self.entered, "selected adapter callback order changed");
        let nonce = self.keys[k];
        self.entered += 1;
        match StateOnlyAttemptSecrets::generate_for_mask_nonce_with_entropy(nonce, &mut self.entropy) {
            Ok(value) => Ok(value),
            Err(_) => Err(Error::Entropy),
        }
    }
}

/// The caller must bind `public` to `compiled.public_statement`.
/// No reservation is made for a key whose attempt is never entered.
pub fn prove_for_publication<S: StateOnlyMaskNonceStore, E: EntropySource>(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    store: &mut S,
    entropy: E,
    keys: [[u8; 32]; 8],
) -> (Result<Publication, PublicationError>, E, usize) {
    let mut provider = PublicationSecrets { keys, entered: 0, entropy };
    #[cfg(not(feature = "release-quick"))]
    let mut check = prover::CoreCheck;
    #[cfg(feature = "release-quick")]
    let mut check = prover::NonDegenerateCheck;
    let result = prover::prove_masked_retrying_from_timed_with_digest(
        public, compiled, Variant::S2, prover::HostSha256, store, &mut provider, &mut check,
    );
    let entered = provider.entered;
    let entropy = provider.entropy;
    let publication = match result {
        Ok(result) => finish_publication(public, compiled, result, entered),
        Err(error) => Err(PublicationError::Prover(error)),
    };
    (publication, entropy, entered)
}

fn finish_publication(public: Public<'_>, compiled: &PoolV1PairForestMergedC1CompilationV1,
    result: prover::RetriedProof, entered: usize) -> Result<Publication, PublicationError> {
    if result.attempts == 0 || result.attempts > 8 || result.attempts != entered {
        return Err(PublicationError::InvalidSuccessfulCount);
    }
    let selected_account_index = result.attempts - 1;
    let body = match one_tx::pack(public, &result.proof, prover::HostSha256) {
        Ok(body) => body,
        Err(error) => return Err(PublicationError::Prover(error)),
    };
    match one_tx::verify_unobserved(public, &body, prover::HostSha256) {
        Ok(()) => {},
        Err(error) => return Err(PublicationError::Prover(error)),
    }
    if body.len() != one_tx::format::PROOF_BYTES {
        return Err(PublicationError::PackedLength);
    }
    let proof = match frame_for_publication(&compiled.public_statement.candidate_afterstate, &body) {
        Ok(proof) => proof,
        Err(error) => return Err(PublicationError::Afterstate(error)),
    };
    Ok(Publication { proof, selected_account_index, attempts: result.attempts, audit: result.audit })
}

/// Keep the ledger diagnostic on failure; a false reservation can be either
/// a reused nonce (no diagnostic) or an I/O error (the retained error kind).
#[derive(Debug)]
pub enum DurablePublicationError<E, K> {
    Open(E),
    Publication { error: PublicationError, last_error: Option<K>, entered: usize },
}

fn publish_with_ledger<F: NonceLedgerFs, E: EntropySource>(
    public: Public<'_>, compiled: &PoolV1PairForestMergedC1CompilationV1,
    mut store: NonceLedger<F>, entropy: E, keys: [[u8; 32]; 8],
) -> (Result<Publication, DurablePublicationError<F::Error, F::ErrorKind>>, E, usize) {
    let (result, entropy, entered) = prove_for_publication(public, compiled, &mut store, entropy, keys);
    let publication = match result {
        Ok(value) => Ok(value),
        Err(error) => Err(DurablePublicationError::Publication { error, last_error: store.last_error(), entered }),
    };
    (publication, entropy, entered)
}

pub fn prove_for_publication_durable<F: NonceLedgerFs,
    D: NonceLedgerDirectory<F, F::Error>, E: EntropySource>(
    public: Public<'_>, compiled: &PoolV1PairForestMergedC1CompilationV1,
    directory: D, entropy: E, keys: [[u8; 32]; 8],
) -> (Result<Publication, DurablePublicationError<F::Error, F::ErrorKind>>, E, usize) {
    let store = match NonceLedger::<F>::open(directory) {
        Ok(store) => store,
        Err(error) => return (Err(DurablePublicationError::Open(error)), entropy, 0),
    };
    publish_with_ledger(public, compiled, store, entropy, keys)
}

pub fn prove_for_publication_in<F: NonceLedgerFs, E: EntropySource>(
    public: Public<'_>, compiled: &PoolV1PairForestMergedC1CompilationV1,
    fs: F, entropy: E, keys: [[u8; 32]; 8],
) -> (Result<Publication, DurablePublicationError<F::Error, F::ErrorKind>>, E, usize) {
    let store = match NonceLedger::open_in(fs) {
        Ok(store) => store,
        Err(error) => return (Err(DurablePublicationError::Open(error)), entropy, 0),
    };
    publish_with_ledger(public, compiled, store, entropy, keys)
}

pub fn prove_for_publication_os(
    public: Public<'_>, compiled: &PoolV1PairForestMergedC1CompilationV1,
    directory: std::path::PathBuf, keys: [[u8; 32]; 8],
) -> Result<Publication, DurablePublicationError<std::io::Error, std::io::ErrorKind>> {
    let (result, _entropy, _entered) = prove_for_publication_durable::<StdFs, _, _>(
        public, compiled, directory, OsEntropy {}, keys);
    result
}

#[cfg(test)]
#[path = "RealR1_publication_tests.rs"]
mod tests;

/// The framing operation used by the entry, with the unchanged shared encoder.
pub(crate) fn frame_for_publication(afterstate: &PoolV1PairVerifiedAfterstateV1, body: &[u8])
    -> Result<Vec<u8>, PoolV1PairVerifierTransportErrorV1>
{
    let prefix = match encode_pool_v1_pair_verified_afterstate_v1(afterstate) {
        Ok(prefix) => prefix,
        Err(error) => return Err(error),
    };
    let mut proof = prefix.to_vec();
    proof.extend_from_slice(body);
    Ok(proof)
}
