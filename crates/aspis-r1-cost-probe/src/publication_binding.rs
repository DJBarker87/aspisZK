//! The binding between a payment request and the prover's public statement.
//! The public value is formed here, from the request payload and the late public statement of the
//! compilation, and handed to the publication entry. Written for extraction: no borrowed match
//! over a field of a larger value in the caller.
use aspis_statement::pool_v1::{
    pair_forest_semantic_terminal::r0::Public,
    pair_forest_trace::PoolV1PairForestMergedC1CompilationV1,
    PoolV1PairForestTerminalPaymentV1,
};
use crate::RealR1_client::{prove_for_publication_os, DurablePublicationError, Publication};

pub fn prove_payment_for_publication_os(
    payment: &PoolV1PairForestTerminalPaymentV1,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    directory: std::path::PathBuf,
    keys: [[u8; 32]; 8],
) -> Result<Publication, DurablePublicationError<std::io::Error, std::io::ErrorKind>> {
    // The shared semantic serializer appends fee_amount LE and the exact payout
    // key; prove_for_publication_os absorbs those bytes before its first challenge.
    let public = match payment {
        PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p) => Public::Transfer(p, &compiled.public_statement),
        PoolV1PairForestTerminalPaymentV1::Withdrawal(p) => Public::Withdrawal(p, &compiled.public_statement),
    };
    prove_for_publication_os(public, compiled, directory, keys)
}
