#[cfg(feature="prover")]
pub mod cemit2_extraction_roots {
// Extraction driver only. Each body calls the original compiler entry once.
use aspis_statement::pool_v1::{
    pair_forest_trace::{self, PoolV1PairForestMergedC1CompilationV1, PoolV1PairForestPrivateTransferWitnessV1, PoolV1PairForestWithdrawalWitnessV1},
    pair_trace::PoolV1PairTraceErrorV1,
    pair_tree_profile::PoolV1PairLiveSnapshotV1,
    payment_relation::{PoolV1PrivateTransferPublicV1, PoolV1WithdrawalPublicV1, PoolV1PaymentRelationContextV1},
};
pub fn transfer(
    public: &PoolV1PrivateTransferPublicV1,
    witness: &PoolV1PairForestPrivateTransferWitnessV1,
    context: PoolV1PaymentRelationContextV1<'_>,
    snapshot: PoolV1PairLiveSnapshotV1,
) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
    pair_forest_trace::compile_pool_v1_pair_forest_private_transfer_merged_c1_v1(public, witness, context, snapshot)
}
pub fn withdrawal(
    public: &PoolV1WithdrawalPublicV1,
    witness: &PoolV1PairForestWithdrawalWitnessV1,
    context: PoolV1PaymentRelationContextV1<'_>,
    snapshot: PoolV1PairLiveSnapshotV1,
) -> Result<PoolV1PairForestMergedC1CompilationV1, PoolV1PairTraceErrorV1> {
    pair_forest_trace::compile_pool_v1_pair_forest_withdrawal_merged_c1_v1(public, witness, context, snapshot)
}

}
