import R2LCompilePrivate

namespace PTOP.R2L.Compile
open Aeneas.Std ProverAspis
open aspis_statement.pool_v1
open pair_forest_semantic_terminal

theorem withdrawal_public_spec
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (t : pair_tree_profile.PoolV1PairLatePublicStatementV1) :
    withdrawal_public p t = Result.ok
      ({ variant := CompiledVariant.Withdrawal
         pool := p.pool
         deployment_domain := p.deployment_domain
         anchor := p.anchor_root
         nullifier := p.nullifier
         asset_id := p.asset_id
         recipient := none
         change := p.change_commitment
         withdrawal_amount := some p.amount
         fee_amount := p.fee_amount
         fee_payout_token_account := p.fee_payout_token_account
         delivery_digest := p.delivery_digest
         anchor_sequence := p.anchor_sequence
         destination := some p.destination_token_account
         transition := t } : SemanticPublic) := by
  unfold withdrawal_public
  rfl

#print axioms withdrawal_public_spec
end PTOP.R2L.Compile
