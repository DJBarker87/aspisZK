import ProverAspis.Funs

/- Complete result specification of the leaf, including the absence of any
error/panic/divergence branch. No concrete field or recurrence is evaluated. -/
namespace PTOP.R2L.Compile
open Aeneas.Std ProverAspis
open aspis_statement.pool_v1
open pair_forest_semantic_terminal

theorem private_public_spec
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (t : pair_tree_profile.PoolV1PairLatePublicStatementV1) :
    private_public p t = Result.ok
      ({ variant := CompiledVariant.PrivateTransfer
         pool := p.pool
         deployment_domain := p.deployment_domain
         anchor := p.anchor_root
         nullifier := p.nullifier
         asset_id := p.asset_id
         recipient := some p.recipient_commitment
         change := p.change_commitment
         withdrawal_amount := none
         fee_amount := p.fee_amount
         fee_payout_token_account := p.fee_payout_token_account
         delivery_digest := p.delivery_digest
         anchor_sequence := p.anchor_sequence
         destination := none
         transition := t } : SemanticPublic) := by
  unfold private_public
  rfl

#print axioms private_public_spec
end PTOP.R2L.Compile
