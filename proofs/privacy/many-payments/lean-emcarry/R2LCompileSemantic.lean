import R2LCompileWithdrawal
import CompilerRowBindEntry32b

namespace PTOP.R2L.Compile
open Aeneas.Std ProverAspis
open aspis_statement.pool_v1
open pair_forest_semantic_terminal

/- This pure view is attached to the exact emitted function by semantic_spec;
it is never used as a replacement without that equation. -/
def semanticView : r0.Public → SemanticPublic
  | .Transfer p t =>
    { variant := .PrivateTransfer, pool := p.pool
      deployment_domain := p.deployment_domain, anchor := p.anchor_root
      nullifier := p.nullifier, asset_id := p.asset_id
      recipient := some p.recipient_commitment, change := p.change_commitment
      withdrawal_amount := none
      fee_amount := p.fee_amount, fee_payout_token_account := p.fee_payout_token_account
      delivery_digest := p.delivery_digest, anchor_sequence := p.anchor_sequence
      destination := none, transition := t }
  | .Withdrawal p t =>
    { variant := .Withdrawal, pool := p.pool
      deployment_domain := p.deployment_domain, anchor := p.anchor_root
      nullifier := p.nullifier, asset_id := p.asset_id
      recipient := none, change := p.change_commitment
      withdrawal_amount := some p.amount
      fee_amount := p.fee_amount, fee_payout_token_account := p.fee_payout_token_account
      delivery_digest := p.delivery_digest, anchor_sequence := p.anchor_sequence
      destination := some p.destination_token_account, transition := t }

/-- Full result equation: neither branch can fail, panic or diverge. -/
theorem semantic_spec (pub : r0.Public) :
    r0.Public.semantic pub = Result.ok (semanticView pub) := by
  cases pub with
  | Transfer p t => exact private_public_spec p t
  | Withdrawal p t => exact withdrawal_public_spec p t

theorem semantic_payment (payment : I3.Payment32) (compiled : I1.Compilation) :
    r0.Public.semantic (I3.publicOf32 payment compiled) =
      Result.ok (semanticView (I3.publicOf32 payment compiled)) :=
  semantic_spec _

theorem semantic_transition (payment : I3.Payment32) (compiled : I1.Compilation) :
    (semanticView (I3.publicOf32 payment compiled)).transition = compiled.public_statement := by
  cases payment <;> rfl

#print axioms semantic_spec
#print axioms semantic_payment
#print axioms semantic_transition
end PTOP.R2L.Compile
