import AspisPoolPhysicalFrame
import AspisPaymentConcrete

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pool AspisX2 AspisR1

/-- Physical token payout observation, independent of verifier acceptance.
`committed`, `statementAt`, `vault`, `before` and `after` are observations of
one execution, not alternate implementations of the token program. Their
identification with the native call is an explicit runtime target in the
bound. Failed/rolled-back transactions do not satisfy this event.

For the observed statement x, the named vault loses amount and the account
constructed from destination gains the same amount. Both accounts retain the
same token mint. Account data is read from the physical pre/post states. -/
def physicalPayout19
    (committed : (Bytes → State) → Bool)
    (statementAt : (Bytes → State) → LiteralTranscript.Public)
    (vault : (Bytes → State) → solana_pubkey.Pubkey)
    (before after : (Bytes → State) → PhysicalAccountState)
    (H : Bytes → State) (x : LiteralTranscript.Public) (amount : Nat)
    (destination : AspisRefine.Adapter.Address) : Prop :=
  committed H = true ∧ statementAt H = x ∧ 0 < amount ∧
  ∃ destinationKey v0 d0 v1 d1,
    AspisX2.solana_pubkey.Pubkey.new_from_array destination = .ok destinationKey ∧
    destinationKey ≠ vault H ∧
    AspisX2.vault.parse_legacy_token_account_v1
      ((before H (vault H)).copied_data.deref) = .ok (.Ok v0) ∧
    AspisX2.vault.parse_legacy_token_account_v1
      ((before H destinationKey).copied_data.deref) = .ok (.Ok d0) ∧
    AspisX2.vault.parse_legacy_token_account_v1
      ((after H (vault H)).copied_data.deref) = .ok (.Ok v1) ∧
    AspisX2.vault.parse_legacy_token_account_v1
      ((after H destinationKey).copied_data.deref) = .ok (.Ok d1) ∧
    v0.mint = d0.mint ∧ v1.mint = v0.mint ∧ d1.mint = d0.mint ∧
    v1.amount.val + amount = v0.amount.val ∧
    d1.amount.val = d0.amount.val + amount

#print axioms physicalPayout19
end AspisRefine.Payment
end
