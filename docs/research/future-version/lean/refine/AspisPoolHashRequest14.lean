import AspisPoolHashRequestFinding2

/-! The corrected request target is a new proposition. The old round-12
proposition and its compiled counterexample remain unchanged. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash2

 def RequestCodecGoal14 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (owner salt : Digest12) (amount : U32),
    CanonicalWords11 owner → CanonicalWords11 salt → 0 < amount.val → amount.val < 2^30 →
    ∃ bytes request, RequestBytes12 owner salt amount = .ok bytes ∧ bytes.val.length = 80 ∧
      pair_forest.decode_pair_forest_deposit_instruction_v1 bytes = .ok (.Ok request) ∧
      request.owner_key = owner ∧ request.salt = salt ∧ request.amount = amount

 theorem request_codec14 : RequestCodecGoal14 := by
  intro row owner salt amount ownerCanonical saltCanonical positive small
  exact request_corrected_success2 row owner salt amount ownerCanonical saltCanonical positive
    (by simpa using small)

#print axioms RequestCodecGoal14
#print axioms request_codec14
end AspisRefine.PoolHash3
end
