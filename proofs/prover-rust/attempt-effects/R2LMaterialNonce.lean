import R2LMaterialLeafSalt

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

/-- A successful reservation changes only the consumed flag. Both comparisons
are retained computations: a failed first comparison prevents the second read. -/
def reserveNonce (self : PreReservedNonce)
    (statement nonce : Aeneas.Std.Array U8 32#usize) : Result (Bool × PreReservedNonce) :=
  if self.consumed then ok (false, self) else do
    let statementDifferent ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      statement self.statement_digest
    if statementDifferent then ok (false, self) else do
      let nonceDifferent ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 nonce self.mask_nonce
      if nonceDifferent then ok (false, self) else ok (true, { self with consumed := true })

theorem reserve_nonce (self : PreReservedNonce)
    (statement nonce : Aeneas.Std.Array U8 32#usize) :
    PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve self statement nonce =
      reserveNonce self statement nonce := by
  unfold PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve reserveNonce
  rfl

/-- The already-consumed branch performs no comparisons or other effects. -/
theorem reserve_consumed (self : PreReservedNonce) (consumed : self.consumed = true)
    (statement nonce : Aeneas.Std.Array U8 32#usize) :
    PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve self statement nonce =
      ok (false, self) := by
  rw [reserve_nonce]
  simp only [reserveNonce, consumed, Bool.true_eq, ite_true]

#print axioms reserve_nonce
#print axioms reserve_consumed
end PTOP.R2L.Material
end
