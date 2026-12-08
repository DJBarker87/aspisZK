import R2LAttemptCGuardScan
import R2LAttemptCGuardBalanceField

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- The native inactive-row subtraction, before any model record binding. -/
def guardPrivateVector (raw : GuardRaw) (n row : Usize) : Fin n.val → M31Exact :=
  fun j => if guardNativeInactive row
    then absM31 (raw[row.val]!)[j.val]! - absM31 (raw[1023]!)[j.val]!
    else absM31 (raw[row.val]!)[j.val]!

/-- A reached private-rank action extends the stored span by the actual
balanced raw row. No rank-result equation or source success is a premise. -/
theorem guard_private_action_span (platform : I1.PlatformWord64)
    (raw : GuardRaw) (n row : Usize) (basis : prover.GuardBasis)
    (rowBound : row.val < 1024) (limit : n.val ≤ 112)
    (canonical : ∀ r,r < 1024 → ∀ j,j < 112 → CanonM31 (raw[r]!)[j]!)
    (cb : GuardBasisCanonical basis) (eb : GuardBasisEchelon n basis)
    (counted : GuardBasisCounted basis) :
    ∃ basis1, privateRankAction raw n basis row=ok basis1 ∧
      GuardBasisCanonical basis1 ∧ GuardBasisEchelon n basis1 ∧ GuardBasisCounted basis1 ∧
      guardBasisSpan n basis1 =
        guardBasisSpan n basis ⊔ Submodule.span M31Exact {guardPrivateVector raw n row} := by
  obtain ⟨column,read,post⟩ := guard_balanced_column_field platform raw row n rowBound limit canonical
  have cc : GuardColumnCanonical column := fun j hj => (post j hj).1
  have vector : guardVector n column=guardPrivateVector raw n row := by
    funext j
    change absM31 column[j.val]! = _
    simpa only [j.isLt,and_true,guardPrivateVector] using (post j.val (by omega)).2
  obtain ⟨basis1,out,insert,cb1,eb1,count1,_,span1⟩ :=
    guard_insert_column_span platform basis column n limit cb eb counted cc
  refine ⟨basis1,?_,cb1,eb1,count1,?_⟩
  · simp only [privateRankAction,read,insert,bind_ok]
    dsimp! only
  · rw [span1,vector]

#print axioms guard_private_action_span
end PTOP.R2L.C
end
