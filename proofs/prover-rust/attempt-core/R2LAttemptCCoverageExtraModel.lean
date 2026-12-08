import R2LAttemptCCoverageExtraValue
import R2LAttemptCEarlyRecord

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem selected_sum_core {F : Type*} [AddCommMonoid F] {R : Type*}
    [DecidableEq R] (n k : Nat) (f : Nat → R) (r : R) (term : Nat → F)
    (same : ∀ j, j<n → (f j=r ↔ j=k)) :
    (∑ j ∈ Finset.range n, if f j=r then term j else 0) = if k<n then term k else 0 := by
  calc
    _ = ∑ j ∈ Finset.range n, if j=k then term j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [same j (Finset.mem_range.mp hj)]
    _ = _ := by simp

/-- Injectivity of the S2 chart collapses the entire scan to its unique
coefficient. The first56 test and full zero tail are retained. -/
theorem coverage_extra_formula (alpha : Array K 10#usize) (r : Fin 1024) :
    (∑ j ∈ Finset.range 56, coverageExtraTerm alpha r.val j) =
      if PVSim.Guard.inverseRow r.val<56 then
        (if PVSim.Guard.inverseRow r.val<28 then absQM31 alpha.val[8]!
         else absQM31 alpha.val[9]!)^(PVSim.Guard.inverseRow r.val%28) else 0 := by
  have same (j : Nat) (hj : j<56) :
      rowPerm j=r.val ↔ j=PVSim.Guard.inverseRow r.val := by
    constructor
    · intro h
      rw [←h,inverse_rowPerm j (by omega)]
    · intro h
      rw [h,rowPerm_inverse r.val r.isLt]
  unfold coverageExtraTerm
  rw [selected_sum_core 56 (PVSim.Guard.inverseRow r.val) rowPerm r.val
    (fun j => absQM31 alpha.val[8+j/28]!^(j%28)) same]
  by_cases hit : PVSim.Guard.inverseRow r.val<56
  · rw [if_pos hit,if_pos hit]
    by_cases small : PVSim.Guard.inverseRow r.val<28
    · have q : PVSim.Guard.inverseRow r.val/28=0 := by omega
      rw [if_pos small,q]
    · have q : PVSim.Guard.inverseRow r.val/28=1 := by omega
      rw [if_neg small,q]
  · rw [if_neg hit,if_neg hit]

/-- Native coverage_extra returns the same first56 functional already used by
B_early16 at the S2 coefficient chart. No model-output equality is assumed. -/
theorem coverage_extra_model (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (row : Usize) (hr : row.val<1024) :
    ∃ out, prover.guard3.coverage_extra alpha row=ok out ∧ ValueCanonical out ∧
      iota (absQM31 out)=PTOP.EarlyRows.extraL
        (PTOP.LateRows.extraCoefficients PTOP.TracePhysP.coefficientChart earlyFirst)
        (iota (absQM31 alpha.val[8]!)) (iota (absQM31 alpha.val[9]!))
        (Pi.single (PTOP.GuardModel.physicalRow ⟨row.val,hr⟩) 1) := by
  obtain ⟨out,ho,co,eo⟩ := coverage_extra_sum platform alpha ca row
  refine ⟨out,ho,co,?_⟩
  rw [eo,coverage_extra_formula alpha ⟨row.val,hr⟩]
  rw [←issued_early_order ⟨row.val,hr⟩,model_extra_unit]
  split <;> simp only [map_zero,map_pow]
  split <;> rfl

#print axioms selected_sum_core
#print axioms coverage_extra_formula
#print axioms coverage_extra_model
end PTOP.R2L.C
end
