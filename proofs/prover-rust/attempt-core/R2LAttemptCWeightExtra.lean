import R2LAttemptCWeightPower
import R2LAttemptCCoverageExtra
import SourceEvaluationDense

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-- The exponent cast is exact on the native remainder, independently of
platform width. -/
theorem weight_extra_exponent (j : Usize) :
    (UScalar.cast .U64 (coverageExtraRemainder j)).val=j.val%28 := by
  rw [PVSourcePort.cast_nat,(coverage_extra_rem j).2]
  exact Nat.mod_eq_of_lt (by
    change j.val%28 < 18446744073709551616
    have := Nat.mod_lt j.val (by omega : 0 < 28)
    omega)

/-- Kind four of the EXACT emitted raw reader. All source indices are bounded
internally; both the supported and zero-tail branches are included. -/
theorem weight_extra_raw (w : weights.Weights) (j : Usize)
    (canonical : ∀ i,i < 2 → CanonQM31 w.extra.val[i]!) :
    ∃ out, weights.Weights.raw w 4#usize j=ok out ∧ CanonQM31 out ∧
      absQM31 out=(if j.val < 56 then
        absQM31 w.extra.val[j.val/28]!^(j.val%28) else 0) := by
  by_cases entered : j.val < 56
  · have guard : j < 56#usize := entered
    have quotient : (coverageExtraQuotient j).val < 2 := by
      rw [(coverage_extra_div j).2];omega
    have index := PVSim.SourceGuard.index_bang w.extra (coverageExtraQuotient j)
      (by simpa using quotient)
    obtain ⟨out,ho,co,eo⟩ := weight_power w.extra.val[(coverageExtraQuotient j).val]!
      (UScalar.cast .U64 (coverageExtraRemainder j))
      (canonical _ quotient)
    refine ⟨out,?_,co,?_⟩
    · simp only [weights.Weights.raw,show (4#usize).val=4 from rfl,guard,ite_true,
        (coverage_extra_div j).1,index,(coverage_extra_rem j).1,lift,bind_ok,ho]
    · rw [eo,weight_extra_exponent,(coverage_extra_div j).2,if_pos entered]
  · have guard : ¬j < 56#usize := entered
    refine ⟨aspis_core.field.QM31.ZERO,?_,PVSim.SourceGuard.value_zero_canonical,?_⟩
    · simp only [weights.Weights.raw,show (4#usize).val=4 from rfl,guard,ite_false]
    · rw [if_neg entered,absQM31_zero]

#print axioms weight_extra_exponent
#print axioms weight_extra_raw
end PTOP.R2L.C
end
