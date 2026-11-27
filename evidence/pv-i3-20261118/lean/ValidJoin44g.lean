import ValidJoin44c
import TraceValidityP

noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- This generic record identity never unfolds the 136-link fold. -/
theorem helper_row_genuine44 {F : Type} [Field F]
    (row : R0P.CopyRowExtension F) (chi : F) :
    PTOP.TraceValidityP.helperRowR row chi =
      genuineHelper44 chi (fun s i => match s.val with
        | 0 => row.producerValues i | 1 => row.producerWeights i
        | 2 => row.consumerValues i | _ => row.consumerWeights i) := by
  simp only [PTOP.TraceValidityP.helperRowR, PTOP.TraceValidityP.helperTermR,
    genuineHelper44, helperTerm43, zero_add]
  rfl

/-- Universal trace-independent helper weight fails over every field,
including QM31Exact. This is the generic residual, not a compiled-input
counterexample to the covered-clear target. -/
theorem no_universal_copy_weight44 {F : Type} [Field F] :
    ¬ ∃ (core : F → F) (weight : F), ∀ pv h : F,
      I3Pole35.residual 1 pv 0 0 0 0 0 0 0 h = core pv + weight * h := by
  rintro ⟨core, weight, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [I3Pole35.residual, sub_zero, sub_self, mul_zero, zero_mul,
    mul_one, one_mul, add_zero, zero_add] at h00 h01 h10 h11
  have hw : weight = 0 := by
    rw [← h10, zero_add] at h11
    exact h11.symm
  rw [← h00, zero_add, hw] at h01
  exact one_ne_zero h01

#print axioms helper_row_genuine44
#print axioms no_universal_copy_weight44
end I3
