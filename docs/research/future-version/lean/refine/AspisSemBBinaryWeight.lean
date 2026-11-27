import AspisSemBWindow
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Full source domain of the binary-weight optimization. Nonbinary weights
also return zero; the caller must establish the binary domain before replacing
this branch with ordinary multiplication by the weight. -/
theorem SemBFact_selected_binary_weight (high : aspis_core.field.QM31)
    (weight : aspis_core.field.M31) (ch : CanonQM31 high) :
    ∃ out, selected_binary_weight high weight=.ok out ∧ CanonQM31 out ∧
      absQM31 out=(if weight.val=1 then absQM31 high else 0) ∧
      (weight.val≤1 → absQM31 out=absQM31 high*(weight.val : QM31Exact)) := by
  by_cases h : weight.val=1
  · have hw : weight=1#u32 := by apply UScalar.val_eq_imp; exact h
    refine ⟨high,?_,ch,?_,?_⟩
    · simp only [selected_binary_weight,hw,ite_true]
    · rw [if_pos h]
    · intro hb; rw [h,Nat.cast_one,mul_one]
  · have hw : weight≠1#u32 := by
      intro he; apply h; exact congrArg UScalar.val he
    refine ⟨aspis_core.field.QM31.ZERO,?_,qm31_zero_canon,?_,?_⟩
    · simp only [selected_binary_weight,if_neg hw]
    · rw [absQM31_zero,if_neg h]
    · intro hb
      have hz : weight.val=0 := by omega
      rw [absQM31_zero,hz,Nat.cast_zero,mul_zero]

#print axioms SemBFact_selected_binary_weight
end AspisRefine.Semantic
