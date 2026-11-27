import AspisAbsField
import R0P.MaskValue
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_core.state_only_hiding

/-- The emitted 16-entry exponent table equals the existing model map.
Only the small index dispatch is evaluated, never field powers. -/
theorem factor_exponents_refines (i : Usize) (hi : i.val < 16) :
    ∃ e, Array.index_usize FACTOR_EXPONENTS i = .ok e ∧
      e.val = (R0P.Mask.factorExponent ⟨i.val, hi⟩).val := by
  generalize hk : i.val = k at *
  interval_cases k <;>
    simp [Array.index_usize, Array.getElem?_Usize_eq, FACTOR_EXPONENTS,
      Array.make, hk, R0P.Mask.factorExponent]

/-- The emitted ten mask-only exponents equal the existing model map. -/
theorem mask_only_exponents_refines (i : Usize) (hi : i.val < 10) :
    ∃ e, Array.index_usize MASK_ONLY_FACTOR_EXPONENTS i = .ok e ∧
      e.val = (R0P.Mask.maskOnlyFactorExponent ⟨i.val, hi⟩).val := by
  generalize hk : i.val = k at *
  interval_cases k <;>
    simp [Array.index_usize, Array.getElem?_Usize_eq, MASK_ONLY_FACTOR_EXPONENTS,
      Array.make, hk, R0P.Mask.maskOnlyFactorExponent]

theorem factor_exponents_outside (i : Usize) (hi : 16 ≤ i.val) :
    Array.index_usize FACTOR_EXPONENTS i = Result.fail .arrayOutOfBounds := by
  have hl : FACTOR_EXPONENTS.val.length = 16 := by
    have := FACTOR_EXPONENTS.property; scalar_tac
  simp only [Array.index_usize, Array.getElem?_Usize_eq,
    List.getElem?_eq_none (by omega : FACTOR_EXPONENTS.val.length ≤ i.val)]

theorem mask_only_exponents_outside (i : Usize) (hi : 10 ≤ i.val) :
    Array.index_usize MASK_ONLY_FACTOR_EXPONENTS i = Result.fail .arrayOutOfBounds := by
  have hl : MASK_ONLY_FACTOR_EXPONENTS.val.length = 10 := by
    have := MASK_ONLY_FACTOR_EXPONENTS.property; scalar_tac
  simp only [Array.index_usize, Array.getElem?_Usize_eq,
    List.getElem?_eq_none (by omega : MASK_ONLY_FACTOR_EXPONENTS.val.length ≤ i.val)]

/-- The degree-23 coefficient is sparse: neither source scatter loop writes it. -/
theorem mask_exponent_23_absent :
    (∀ i : Fin 16, (R0P.Mask.factorExponent i).val ≠ 23) ∧
    (∀ i : Fin 10, (R0P.Mask.maskOnlyFactorExponent i).val ≠ 23) := by
  constructor
  · intro i
    simp only [R0P.Mask.factorExponent]
    split_ifs <;> have := i.isLt <;> omega
  · intro i
    simp only [R0P.Mask.maskOnlyFactorExponent]
    split_ifs <;> have := i.isLt <;> omega

#print axioms factor_exponents_outside
#print axioms mask_only_exponents_outside
#print axioms factor_exponents_refines
#print axioms mask_only_exponents_refines
#print axioms mask_exponent_23_absent
end AspisRefine.Semantic
