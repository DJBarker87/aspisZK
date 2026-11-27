import AspisQM31MulRefine
import R0P.Copy

/-! Pinned tensor row selector, without a platform-width axiom. -/
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
abbrev Selectors := aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors

def arrayAt {α : Type} {n : Usize} (a : Array α n) (i : Fin n.val) : α :=
  a.val[i.val]'(by have := a.property; omega)

def absSelectors (s : Selectors) : R0P.CopySelectors QM31Exact :=
  ⟨fun i => absQM31 (arrayAt s.high i), fun i => absQM31 (arrayAt s.low i)⟩

/-- S1 verifier:17851: the shift amount 4 is below either supported word
width (32 or 64), hence the wrapping shift does not mask it. -/
theorem selector_shift (row : Usize) :
    (Usize.wrapping_shr row 4#u32).val = row.val / 16 := by
  have hw : 4 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  change (row.bv.ushiftRight (4 % System.Platform.numBits)).toNat = _
  rw [Nat.mod_eq_of_lt hw]
  change (row.bv >>> 4).toNat = _
  rw [BitVec.toNat_ushiftRight, UScalar.bv_toNat, Nat.shiftRight_eq_div_pow]

theorem selector_low (row : Usize) : (row &&& 15#usize).val = row.val % 16 := by
  rw [UScalar.val_and]
  change row.val &&& 15 = row.val % 16
  exact Nat.and_two_pow_sub_one_eq_mod row.val 4

/-- The emitted tensor selector equals the existing scalar model definition
on its full model domain. Canonicality is the arithmetic lane's named domain;
row < 1024 is exactly Fin 1024, not a hidden generated-table premise. -/
theorem selector_row_refines (s : Selectors) (row : Usize) (hr : row.val < 1024)
    (hcH : ∀ i, CanonQM31 (arrayAt s.high i))
    (hcL : ∀ i, CanonQM31 (arrayAt s.low i)) :
    ∃ z, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s row =
        Result.ok z ∧ CanonQM31 z ∧
      absQM31 z = R0P.copySelectorRow (absSelectors s) ⟨row.val, hr⟩ := by
  let hi : Fin 64 := ⟨row.val / 16, by omega⟩
  let lo : Fin 16 := ⟨row.val % 16, Nat.mod_lt _ (by omega)⟩
  have hH : Array.index_usize s.high (Usize.wrapping_shr row 4#u32) =
      Result.ok (arrayAt s.high hi) := by
    have hb : row.val / 16 < s.high.val.length := by
      have := s.high.property; scalar_tac
    simp only [Array.index_usize, Array.getElem?_Usize_eq, selector_shift,
      List.getElem?_eq_getElem hb]
    rfl
  have hL : Array.index_usize s.low (row &&& 15#usize) =
      Result.ok (arrayAt s.low lo) := by
    have hb : row.val % 16 < s.low.val.length := by
      have := s.low.property; scalar_tac
    simp only [Array.index_usize, Array.getElem?_Usize_eq, selector_low,
      List.getElem?_eq_getElem hb]
    rfl
  obtain ⟨z, hz, hc, he⟩ := qm31_mul_refines (arrayAt s.high hi) (arrayAt s.low lo)
    (hcH hi) (hcL lo)
  refine ⟨z, ?_, hc, ?_⟩
  · simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row,
      bind_lift, hH, hL, bind_ok] using hz
  · exact he

/-- The rest of the emitted Usize domain aborts at the high selector read.
This includes every row outside the model's Fin 1024 carrier. -/
theorem selector_row_outside (s : Selectors) (row : Usize) (hr : 1024 ≤ row.val) :
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s row =
      Result.fail .arrayOutOfBounds := by
  have hb : s.high.val.length ≤ row.val / 16 := by
    have := s.high.property
    scalar_tac
  simp only [aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row,
    bind_lift, Array.index_usize, Array.getElem?_Usize_eq, selector_shift,
    List.getElem?_eq_none hb, bind_fail]

#print axioms selector_row_outside

#print axioms selector_shift
#print axioms selector_low
#print axioms selector_row_refines
end AspisRefine.Semantic
