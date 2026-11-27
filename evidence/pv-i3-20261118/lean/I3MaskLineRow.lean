import I3RowsMaskSum
import I3BooleanSuffixAdjacency
import I3MLEBoolean
import I3OracleTerms
import I3Lane0Eval
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem line_query_rowbit (base : Nat → QM31Exact) (a : Nat) (ha : a < 2^9) (upper : Bool) (i : Nat)
    (hi : i < 10) (x : QM31Exact) (hx : x = if upper then 1 else 0) :
    booleanSuffixQuery base 0 a x i=rowBit (if upper then 2^9+a else a) i := by
  unfold booleanSuffixQuery rowBit
  by_cases h0 : i=0
  · subst h0
    have hl := binary_suffix_leading_bit a 9 ha
    cases upper with
    | false => simp only [ite_true,hx,hl.1,Bool.false_eq_true,ite_false,if_true]
    | true => simp only [ite_true,hx,hl.2,Bool.true_eq_false,ite_false,one_ne_zero]
  · have hp : 0 < i ∧ i < 10 := ⟨by omega,hi⟩
    have hq : (if upper then 2^9+a else a)/2^(9-i)%2=a/2^(9-i)%2 := by
      cases upper with
      | false => rfl
      | true => exact binary_suffix_lower_bit a 9 (9-i) (by omega)
    simp only [h0,if_false,hp,and_self,ite_true,hq]

/-- The actual mask polynomial on the first round's coordinate line, at a Boolean first
coordinate, is the native per-row value of the matching row. -/
theorem mask_line_row (platform : I1.PlatformWord64) (columns : QColumns) (hcols : ColumnShape columns)
    (base : Nat → QM31Exact) (a : Nat) (ha : a < 2^9) (upper : Bool) (x : QM31Exact)
    (hx : x = if upper then 1 else 0)
    (out : aspis_core.field.QM31)
    (h : host_semantic.row_mask_value columns (I2.usizen9 (if upper then 2^9+a else a))=ok out) :
    absQM31 out=(actualMaskPolynomial columns
      (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a)
        (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval x := by
  have hfull : (if upper then 2^9+a else a) < 1024 := by
    split_ifs <;> omega
  have hrow : (I2.usizen9 (if upper then 2^9+a else a)).val=(if upper then 2^9+a else a) :=
    I2.usizen9_val _ (by omega)
  have hshape := round_remaining_shape 0#u32 (by decide)
  have eline : ∀ i : Nat, i < 10 →
      (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a)
        (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val i).eval x=rowBit (if upper then 2^9+a else a) i := by
    intro i hi
    rw [suffix_line_boolean_query platform base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) hshape x i,
      I2.usizen9_val a (by omega)]
    exact line_query_rowbit base a ha upper i hi x hx
  have lane : ∀ l : Nat, l < 29 → (claimAtPolynomial columns
      (fun i : Fin 10 => (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a)
        (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val) i.val) 0 l).eval x=
      absQM31 (columns[l]!).val[(if upper then 2^9+a else a)]! := by
    intro l hl
    have h := lane0_eval columns _ x (if upper then 2^9+a else a) hfull (fun j => eline j.val j.isLt) l hl
    first
      | (rw [qm31_inhabited_coherent] at h; exact h)
      | (rw [←qm31_inhabited_coherent] at h; exact h)
      | exact h
  unfold actualMaskPolynomial
  exact (row_mask_value_polynomial platform columns hcols (I2.usizen9 (if upper then 2^9+a else a))
    (by rw [hrow]; exact hfull) out h _ _ _ _ x
    (by
      intro i hi
      rw [hrow]
      exact lane i (by omega))
    (by
      intro i hi
      rw [hrow]
      exact lane (16+i) (by omega))
    (by
      intro i hi
      rw [hrow]
      exact eline i hi)
    (by
      rw [hrow]
      exact lane 27 (by omega))).2

#print axioms line_query_rowbit
#print axioms mask_line_row
end I3
