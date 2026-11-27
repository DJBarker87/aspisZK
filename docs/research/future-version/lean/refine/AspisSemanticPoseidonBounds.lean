import AspisSemanticPoseidonArithmetic
import AspisSemanticMaskExponents
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.state_only_poseidon

/-- The small literal shift table agrees with the unchanged model. -/
theorem state_internal_shifts (i : Usize) (hi : i.val < 15) :
    ∃ s, Array.index_usize internal_linear_lazy.SHIFTS i = .ok s ∧
      s.val = R0P.poseidonInternalShifts ⟨i.val,hi⟩ ∧ s.val ≤ 16 := by
  generalize hk : i.val = k at *
  interval_cases k <;>
    simp [Array.index_usize, Array.getElem?_Usize_eq, internal_linear_lazy.SHIFTS,
      Array.make, hk, R0P.poseidonInternalShifts]

/-- Each addition to a partial sum of at most fifteen canonical limbs is exact. -/
theorem state_internal_sum_bound (s : U64) (x : U32) (n : Nat)
    (hn : n < 16) (hs : s.val ≤ n * 2147483646) (hx : x.val < 2147483647) :
    (U64.wrapping_add s (core.convert.num.FromU64U32.from x)).val = s.val + x.val ∧
    s.val + x.val ≤ (n+1) * 2147483646 := by
  constructor
  · rw [U64.wrapping_add_val_eq,UScalar.size_def,core.convert.num.FromU64U32.from_val_eq]
    exact Nat.mod_eq_of_lt (by change s.val+x.val < 18446744073709551616; omega)
  · omega

/-- Both the shift-count mask and the u64 shift discard no bits. The resulting
raw diagonal cell also satisfies the reducer's Rust debug domain. -/
theorem state_internal_diagonal_bound (s : U64) (x : U32) (shift : U32)
    (hs : s.val ≤ 16 * 2147483646) (hx : x.val < 2147483647)
    (hk : shift.val ≤ 16) :
    (U64.wrapping_shl (core.convert.num.FromU64U32.from x) shift).val =
      x.val * 2^shift.val ∧
    (U64.wrapping_add s (U64.wrapping_shl
      (core.convert.num.FromU64U32.from x) shift)).val = s.val + x.val * 2^shift.val ∧
    s.val + x.val * 2^shift.val < 2^62 := by
  have hp : 2^shift.val ≤ 65536 := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (2:Nat)) hk
    exact this
  have hb : x.val * 2^shift.val ≤ 2147483646 * 65536 := Nat.mul_le_mul (by omega) hp
  have he : (U64.wrapping_shl (core.convert.num.FromU64U32.from x) shift).val =
      x.val * 2^shift.val := by
    change ((core.convert.num.FromU64U32.from x).bv <<< (shift.val % 64)).toNat = _
    rw [Nat.mod_eq_of_lt (by omega : shift.val < 64),BitVec.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq,core.convert.num.FromU64U32.from_val_eq]
    exact Nat.mod_eq_of_lt (by change x.val*2^shift.val < 18446744073709551616; omega)
  refine ⟨he,?_,by omega⟩
  rw [U64.wrapping_add_val_eq,UScalar.size_def,he]
  exact Nat.mod_eq_of_lt (by change s.val+x.val*2^shift.val < 18446744073709551616; omega)

#print axioms state_internal_shifts
#print axioms state_internal_sum_bound
#print axioms state_internal_diagonal_bound
end AspisRefine.Semantic
