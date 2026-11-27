import AspisMerkleLeaves

/-! Exact partial-domain opening read at each legal query position. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

theorem usize_add_literal (a b : Nat) (ha : a ≤ UScalar.cMax .Usize)
    (hb : b ≤ UScalar.cMax .Usize) (hc : a+b ≤ UScalar.cMax .Usize) :
    Usize.ofNat a ha + Usize.ofNat b hb = Result.ok (Usize.ofNat (a+b) hc) := by
  change UScalar.tryMk .Usize (a+b) = _
  have hc' : UScalar.check_bounds .Usize (a+b) := by
    rw [UScalar.check_bounds_eq_inBounds]
    exact UScalar.bound_suffices .Usize (a+b) hc
  simp only [UScalar.tryMk, UScalar.tryMkOpt, dif_pos hc', Result.ofOption]

theorem usize_mul_literal (a b : Nat) (ha : a ≤ UScalar.cMax .Usize)
    (hb : b ≤ UScalar.cMax .Usize) (hc : a*b ≤ UScalar.cMax .Usize) :
    Usize.ofNat a ha * Usize.ofNat b hb = Result.ok (Usize.ofNat (a*b) hc) := by
  change UScalar.tryMk .Usize (a*b) = _
  have hc' : UScalar.check_bounds .Usize (a*b) := by
    rw [UScalar.check_bounds_eq_inBounds]
    exact UScalar.bound_suffices .Usize (a*b) hc
  simp only [UScalar.tryMk, UScalar.tryMkOpt, dif_pos hc', Result.ofOption]

theorem usize_sub_literal (a b : Nat) (ha : a ≤ UScalar.cMax .Usize)
    (hb : b ≤ UScalar.cMax .Usize) (hc : a-b ≤ UScalar.cMax .Usize)
    (nonnegative : b ≤ a) :
    Usize.ofNat a ha - Usize.ofNat b hb = Result.ok (Usize.ofNat (a-b) hc) := by
  simp only [HSub.hSub, UScalar.sub, UScalar.ofNatCore_val_eq,
    show ¬ a < b by omega, ↓reduceIte]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  simp [UScalar.val, Nat.mod_eq_of_lt (UScalar.bound_suffices .Usize (a-b) hc)]

theorem opening_size : aspis_r1_cost_probe.compact.OPENING = .ok 832#usize := by
  simp only [aspis_r1_cost_probe.compact.OPENING]
  simp (disch := decide) only [usize_add_literal, bind_ok]

theorem opening_start : aspis_r1_cost_probe.compact.OFF_OPENINGS = .ok 10055#usize := by
  simp only [aspis_r1_cost_probe.compact.OFF_OPENINGS, aspis_r1_cost_probe.compact.FINAL_LEN, aspis_r1_cost_probe.compact.OFF_FINAL, aspis_r1_cost_probe.compact.OFF_ROUND1, aspis_r1_cost_probe.compact.OFF_FOLDED_ROOT, aspis_r1_cost_probe.compact.OFF_ROUND0, aspis_r1_cost_probe.compact.OFF_INACTIVE, aspis_r1_cost_probe.compact.OFF_Y1, aspis_r1_cost_probe.compact.COMPACT_Y1, aspis_r1_cost_probe.compact.COMPACT_SEMANTIC, aspis_r1_cost_probe.compact.SEMANTIC_COMPACT_VALUES, aspis_r1_cost_probe.compact.LOGICAL_SEMANTIC, aspis_r1_cost_probe.compact.OFF_SEMANTIC,
    aspis_r1_cost_probe.verifier.SEMANTIC_BYTES]
  simp (disch := decide) only [usize_add_literal, usize_mul_literal, usize_sub_literal, bind_ok]

def openingSlice (proof : Slice U8) (pos : Nat) : Slice U8 :=
  Slice.from ((proof.val.drop (10055 + pos*832)).take 832) (by
    have h := List.length_take_le 832 (proof.val.drop (10055 + pos*832))
    scalar_tac)

theorem opening_refines (proof : Slice U8) (pos : Usize) (bound : pos.val < 22) :
    aspis_r1_cost_probe.verifier.candidate.opening proof pos =
      if 10055 + pos.val*832 + 832 ≤ proof.val.length then
        .ok (openingSlice proof pos.val)
      else .fail .panic := by
  have hs : 100000 < UScalar.size .Usize := by simpa using (100000#usize).hSize
  have hm : (Usize.wrapping_mul pos 832#usize).val = pos.val*832 := by
    rw [Usize.wrapping_mul_val_eq]
    apply Nat.mod_eq_of_lt
    change pos.val * 832 < UScalar.size .Usize
    omega
  have ha : (Usize.wrapping_add 10055#usize
      (Usize.wrapping_mul pos 832#usize)).val = 10055 + pos.val*832 := by
    rw [Usize.wrapping_add_val_eq, hm]
    apply Nat.mod_eq_of_lt
    change 10055 + pos.val * 832 < UScalar.size .Usize
    omega
  have hb : (Usize.wrapping_add
      (Usize.wrapping_add 10055#usize (Usize.wrapping_mul pos 832#usize))
      832#usize).val = 10055 + pos.val*832 + 832 := by
    rw [Usize.wrapping_add_val_eq, ha]
    apply Nat.mod_eq_of_lt
    change 10055 + pos.val * 832 + 832 < UScalar.size .Usize
    omega
  simp only [aspis_r1_cost_probe.verifier.candidate.opening, opening_size, opening_start,
    lift, bind_ok]
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, hm, ha, hb]
  have hs' : 100000 < Usize.size := by simpa using hs
  simp (disch := omega) [openingSlice, List.slice, Nat.mod_eq_of_lt,
    show ∀ n : Nat, n ≤ n+832 by omega]


#print axioms usize_add_literal
#print axioms usize_mul_literal
#print axioms usize_sub_literal
#print axioms opening_size
#print axioms opening_start
#print axioms opening_refines
end AspisRefine.Merkle
