import AspisDigDivisionSource

set_option autoImplicit false
namespace AspisRefine.SamplerDivision
open Aeneas Aeneas.Std AspisX1
abbrev Words := Aeneas.Std.Array U32 8#usize

/-- Structural, high-to-low version of the emitted loop, retaining the complete
word array rather than reducing a concrete 256-bit recurrence. -/
def pass : (n : Nat) → n ≤ 8 → Words → U64 → Words × U64
  | 0, _, a, r => (a, r)
  | n+1, h, a, r =>
    let w := SamplerDecode.limb a ⟨n, by omega⟩
    pass n (by omega) (Array.from (a.val.set n (wordQuot r w)) (by simp)) (wordRem r w)

theorem pass_remainder_bound (n : Nat) (h : n ≤ 8) (a : Words) (r : U64)
    (hr : r.val < P) : (pass n h a r).2.val < P := by
  induction n generalizing a r with
  | zero => exact hr
  | succ n ih => exact ih _ _ _ (wordRem_bound r _ hr)

/-- Total source equation for arbitrary u32 limbs and every invariant remainder.
The equation itself even holds for non-invariant remainders (modular shift). -/
theorem loop_eq_pass (n : Nat) (h : n ≤ 8) (a : Words) (r : U64) (j : Usize)
    (hj : j.val = n) :
    aspis_r1_cost_probe.sampler.qm31_div_pass_loop a r j = .ok (pass n h a r) := by
  induction n generalizing a r j with
  | zero =>
    have hn : ¬j > 0#usize := by change ¬ j.val > 0; omega
    rw [aspis_r1_cost_probe.sampler.qm31_div_pass_loop, loop]
    simp only [aspis_r1_cost_probe.sampler.qm31_div_pass_loop.body, if_neg hn,
      bind_tc_eq, bind_ok, pass]
  | succ n ih =>
    have hjp : 0 < j.val := by omega
    have h8 : j.val ≤ 8 := by omega
    have hsub : (Usize.wrapping_sub j 1#usize).val = n := by
      rw [index_sub_no_wrap j hjp, hj]; omega
    rw [aspis_r1_cost_probe.sampler.qm31_div_pass_loop, loop]
    dsimp only
    rw [div_body a r j hjp h8]
    simp only [bind_tc_eq, bind_ok]
    have hi := ih (by omega)
      (Array.from (a.val.set n (wordQuot r (SamplerDecode.limb a ⟨n, by omega⟩))) (by simp))
      (wordRem r (SamplerDecode.limb a ⟨n, by omega⟩))
      (Usize.wrapping_sub j 1#usize) hsub
    simpa only [pass, hsub, aspis_r1_cost_probe.sampler.qm31_div_pass_loop] using hi

/-- Complete success/remainder-bound behavior of the pinned qm31_div_pass,
with no restriction on its eight u32 input words. Rank identification is separate. -/
theorem div_pass_total (a : Words) :
    aspis_r1_cost_probe.sampler.qm31_div_pass a =
      .ok ((pass 8 (by omega) a 0#u64).1,
        UScalar.cast .U32 (pass 8 (by omega) a 0#u64).2) ∧
    (UScalar.cast .U32 (pass 8 (by omega) a 0#u64).2).val =
        (pass 8 (by omega) a 0#u64).2.val ∧
    (pass 8 (by omega) a 0#u64).2.val < P := by
  have hb := pass_remainder_bound 8 (by omega) a 0#u64 (by decide)
  refine ⟨?_, ?_, hb⟩
  · rw [aspis_r1_cost_probe.sampler.qm31_div_pass, loop_eq_pass 8 (by omega) a 0#u64 8#usize (by simp)]
    simp only [bind_tc_eq, bind_ok, lift]
    cases pass 8 (by omega) a 0#u64
    rfl
  · rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change (pass 8 _ a 0#u64).2.val < 2^32; dsimp only [P] at hb; omega)

#print axioms pass_remainder_bound
#print axioms loop_eq_pass
#print axioms div_pass_total
end AspisRefine.SamplerDivision
