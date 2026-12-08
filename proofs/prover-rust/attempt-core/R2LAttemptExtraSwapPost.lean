import R2LAttemptExtraSwapReadback

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Every requested cell is swapped once. The two chosen rows may be equal. -/
theorem extra_swap_model_readback (platform : I1.PlatformWord64)
    (rank pivot : Usize) (hr : rank.val < 4) (hp : pivot.val < 4) (fuel : Nat)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (j : Usize)
    (budget : 5 ≤ j.val + fuel) :
    ∃ out, extraSwapModel rank pivot fuel matrix j = ok out ∧
      ∀ r k : Nat, k < 5 → (out[r]!)[k]! =
        if j.val ≤ k then
          if r = rank.val then (matrix[pivot.val]!)[k]!
          else if r = pivot.val then (matrix[rank.val]!)[k]!
          else (matrix[r]!)[k]!
        else (matrix[r]!)[k]! := by
  induction fuel generalizing matrix j with
  | zero =>
    refine ⟨matrix, rfl, ?_⟩
    intro r k hk
    have outside : ¬j.val ≤ k := by omega
    rw [if_neg outside]
  | succ fuel ih =>
    by_cases hj : j < 5#usize
    · have hji : j.val < 5 := hj
      have next : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform j 1#usize (by change j.val+1 < 65536; omega)
      have budget1 : 5 ≤ (Usize.wrapping_add j 1#usize).val + fuel := by rw [next]; omega
      obtain ⟨out, hout, post⟩ := ih (extraSwapCell matrix rank pivot j)
        (Usize.wrapping_add j 1#usize) budget1
      refine ⟨out, ?_, ?_⟩
      · simpa only [extraSwapModel, hj, hr, hp, ite_true] using hout
      · intro r k hk
        have read := post r k hk
        by_cases same : k = j.val
        · subst k
          have outside : ¬(Usize.wrapping_add j 1#usize).val ≤ j.val := by rw [next]; omega
          rw [if_neg outside] at read
          have cell := extra_swap_cell_readback matrix rank pivot j hr hp hji r j.val
          simpa only [le_refl, ite_true] using read.trans (cell.trans (if_pos rfl))
        · have frame : ∀ r : Nat,
              ((extraSwapCell matrix rank pivot j)[r]!)[k]! = (matrix[r]!)[k]! := by
            intro s
            exact (extra_swap_cell_readback matrix rank pivot j hr hp hji s k).trans (if_neg same)
          have interval : (Usize.wrapping_add j 1#usize).val ≤ k ↔ j.val ≤ k := by rw [next]; omega
          simpa only [frame, interval] using read
    · refine ⟨matrix, by simp only [extraSwapModel, hj, ite_false], ?_⟩
      intro r k hk
      have outside : ¬j.val ≤ k := by change ¬j.val < 5 at hj; omega
      rw [if_neg outside]

/-- Source-backed full-row permutation, rather than only successful step facts. -/
theorem extra_mask_swap_rows_readback (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank pivot : Usize) (hr : rank.val < 4) (hp : pivot.val < 4) :
    ∃ out, prover.extra_mask_swap_rows matrix rank pivot = ok out ∧
      ∀ r k : Nat, k < 5 → (out[r]!)[k]! =
        if r = rank.val then (matrix[pivot.val]!)[k]!
        else if r = pivot.val then (matrix[rank.val]!)[k]!
        else (matrix[r]!)[k]! := by
  rw [extra_mask_swap_rows_spec platform]
  obtain ⟨out, hout, post⟩ := extra_swap_model_readback platform rank pivot hr hp 5 matrix 0#usize (by decide)
  refine ⟨out, hout, ?_⟩
  intro r k hk
  simpa only [show (0#usize).val = 0 from rfl, Nat.zero_le, ite_true] using post r k hk

#print axioms extra_swap_model_readback
#print axioms extra_mask_swap_rows_readback
end PTOP.R2L
end
