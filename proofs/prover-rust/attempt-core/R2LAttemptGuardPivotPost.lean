import R2LAttemptGuardPivot

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- First raw nonzero entry, or the end sentinel. No field interpretation is
used: a noncanonical representation of zero is compared as the source compares it. -/
def ExtraMaskPivotPost
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col start out : Usize) : Prop :=
  start.val ≤ out.val ∧ out.val ≤ 4 ∧
  (∀ r : Nat, start.val ≤ r → r < out.val →
    (matrix[r]!)[col.val]! = aspis_core.field.M31.ZERO) ∧
  (out.val < 4 → (matrix[out.val]!)[col.val]! ≠ aspis_core.field.M31.ZERO)

/-- Pure scan invariant: every skipped candidate is zero and the returned
candidate, when in range, is nonzero. The fuel bound rules out truncation. -/
theorem extra_mask_pivot_model_post (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col : Usize)
    (hc : col.val < 5) (fuel : Nat) (start : Usize)
    (hs : start.val ≤ 4) (budget : 4 ≤ start.val + fuel) :
    ∃ out, extraMaskPivotModel matrix col fuel start = ok out ∧
      ExtraMaskPivotPost matrix col start out := by
  induction fuel generalizing start with
  | zero =>
    refine ⟨start, rfl, le_refl _, hs, ?_, ?_⟩
    · intro r hlo hhi; omega
    · intro h; omega
  | succ fuel ih =>
    by_cases hp : start < 4#usize
    · by_cases hz : (matrix[start.val]!)[col.val]! = aspis_core.field.M31.ZERO
      · have next : (Usize.wrapping_add start 1#usize).val = start.val + 1 := by
          simpa only [show (1#usize).val = 1 from rfl] using
            I2.wrap_add_small platform start 1#usize
              (by change start.val+1 < 65536; change start.val < 4 at hp; omega)
        obtain ⟨out, hout, hlo, hhi, skipped, found⟩ := ih
          (Usize.wrapping_add start 1#usize) (by rw [next]; change start.val < 4 at hp; omega)
          (by rw [next]; omega)
        refine ⟨out, ?_, ?_, hhi, ?_, found⟩
        · simpa only [extraMaskPivotModel, hp, hc, hz, ite_true] using hout
        · rw [next] at hlo; omega
        · intro r hr hrout
          by_cases same : r = start.val
          · simpa only [same] using hz
          · exact skipped r (by rw [next]; omega) hrout
      · refine ⟨start, ?_, le_refl _, hs, ?_, fun _ => hz⟩
        · simp only [extraMaskPivotModel, hp, hc, hz, ite_true, ite_false]
        · intro r hlo hhi; omega
    · refine ⟨start, ?_, le_refl _, hs, ?_, ?_⟩
      · simp only [extraMaskPivotModel, hp, ite_false]
      · intro r hlo hhi; omega
      · intro h; exact False.elim (hp h)

/-- Attached minimal-stop theorem about the exact emitted loop, for every
valid column and start. It supplies success, not merely a reached-run property. -/
theorem extra_mask_pivot_minimal (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col start : Usize)
    (hc : col.val < 5) (hs : start.val ≤ 4) :
    ∃ out, prover.extra_mask_full_rank_loop1_loop0 matrix col start = ok out ∧
      ExtraMaskPivotPost matrix col start out := by
  rw [extra_mask_pivot_loop_spec platform]
  exact extra_mask_pivot_model_post platform matrix col hc (4-start.val) start hs (by omega)

#print axioms extra_mask_pivot_model_post
#print axioms extra_mask_pivot_minimal
end PTOP.R2L
end
