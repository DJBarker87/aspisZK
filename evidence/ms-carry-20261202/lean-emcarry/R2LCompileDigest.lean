import R2LCompileDigestTail

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable

/-- Total specification for arbitrary flag and limb, including limb >= 8.
The loop cannot panic or diverge, and returns false exactly when the initial
flag is false or at least one remaining word is noncanonical. -/
theorem digest_loop_spec (platform : I1.PlatformWord64)
    (digest : Array aspis_core.field.M31 8#usize) (valid : Bool) (limb : Usize) :
    forest_digest_canonical_loop digest valid limb =
      ok (decide (valid = true ∧ DigestTail digest limb.val)) := by
  let target := valid = true ∧ DigestTail digest limb.val
  obtain ⟨b, hb, ht⟩ := I2.loop_ok_inv30
    (fun st : Bool × Usize => forest_digest_canonical_loop.body digest st.1 st.2)
    (fun st => 8 - st.2.val)
    (fun st => (st.1 = true ∧ DigestTail digest st.2.val) ↔ target)
    (fun b => b = true ↔ target) (valid, limb) Iff.rfl (by
      rintro ⟨v, k⟩ hinv
      dsimp only at hinv
      rw [digest_step_spec]
      by_cases hk : k.val < 8
      · rw [ite_eq_left hk]
        refine ⟨_, rfl, ?_⟩
        have hs : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
          I2.usize_succ30 platform k (by omega)
        dsimp only
        rw [hs]
        refine ⟨?_, by omega⟩
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact (and_assoc.trans (and_congr_right (fun _ => (digest_tail_step digest k.val hk).symm))).trans hinv
      · rw [ite_eq_right hk]
        refine ⟨ControlFlow.done v, rfl, ?_⟩
        dsimp only
        have hd := digest_tail_done digest k.val (by omega)
        simpa only [hd, and_true] using hinv)
  have he : b = decide target := by
    cases b <;> by_cases h : target <;> simp_all
  unfold forest_digest_canonical_loop
  rw [hb, he]

theorem digest_spec (platform : I1.PlatformWord64)
    (digest : Array aspis_core.field.M31 8#usize) :
    forest_digest_canonical digest = ok (decide (DigestTail digest 0)) := by
  unfold forest_digest_canonical
  rw [digest_loop_spec platform]
  simp

#print axioms digest_loop_spec
#print axioms digest_spec
end PTOP.R2L.Compile
end
