import MeterSteps

namespace V2.Campaign.Meter
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.Explicit
open AspisV2.aspis_r1_cost_probe f5w24_format
open ControlFlow
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

set_option maxHeartbeats 2500000

theorem folds : ∀ t cert v, Cost (final_rounds_g t cert v) 18 := by
  intros
  unfold Cost final_rounds_g final_rounds_g_loop
  apply iterate (fun (it,_,_,_) k => ∃ i, it = finalRange i ∧ i.val ≤ 6 ∧
    18 ≤ 3*i.val + k) (by exact ⟨0#usize,rfl,by decide,by simp⟩)
  rintro ⟨it,u,x,y⟩ k ⟨i,rfl,hi,hk⟩
  dsimp only [final_rounds_g_loop_body]
  by_cases h : i.val < 6
  · rw [next_round i h]
    have plus : (inc i).val = i.val + 1 := addSmall _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega)
    walk
    bill (scalarF _ _ _ _)
    walk
    exact ⟨inc i,rfl,by omega,by omega⟩
  · have eq : i = 6#usize := UScalar.val_eq_imp _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega)
    subst i
    have stop : core.iter.range.IteratorRange.next core.iter.range.StepUsize (finalRange 6#usize) =
        Result.ok (none,finalRange 6#usize) := by
      simp [core.iter.range.IteratorRange.next,finalRange,core.iter.range.StepUsize,
        core.iter.range.UScalarStep,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt]
    rw [stop]
    walk

theorem finalChecks : ∀ p m c r g b s w, Cost (final_sumcheck_checks_f5 p m c r g b s w) 21 := by
  intros
  unfold Cost final_sumcheck_checks_f5 TranscriptF5_resume
  walk
  bill (scalarF _ _ _ _)
  walk
  bill (folds _ _ _)
  walk

theorem query : ∀ t r b, Cost (TranscriptF5_queries t r b) 17 := by
  intros
  unfold Cost TranscriptF5_queries
  walk
  bill (absorb _ _ _)
  walk
  bill (scanLoop _ _ _ _ _ _ _)
  walk

theorem affine : ∀ t r b, Cost (TranscriptF5_sample_affine_g t r b) 60 := by
  intros
  unfold Cost TranscriptF5_sample_affine_g hostInto
  walk
  bill (absorb _ _ _)
  walk
  bill (affineLoop _ _ _ _ _)
  walk

theorem ood : ∀ t b s, Cost (sample_ood_f_simul t b s) 50 := by
  intros
  unfold Cost sample_ood_f_simul hostInto
  walk
  bill (outside _ _ _ _ _)
  walk

theorem semantic : ∀ p o b s, Cost (read_state_f5_with_slices p o b s) 82 := by
  intros
  unfold Cost read_state_f5_with_slices hostDigest
  walk
  all_goals bill (rows _ _ _ _ _)
  all_goals walk

theorem preparation : ∀ p o b s g, Cost (PreparedF5W24_from_proof_with_slices p o b s g) 224 := by
  intros
  unfold Cost PreparedF5W24_from_proof_with_slices
  walk
  bill (semantic _ _ _ _)
  walk
  bill (ood _ _ _)
  walk
  bill (initial _ _ _)
  walk
  bill (affine _ _ _)
  walk
  bill (scalarF _ _ _ _)
  walk
  bill (scalarG _ _ _ _)
  walk
  bill (scalarG _ _ _ _)
  walk
  bill (query _ _ _)
  walk
  bill (scalarF _ _ _ _)
  walk

#print axioms preparation
#print axioms finalChecks

end
end V2.Campaign.Meter
