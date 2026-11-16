import AspisSecondFoldCubic
import AspisFinalPublicDots
import AspisSecondFoldStep

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- The two emitted public accessors execute identical reduction code. -/
theorem second_eby_value_eq_finish (d : EbyKDot) : EbyKDot.value d = EbyKDot.finish d := by
  rfl

/-- Exact four-dot finishing helper, including canonicality. -/
theorem second_finish_e4 (dots : SecondDots)
    (bd : ∀ k : Fin 4, finalEDotBound (dots.val[k.val]'(by simp))) :
    ∃ v : SecondValues, finish_e4 dots = .ok v ∧
      ∀ k : Fin 4, CanonE (v.val[k.val]'(by simp)) ∧
        absE (v.val[k.val]'(by simp)) = finalAbsEDot (dots.val[k.val]'(by simp)) := by
  obtain ⟨v0,h0,c0,e0⟩ := final_eby_finish_refines _ (bd 0)
  obtain ⟨v1,h1,c1,e1⟩ := final_eby_finish_refines _ (bd 1)
  obtain ⟨v2,h2,c2,e2⟩ := final_eby_finish_refines _ (bd 2)
  obtain ⟨v3,h3,c3,e3⟩ := final_eby_finish_refines _ (bd 3)
  change EbyKDot.finish (dots.val[0]'(by simp)) = .ok v0 at h0
  change EbyKDot.finish (dots.val[1]'(by simp)) = .ok v1 at h1
  change EbyKDot.finish (dots.val[2]'(by simp)) = .ok v2 at h2
  change EbyKDot.finish (dots.val[3]'(by simp)) = .ok v3 at h3
  refine ⟨Array.make 4#usize [v0,v1,v2,v3],?_,?_⟩
  · simp [finish_e4,Array.index_usize,second_eby_value_eq_finish,h0,h1,h2,h3]
  · intro k
    rcases k with ⟨k,hk⟩
    interval_cases k
    · exact ⟨c0,e0⟩
    · exact ⟨c1,e1⟩
    · exact ⟨c2,e2⟩
    · exact ⟨c3,e3⟩

/-- The final cubic consumes the actual finished dot values. -/
theorem second_finish_cubic (dots : SecondDots)
    (bd : ∀ k : Fin 4, finalEDotBound (dots.val[k.val]'(by simp)))
    (alpha : aspis_core.field.wide_exact.WideExact) (ca : CanonE alpha) :
    ∃ v z, finish_e4 dots = .ok v ∧ cubic alpha v = .ok z ∧ CanonE z ∧
      absE z = finalCubic (absE alpha) (fun k => finalAbsEDot (dots.val[k.val]'(by simp))) := by
  obtain ⟨v,hv,ev⟩ := second_finish_e4 dots bd
  obtain ⟨z,hz,cz,ez⟩ := final_cubic_refines alpha v ca (fun k => (ev k).1)
  refine ⟨v,z,hv,hz,cz,?_⟩
  rw [ez]
  congr 1
  funext k
  exact (ev k).2

#print axioms second_eby_value_eq_finish
#print axioms second_finish_e4
#print axioms second_finish_cubic
end AspisRefine
