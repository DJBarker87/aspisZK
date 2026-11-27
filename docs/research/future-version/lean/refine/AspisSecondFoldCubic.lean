import AspisWideArithmeticRefine
import AspisSecondFoldAlgebra

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The actual emitted cubic helper, for any four canonical dot values. It
does not assume those values were produced by second_fold. -/
theorem final_cubic_refines (alpha : aspis_core.field.wide_exact.WideExact)
    (h : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (ca : CanonE alpha) (ch : ∀ k : Fin 4, CanonE (h.val[k.val]'(by simp))) :
    ∃ z, aspis_r1_cost_probe.verifier.candidate.one_tx.cubic alpha h = Result.ok z ∧
      CanonE z ∧ absE z = finalCubic (absE alpha) (fun k => absE (h.val[k.val]'(by simp))) := by
  obtain ⟨a,ha,ca',ea⟩ := wide_mul_refines alpha (h.val[3]'(by simp)) ca (ch 3)
  obtain ⟨b,hb,cb,eb⟩ := wide_add_refines (h.val[2]'(by simp)) a (ch 2) ca'
  obtain ⟨c,hc,cc,ec⟩ := wide_mul_refines alpha b ca cb
  obtain ⟨d,hd,cd,ed⟩ := wide_add_refines (h.val[1]'(by simp)) c (ch 1) cc
  obtain ⟨e,he,ce,ee⟩ := wide_mul_refines alpha d ca cd
  obtain ⟨z,hz,cz,ez⟩ := wide_add_refines (h.val[0]'(by simp)) e (ch 0) ce
  refine ⟨z,?_,cz,?_⟩
  · simp [aspis_r1_cost_probe.verifier.candidate.one_tx.cubic,Array.index_usize,
      ha,hb,hc,hd,he,hz]
  · unfold finalCubic
    rw [ez,ee,ed,ec,eb,ea]
    simp

#print axioms final_cubic_refines
end AspisRefine
