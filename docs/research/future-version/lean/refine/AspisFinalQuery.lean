import AspisFinalQueryLoop

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx
open scoped BigOperators

/-- Complete pair-expansion function on the canonical geometry domain.
All pair capture, no-wrap and dot invariants are discharged internally. -/
theorem final_query_weight_refines (p : aspis_r1_cost_probe.verifier.Prepared)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry) (r : FinalChallenges)
    (gs : g.start = 0#usize) (gl : 22 ≤ g.line_z.val.length)
    (cg : ∀ j : Fin 22, CanonM31 (g.line_z.val.getD j.val aspis_core.field.M31.ZERO))
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val)) (rho : CanonQM31 p.rho) :
    ∃ z, query_weight_mle_pairs p g r = Result.ok (.Ok z) ∧ CanonQM31 z ∧
      absQM31 z = ∑ j : Fin 22, absQM31 p.rho ^ j.val *
        finalQueryProduct r (2*(absM31 (g.line_z.val.getD j.val aspis_core.field.M31.ZERO))^2-1) := by
  obtain ⟨pairs,hpairs,epairs⟩ := final_pair_capture r cr
  obtain ⟨d,hd,bd,count,ed⟩ := final_kby_new
  obtain ⟨z,hz,cz,ez⟩ := final_query_loop_refines p g r pairs gs gl cg cr epairs rho
    ⟨0#usize,22#usize⟩ d aspis_core.field.QM31.ONE rfl (by simp) bd count qm31_one_canon
    (by simp [absQM31_one])
  refine ⟨z,?_,cz,?_⟩
  · simpa only [query_weight_mle_pairs,hpairs,hd,aspis_r1_cost_probe.compact.QUERIES,bind_ok] using hz
  · have hsum : absQM31 z = ∑ j ∈ Finset.range 22, absQM31 p.rho ^ j *
        finalQueryProduct r (2*(absM31 (g.line_z.val.getD j aspis_core.field.M31.ZERO))^2-1) := by
      simpa [ed] using ez
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    exact hsum

#print axioms final_query_weight_refines
end AspisRefine
