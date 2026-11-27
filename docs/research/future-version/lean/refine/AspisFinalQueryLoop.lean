import AspisFinalQueryStep

set_option maxHeartbeats 600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx
open scoped BigOperators

/-- The actual outer loop, with raw-state bounds discharged at every push. -/
theorem final_query_loop_refines (p : aspis_r1_cost_probe.verifier.Prepared)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry) (r : FinalChallenges) (pairs : PairTable)
    (gs : g.start = 0#usize) (gl : 22 ≤ g.line_z.val.length)
    (cg : ∀ j : Fin 22, CanonM31 (g.line_z.val.getD j.val aspis_core.field.M31.ZERO))
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val))
    (capture : ∀ q : Fin 3, finalPairRow r q.val (pairs.val[q.val]'(by simp)))
    (rho : CanonQM31 p.rho)
    (it : core.ops.range.Range Usize) (d : KbyKDot) (power : aspis_core.field.QM31)
    (he : it.end = 22#usize) (hi : it.start.val ≤ 22)
    (bd : finalKDotBound d) (count : d.count.val = it.start.val)
    (cp : CanonQM31 power) (ep : absQM31 power = absQM31 p.rho ^ it.start.val) :
    ∃ z, query_weight_mle_pairs_loop0 it p g pairs d power = Result.ok (.Ok z) ∧
      CanonQM31 z ∧ absQM31 z = finalAbsDot d.dot +
        ∑ j ∈ Finset.Ico it.start.val 22, absQM31 p.rho ^ j *
          finalQueryProduct r (2*(absM31 (g.line_z.val.getD j aspis_core.field.M31.ZERO))^2-1) := by
  have aux (n : Nat) : ∀ (it : core.ops.range.Range Usize) (d : KbyKDot)
      (power : aspis_core.field.QM31), it.end = 22#usize → it.start.val+n = 22 →
      finalKDotBound d → d.count.val = it.start.val → CanonQM31 power →
      absQM31 power = absQM31 p.rho ^ it.start.val →
      ∃ z, query_weight_mle_pairs_loop0 it p g pairs d power = Result.ok (.Ok z) ∧
        CanonQM31 z ∧ absQM31 z = finalAbsDot d.dot +
          ∑ j ∈ Finset.Ico it.start.val 22, absQM31 p.rho ^ j *
            finalQueryProduct r (2*(absM31 (g.line_z.val.getD j aspis_core.field.M31.ZERO))^2-1) := by
    induction n with
    | zero =>
      intro it d power he hn bd count cp ep
      obtain ⟨z,hz,cz,ez⟩ := final_kby_finish_refines d bd
      have hstart : it.start.val = 22 := by omega
      have hx := Final.range_next_none it (by simp [he]; omega)
      refine ⟨z,?_,cz,?_⟩
      · unfold query_weight_mle_pairs_loop0
        rw [loop]
        simp [query_weight_mle_pairs_loop0.body,hx,hz]
      · simpa [hstart] using ez
    | succ n ih =>
      intro it d power he hn bd count cp ep
      have hj : it.start.val < 22 := by omega
      obtain ⟨it',d',power',hh,hs,he',bd',count',cp',ep',ed⟩ := final_query_step p g r pairs
        it d power he hj gs gl cg cr capture bd count cp rho
      have epp : absQM31 power' = absQM31 p.rho ^ it'.start.val := by rw [ep',ep,hs,pow_succ]
      obtain ⟨out,ho,co,eo⟩ := ih it' d' power' he' (by omega) bd' count' cp' epp
      refine ⟨out,?_,co,?_⟩
      · unfold query_weight_mle_pairs_loop0 at ho ⊢
        rw [loop]
        simpa only [hh,bind_ok] using ho
      · rw [ed,ep,hs] at eo
        rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        simpa only [add_assoc] using eo
  exact aux (22-it.start.val) it d power he (by omega) bd count cp ep

#print axioms final_query_loop_refines
end AspisRefine
