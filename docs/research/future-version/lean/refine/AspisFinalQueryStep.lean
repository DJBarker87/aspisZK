import AspisFinalPairInner
import AspisFinalPublicDots

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx

theorem final_query_step (p : aspis_r1_cost_probe.verifier.Prepared)
    (g : aspis_r1_cost_probe.verifier.QueryGeometry) (r : FinalChallenges) (pairs : PairTable)
    (it : core.ops.range.Range Usize) (d : KbyKDot) (power : aspis_core.field.QM31)
    (he : it.end = 22#usize) (hi : it.start.val < 22)
    (gs : g.start = 0#usize) (gl : 22 ≤ g.line_z.val.length)
    (cg : ∀ j : Fin 22, CanonM31 (g.line_z.val.getD j.val aspis_core.field.M31.ZERO))
    (cr : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val))
    (capture : ∀ q : Fin 3, finalPairRow r q.val (pairs.val[q.val]'(by simp)))
    (bd : finalKDotBound d) (count : d.count.val = it.start.val)
    (cp : CanonQM31 power) (rho : CanonQM31 p.rho) :
    ∃ it' d' power', query_weight_mle_pairs_loop0.body p g pairs it d power =
        Result.ok (ControlFlow.cont (it',d',power')) ∧
      it'.start.val = it.start.val+1 ∧ it'.end = 22#usize ∧
      finalKDotBound d' ∧ d'.count.val = it'.start.val ∧ CanonQM31 power' ∧
      absQM31 power' = absQM31 power * absQM31 p.rho ∧
      finalAbsDot d'.dot = finalAbsDot d.dot + absQM31 power *
        finalQueryProduct r (2*(absM31 (g.line_z.val.getD it.start.val aspis_core.field.M31.ZERO))^2-1) := by
  obtain ⟨it',hx,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hi)
  let z := g.line_z.val.getD it.start.val aspis_core.field.M31.ZERO
  have cz : CanonM31 z := cg ⟨_,hi⟩
  have hoff : Usize.wrapping_sub it.start g.start = it.start := by
    rw [gs]; apply UScalar.val_eq_imp
    simpa using usize_sub_no_wrap it.start 0#usize (by simp)
  have hz : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31)
      g.line_z it.start = Result.ok z := by
    simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,
      alloc.vec.Vec.getElem?_Nat_eq]
    simp [z,List.getD,List.getElem?_eq_getElem (show it.start.val < g.line_z.val.length by omega)]
  have hz' := hz
  simp only [alloc.vec.Vec.index_slice_index] at hz'
  obtain ⟨s,t,node,hh,ht,hn,cn,en⟩ := final_line_expanded z cz
  obtain ⟨product,hprod,cprod,eprod⟩ := final_pair_inner_refines r pairs node cn cr capture
  obtain ⟨d',hd,cd,bd',ed⟩ := final_kby_push_refines d power product bd (by omega) cp cprod
  obtain ⟨power',hp,cp',ep⟩ := qm31_mul_refines power p.rho cp rho
  refine ⟨it',d',power',?_,hs,he'.trans he,bd',by omega,cp',ep,?_⟩
  · simp [query_weight_mle_pairs_loop0.body,hx,hoff,hz',hh,ht,hn,hprod,hd,hp,
      core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_lift]
  · rw [ed,eprod,en]

#print axioms final_query_step
end AspisRefine
