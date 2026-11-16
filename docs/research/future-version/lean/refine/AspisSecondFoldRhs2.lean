import AspisSecondFoldModel
import AspisSecondFoldCut

set_option maxHeartbeats 800000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- Full fold_sums.rhs2 refinement on the explicitly stated byte/geometry and
challenge compatibility domain. Earlier fold_sums computations are required
only to have returned success. The guarded Context projection is separate. -/
theorem second_fold_rhs2 (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry) (hook : Hook)
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (hlen : openings.val.length = 22*832)
    (hg : ∀ (i : Usize) (hi : i.val < 22), ∃ a : Array aspis_core.field.M31 5#usize,
      aspis_r1_cost_probe.verifier.QueryGeometry.for_query geometry i = .ok a ∧
      ∀ k : Fin 5, CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) = (modelGeometry (q ⟨i.val,hi⟩) k)⁻¹)
    (hf : ∀ i : Fin 22, ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings i.val)) k.val)) =
        some (d.V (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q i)) k)))
    (ca : CanonE (alpha.val[1]'(by simp)))
    (ea : absE (alpha.val[1]'(by simp)) = d.alpha1)
    (sums : FoldSums) (hsums : fold_sums openings queries rho alpha g geometry hook = .ok (.Ok sums)) :
    CanonE sums.rhs2 ∧ absE sums.rhs2 = AspisFuture.StageD.rhs2Of
      (algebraMap QM31Exact AspisWideTower.WideExact) (absQM31 rho)
      (AspisR1.QueryResidualBridge.values d q) := by
  obtain ⟨c,fresh,second,right,a,values,hc,hfresh,hsecond,ha,hvalues,hz⟩ :=
    second_fold_cut openings queries rho alpha g geometry hook sums hsums
  have ealpha : a = alpha.val[1]'(by simp) := by
    simpa [Array.index_usize] using ha.symm
  subst a
  obtain ⟨fresh',second',right',values',z,hfresh',hsecond',hvalues',hz',cz,ez⟩ :=
    second_fold_model openings queries rho cr geometry q d hlen hg hf c hc _ ca ea
  have efresh : fresh' = fresh := Result.ok.injEq.mp (hfresh'.symm.trans hfresh)
  subst fresh'
  have esecond : second' = second ∧ right' = right := by
    simpa only [Result.ok.injEq,Prod.mk.injEq,true_and] using hsecond'.symm.trans hsecond
  rcases esecond with ⟨esecond,eright⟩
  subst second'
  subst right'
  have evalues : values' = values := Result.ok.injEq.mp (hvalues'.symm.trans hvalues)
  subst values'
  have erhs : z = sums.rhs2 := Result.ok.injEq.mp (hz'.symm.trans hz)
  simpa only [erhs] using And.intro cz ez

#print axioms second_fold_rhs2
end AspisRefine
