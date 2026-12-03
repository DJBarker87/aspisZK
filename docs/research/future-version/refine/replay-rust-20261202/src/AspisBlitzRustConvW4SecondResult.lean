import AspisBlitzRustConvW4Fold
import AspisBlitzRustConvW4Budget
import AspisSecondFoldRhs2
import AspisRelationEquality

set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe

/-- Whole native fold producer and exact second result, with neither
coefficient success nor fold_sums success as a premise. -/
theorem second_fold_result_converse (success : ProposedVerifierTryReserveExactSuccess25015)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (hlen : openings.val.length = 22*832)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (ca : ∀ j : Fin 2, CanonE (alpha.val[j.val]'(by simp; omega)))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (cg : ∀ j : Fin 29, CanonE (g.val[j.val]'(by simp)))
    (geometry : verifier.QueryGeometry)
    (hg : verifier.QueryGeometry.for_range queries 0#usize 22#usize = .ok (.Ok geometry))
    (sb : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j
      (first_base_window_bound openings (by omega) j)))
    (se : ∀ w : Fin 3, ∀ j : Fin 22, FirstExtensionScan (firstQuery608 openings j
      (first_extension_window_bound openings (by omega) j)) w.val)
    (sr : ∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val*832) 832))
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (gm : ∀ (i : Usize) (hi : i.val < 22), ∃ a : Array aspis_core.field.M31 5#usize,
      verifier.QueryGeometry.for_query geometry i = .ok a ∧ ∀ k : Fin 5,
        CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) = (modelGeometry (q ⟨i.val,hi⟩) k)⁻¹)
    (hf : ∀ i : Fin 22, ∀ k : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf (finalSecondRecord openings i.val)) k.val)) =
        some (d.V (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) (q i)) k)))
    (ea : absE (alpha.val[1]'(by simp)) = d.alpha1)
    (target : aspis_core.field.wide_exact.WideExact) (ct : CanonE target)
    (model : absE target = AspisFuture.StageD.rhs2Of
      (algebraMap QM31Exact AspisWideTower.WideExact) (absQM31 rho)
      (AspisR1.QueryResidualBridge.values d q)) :
    ∃ sums, verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry .NONE = .ok (.Ok sums) ∧ sums.rhs2 = target := by
  obtain ⟨sums,hsums⟩ := fold_sums_success 25015 success reserve (by decide) openings hlen queries rho cr alpha ca
    g cg geometry hg sb se sr q d gm hf ea
  obtain ⟨cs,es⟩ := second_fold_rhs2 openings queries rho cr alpha g geometry .NONE q d hlen gm hf
    (ca ⟨1,by decide⟩) ea sums hsums
  exact ⟨sums,hsums,Relation.absE_injective_on sums.rhs2 target cs ct (es.trans model.symm)⟩

#check second_fold_result_converse
#print axioms second_fold_result_converse
end AspisBlitzRustConvW4
end
