import AspisBlitzRustConvW4Fold
import AspisBlitzRustConvW2Fold

set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe

/-- First-fold comparison with the producer constructed, not assumed. -/
theorem first_fold_converse (N : Nat) (success : TryReserveExactSucceedsUpTo N)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact) (bound : 3328 ≤ N)
    (openings : Slice U8) (hlen : openings.val.length = 22*832)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (ca : ∀ j : Fin 2, CanonE (alpha.val[j.val]'(by simp; omega)))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (gamma : aspis_core.field.wide_exact.WideExact) (cgamma : CanonE gamma)
    (hpowers : weights.powers 29#usize gamma = .ok g)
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
    (hq : ∀ j : Fin 22, (queries.val[j.val]'(by simp)).val = (q j).val)
    (halpha : absE (alpha.val[0]'(by simp)) = d.alpha0)
    (hgamma : absE gamma = d.gamma)
    (hw : FirstInitialRepresentation openings (by omega) q d)
    (hv : FirstSelectedRepresentation openings queries q d)
    (model : AspisAcceptance.FirstBatch (algebraMap QM31Exact AspisWideTower.WideExact) (absQM31 rho) d q) :
    ∃ sums, verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry .NONE = .ok (.Ok sums) ∧
      core.cmp.PartialEq.ne.trait_default
        aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact sums.lhs1 sums.rhs1 = .ok false := by
  have gp := first_gamma_producer gamma cgamma g hpowers
  obtain ⟨sums,hsums⟩ := fold_sums_success N success reserve bound openings hlen queries rho cr alpha ca
    g (fun j => (gp j).1) geometry hg sb se sr q d gm hf ea
  exact ⟨sums,hsums,AspisBlitzRustConvW2.first_fold_comparison_converse reserve openings (by omega)
    queries rho cr alpha (ca ⟨0,by decide⟩) g gamma cgamma hpowers geometry hg sb se sr sums hsums
    q d hq halpha hgamma hw hv model⟩

#check first_fold_converse
#print axioms first_fold_converse
end AspisBlitzRustConvW4
end
