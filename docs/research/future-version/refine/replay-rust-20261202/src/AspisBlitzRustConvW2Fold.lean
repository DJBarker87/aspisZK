import AspisFirstBatchPredicate
import AspisFirstBatchModel
import AspisFirstPhysicalComparison
import AspisFirstGammaProducer
import AspisRelationEquality

set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW2
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisRefine

/-- Reverse comparison on an actual computed fold result. Native fold_sums
success is deliberately retained: this theorem closes the comparison row,
not the allocation/producer residual. Input representations are the same as
in first_batch_refines and can be obtained from authentication off collision. -/
theorem first_fold_comparison_converse
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31) (cr : CanonQM31 rho)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (ca : CanonE (alpha.val[0]'(by simp)))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (gamma : aspis_core.field.wide_exact.WideExact) (cgamma : CanonE gamma)
    (hpowers : aspis_r1_cost_probe.weights.powers 29#usize gamma = Result.ok g)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry)
    (hg : aspis_r1_cost_probe.verifier.QueryGeometry.for_range queries 0#usize 22#usize = Result.ok (.Ok geometry))
    (sb : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j
      (first_base_window_bound openings (Nat.le_trans (by decide) hlen) j)))
    (se : ∀ w : Fin 3, ∀ j : Fin 22, FirstExtensionScan (firstQuery608 openings j
      (first_extension_window_bound openings (Nat.le_trans (by decide) hlen) j)) w.val)
    (sr : ∀ j : Fin 22, FirstRightScan (Parser.byteSlice openings (j.val*832) 832))
    (sums : aspis_r1_cost_probe.verifier.candidate.one_tx.FoldSums)
    (accepted : aspis_r1_cost_probe.verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry .NONE = Result.ok (.Ok sums))
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (hq : ∀ j : Fin 22, (queries.val[j.val]'(by simp)).val = (q j).val)
    (halpha : absE (alpha.val[0]'(by simp)) = d.alpha0)
    (hgamma : absE gamma = d.gamma)
    (hw : FirstInitialRepresentation openings hlen q d)
    (hv : FirstSelectedRepresentation openings queries q d)
    (model : AspisAcceptance.FirstBatch (algebraMap QM31Exact AspisWideTower.WideExact) (absQM31 rho) d q) :
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact sums.lhs1 sums.rhs1 = Result.ok false := by
  have gp := first_gamma_producer gamma cgamma g hpowers
  obtain ⟨cl,crhs,vl,vr⟩ := first_batch_physical reserve openings hlen queries rho cr alpha ca g
    (fun j => (gp j).1) geometry hg sb se sr sums accepted
  have gl (l : Fin 29) : absE (g.val[l.val]'(by simp)) = d.gamma^l.val := by
    rw [(gp l).2,hgamma]
  have left := first_physical_cubic_model openings hlen queries rho g q d hq hw gl
  have right := first_physical_rhs_model openings queries rho q d hv
  have va := congrArg (fun a : AspisWideTower.WideExact => firstCubic a
    (firstPhysicalChannel openings hlen queries rho g 0) (firstPhysicalChannel openings hlen queries rho g 1)
    (firstPhysicalChannel openings hlen queries rho g 2) (firstPhysicalChannel openings hlen queries rho g 3)) halpha
  unfold AspisAcceptance.FirstBatch AspisPairResidual.firstResiduals at model
  simp only [mul_sub,Finset.sum_sub_distrib] at model
  have equation := sub_eq_zero.mp model
  have equal : absE sums.lhs1 = absE sums.rhs1 := by
    rw [← left,← right] at equation
    rw [vl,va,vr]
    exact equation
  rw [Relation.wide_ne_refines sums.lhs1 sums.rhs1 cl crhs]
  simp only [equal,ne_eq,not_true_eq_false,decide_false]

#check first_fold_comparison_converse
#print axioms first_fold_comparison_converse
end AspisBlitzRustConvW2
end
