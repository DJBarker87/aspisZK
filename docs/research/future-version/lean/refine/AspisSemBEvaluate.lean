import AspisSemBEvaluateNative
import AspisSemanticCompositionModel
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] R0P.copyEvaluateWithSelectors R0P.copyActiveLiteral

/-- Exact P2-SEM round-nine consumer fact at the actual caller parameters.
Only the existing array-map contract and canonical lambda/chi producer domains
precede its required universally quantified opening/helper/selector interface. -/
theorem SemBFact_evaluate_with_selectors
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (p : SemanticPublic) (lambda chi : aspis_core.field.QM31)
    (clam : CanonQM31 lambda) (cchi : CanonQM31 chi) :
    ∀ (a : Array aspis_core.field.QM31 16#usize)
      (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) →
      (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource p a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual=
          (R0P.copyEvaluateWithSelectors
            (fun j => absQM31 (arrayAt a j)) (absQM31 h1)
            (absSelectors s) (absQM31 lambda) (absQM31 chi)
            p.transition.live_snapshot.next_pair_index.val
            (absVariant p.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s) := by
  intro a h1 s ca ch1 ch cl
  let v := match p.variant with
    | .PrivateTransfer => aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.PrivateTransfer
    | .Withdrawal => aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Withdrawal
  have hv : copy_variant p.variant=.ok v := by cases h : p.variant <;> simp only [copy_variant,v,h]
  have ev : semBCopyVariant v=absVariant p.variant := by cases h : p.variant <;> simp only [v,h,semBCopyVariant,absVariant]
  obtain ⟨out,ho,co,ca0,eo,ea⟩ := SemBFact_evaluate_with_selectors_native ContractMap a h1 s lambda chi
    p.transition.live_snapshot.next_pair_index v ca ch1 ch cl clam cchi
  refine ⟨out,?_,co,ca0,?_,ea⟩
  · simp only [compositionCopySource,hv,ho,bind_tc_eq,bind_ok]
  · simpa only [ev] using eo

#check SemBFact_evaluate_with_selectors
#print axioms SemBFact_evaluate_with_selectors
end AspisRefine.Semantic
