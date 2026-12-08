import R2LAttemptCCoverageBuild
import R2LAttemptCInactive

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The emitted dependent subtraction has the same complete raw cell action
as coverage_balance. The equation includes every subtraction failure. -/
theorem guard4_semantic_with_dependent_body_spec (dep v : SemanticCells) (j : Usize) :
    prover.guard4.semantic_with_dependent_loop.body dep v j =
      indexedStep 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageBalanceAction dep) v j := by
  exact guard3_coverage_balance_body_spec dep v j

theorem guard4_semantic_with_dependent_loop_spec (platform : I1.PlatformWord64)
    (dep v : SemanticCells) (j : Usize) :
    prover.guard4.semantic_with_dependent_loop dep v j =
      indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageBalanceAction dep) (271-j.val) v j := by
  unfold prover.guard4.semantic_with_dependent_loop
  simp only [guard4_semantic_with_dependent_body_spec]
  exact indexed_loop_spec 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (coverageBalanceAction dep) (indexed_usize_progress platform 271 (by decide)) v j

/-- The source constructs the semantic column before testing inactivity.
Only an inactive row subtracts the dependent column; all subcall failures remain. -/
theorem guard4_semantic_with_dependent_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (active : Array U16 64#usize)
    (lane row : Usize) (dep : SemanticCells) :
    prover.guard4.semantic_with_dependent alpha active lane row dep = (do
      let v ← prover.guard3.coverage_semantics (Array.repeat 271#usize aspis_core.field.QM31.ZERO)
        alpha lane row
      let inactive ← prover.guard4.inactive active row
      if inactive then
        indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (coverageBalanceAction dep) 271 v 0#usize
      else ok v) := by
  simp only [prover.guard4.semantic_with_dependent, guard4_semantic_with_dependent_loop_spec platform,
    show (0#usize).val = 0 from rfl, Nat.sub_zero]

#print axioms guard4_semantic_with_dependent_body_spec
#print axioms guard4_semantic_with_dependent_loop_spec
#print axioms guard4_semantic_with_dependent_spec
end PTOP.R2L.C
end
