import AspisSemBMaskFinish
import AspisSemBPointSelectors
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
open scoped BigOperators
attribute [local irreducible] semBMaskHighSum semBMaskLowValue semBMaskGroup semBMaskNat

/-- Complete native optimized active mask on arbitrary canonical selectors.
The grouping and low-bit formulas are proved, not selector hypotheses. -/
theorem SemBFact_Selectors_active_mask_basis (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, Selectors.active_mask_basis s=.ok out ∧ CanonQM31 out ∧
      absQM31 out=R0P.copyActiveLiteral (absSelectors s) := by
  let zero := Array.repeat 7#usize aspis_core.field.QM31.ZERO
  have cz : ∀ j, CanonQM31 (arrayAt zero j) := by
    intro j
    simpa only [zero,semB_repeat_at] using qm31_zero_canon
  obtain ⟨high,hhigh,chigh,ehigh⟩ := semB_mask_high_loop s zero 0#usize ch cz
  obtain ⟨out,hout,cout,eout⟩ := semB_mask_finish_loop s high aspis_core.field.QM31.ZERO 0#usize cl chigh qm31_zero_canon
  refine ⟨out,?_,cout,?_⟩
  · simp only [Selectors.active_mask_basis,show Array.repeat 7#usize aspis_core.field.QM31.ZERO=zero from rfl,
      hhigh,hout,uncurry,bind_ok]
  · rw [eout]
    simp only [absQM31_zero,zero_add,semBMaskFinishSum,show (0#usize).val=0 from by scalar_tac,
      List.drop_zero,List.finRange,List.map_ofFn,List.sum_ofFn,ehigh,zero,semB_repeat_at,absQM31_zero,zero_add]
    simpa only [Function.comp_def] using semB_mask_basis_model s

theorem SemBFact_Selectors_active (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, Selectors.active s=.ok out ∧ CanonQM31 out ∧
      absQM31 out=R0P.copyActiveLiteral (absSelectors s) :=
  SemBFact_Selectors_active_mask_basis s ch cl

#check SemBFact_Selectors_active_mask_basis
#check SemBFact_Selectors_active
#print axioms SemBFact_Selectors_active_mask_basis
#print axioms SemBFact_Selectors_active
end AspisRefine.Semantic
