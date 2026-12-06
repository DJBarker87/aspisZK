import SatCopyCore

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.Satisfier.Pole
open PTOP.ComposeCheckZero
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
attribute [local irreducible] R0P.copyLinks
variable {F : Type} [Field F]

/-- Lambda zero erases all pattern limbs, independently of the witness. -/
theorem pattern_zero (o : Fin 16 → F) (p : Fin 14) :
    R0P.copyPatternValuesLiteral o 0 p = 0 := by
  rw [R0P.copy_pattern_values_eq]
  apply Finset.sum_eq_zero
  intro i _
  rw [zero_pow (by omega : i.val+1 ≠ 0),zero_mul]

theorem accumulated_zero (o : Fin 16 → F) (b : Fin 1024)
    (index : Nat) (variant : R0P.Variant) :
    PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel b))
      0 index variant = tagRow (copyPub index variant) b := by
  change R0P.copyLinks.foldl
    (R0P.copyAccumulateRow (copyPub index variant) (R0P.copyPatternValuesLiteral o 0)
      (R0P.copySelectors (R0P.rowSel b))) ⟨0,0,0,0⟩ = _
  apply tag_fold
  · intro l _ _; exact pattern_zero o l.producer.pattern
  · intro l _ _; exact pattern_zero o l.consumer.pattern

/-- A producer pole can make the cleared copy residual nonzero for EVERY
helper value. This pure row is not yet an actual-material counterexample. -/
theorem producer_pole_residual (chi helper : F) :
    R0P.copyResidual
      (⟨![chi,chi+2],![1,1],![0,0],![0,0]⟩ : R0P.CopyRowExtension F)
      helper chi = 2*chi^2 := by
  simp [R0P.copyResidual]
  ring

theorem producer_pole_nonzero (chi helper : F) (h2 : (2 : F) ≠ 0) (hc : chi ≠ 0) :
    R0P.copyResidual
      (⟨![chi,chi+2],![1,1],![0,0],![0,0]⟩ : R0P.CopyRowExtension F)
      helper chi ≠ 0 := by
  rw [producer_pole_residual]
  exact mul_ne_zero h2 (pow_ne_zero 2 hc)

#print axioms accumulated_zero
#print axioms producer_pole_nonzero
end PTOP.Satisfier.Pole
end
