import AspisHonestTowerOperations

/-! Symbolic projection facts for the two scalar boundary conjuncts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestBoundaryAssembly
open AspisR1 AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
attribute [local instance] Classical.propDecidable
abbrev Data := MatchingSupport.Data WideExact
abbrev Pairing (d : Data) := MatchingSupport.AcceptedPairing d
abbrev Functional := ConcreteBinding.Functional WideExact
attribute [local irreducible] QuadraticAlgebra.instField ZMod.instField
attribute [local irreducible] RoundPairing.quarter TwoRoundComparison.boundary

theorem same_payload (o : SelectedOpeningData.Payloads)
    (W W' : Fin 29 → InitialWord WideExact) (V V' : FinalWord WideExact)
    (F F' : Fin 6 → Functional)
    (F0 F0' : Functional) (gamma kappa alpha0 alpha1 : WideExact) :
    AspisOneTx.Boundaries (SelectedOpeningData.data o W V F F0 gamma kappa alpha0 alpha1) =
      AspisOneTx.Boundaries (SelectedOpeningData.data o W' V' F' F0' gamma kappa alpha0 alpha1) := by
  unfold AspisOneTx.Boundaries SelectedOpeningData.data
  rfl

theorem of_pairing (d : Data)
    (h : Pairing d) : AspisOneTx.Boundaries d := by
  unfold AspisOneTx.Boundaries
  unfold Pairing MatchingSupport.AcceptedPairing at h
  exact ⟨h.2.1.trans (HonestTowerOperations.wide_mul _ _),
    h.2.2.trans (HonestTowerOperations.wide_mul _ _)⟩

#print axioms of_pairing
#print axioms same_payload
end AspisRefine.HonestBoundaryAssembly
