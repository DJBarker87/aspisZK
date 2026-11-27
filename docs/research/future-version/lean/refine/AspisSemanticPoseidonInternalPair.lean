import AspisSemanticPoseidonInternalEven
import AspisSemanticPoseidonInternalOdd
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon
attribute [local irreducible] R0P.poseidonInternalConstants

/-- Actual seven-term interpolated internal pair against the unchanged model pair. -/
theorem state_interpolated_internal_pair_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state low : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∃ out, interpolated_internal_pair state low = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonInterpolatedInternalPair (fun k => absQM31 (arrayAt state k))
          (fun k => absQM31 (arrayAt low k)) j) := by
  obtain ⟨even,heven,ceven,eeven⟩ := state_internal_even_refines low hl
  obtain ⟨odd,hodd,codd,eodd⟩ := state_internal_odd_refines low hl
  obtain ⟨a,ha,ca,ea⟩ := state_internal_round_refines state even hc ceven
  obtain ⟨out,ho,co,eo⟩ := state_internal_round_refines a odd ca codd
  dsimp only [stateInternalWeights,stateInternalEven] at heven
  dsimp only [stateInternalWeights,stateInternalOdd] at hodd
  refine ⟨out,?_,co,?_⟩
  · simp only [interpolated_internal_pair,state_internal_weights_map contract low,
      state_internal_even_map contract,state_internal_odd_map contract,lift,bind_ok,heven,hodd,ha,ho]
  · intro j
    rw [eo,funext ea,eeven,eodd]
    rfl

#print axioms state_interpolated_internal_pair_refines
end AspisRefine.Semantic
