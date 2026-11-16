import AspisSemBGroupBuild
import AspisSemBPatternBuild
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBGroupKey semBPatternKey

theorem semB_key_prefix_key {N : Nat} {β : Type} (key : Fin N → β)
    (hi : Function.Injective key) (i : Fin N) :
    semBKeyPrefix key N (key i)=semBIndexByte i.val := by
  simp only [semBKeyPrefix,semB_key_lookup_key key hi,i.isLt,ite_true]

/-- Both actual generated coordinate tables succeed; their endpoint entries
are the unique bounded coordinates from the frozen registry. -/
theorem SemBFact_copy_coordinate_tables :
    ∃ groups patterns,
      COPY_GROUP_LOCAL_COORDINATES=.ok groups ∧
      COPY_PATTERN_LOCAL_COORDINATES=.ok patterns ∧
      (∀ i : Fin 136, ∀ side : Bool,
        semBGroupCell groups (semBGroupKey (semBEndpointGroup i side)).1
          (semBGroupKey (semBEndpointGroup i side)).2=semBIndexByte (semBEndpointGroup i side).val) ∧
      (∀ i : Fin 136, ∀ side : Bool,
        semBPatternCell patterns (semBPatternKey (semBEndpointPattern i side)).1
          (semBPatternKey (semBEndpointPattern i side)).2.1
          (semBPatternKey (semBEndpointPattern i side)).2.2=semBIndexByte (semBEndpointPattern i side).val) := by
  obtain ⟨groups,hg,eg⟩ := SemBFact_copy_group_coordinates
  obtain ⟨patterns,hp,ep⟩ := SemBFact_copy_pattern_coordinates
  refine ⟨groups,patterns,hg,hp,?_,?_⟩
  · intro i side
    rw [eg]
    exact semB_key_prefix_key semBGroupKey (fun _ _ h => semB_group_keys_unique _ _ h) _
  · intro i side
    rw [ep]
    exact semB_key_prefix_key semBPatternKey (fun _ _ h => semB_pattern_keys_unique _ _ h) _

#check semB_key_prefix_key
#print axioms semB_key_prefix_key
#check SemBFact_copy_coordinate_tables
#print axioms SemBFact_copy_coordinate_tables
end AspisRefine.Semantic
