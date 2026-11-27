import AspisSemBCopyTagPredicate
set_option autoImplicit false
namespace AspisRefine.Semantic

theorem semB_tag_registry_chunk0 (i : Fin 68) :
    SemBTagRegistryAt ⟨i.val+0,by have := i.isLt; omega⟩ := by
  fin_cases i <;> unfold SemBTagRegistryAt <;> decide +kernel

#check semB_tag_registry_chunk0
#print axioms semB_tag_registry_chunk0
end AspisRefine.Semantic
