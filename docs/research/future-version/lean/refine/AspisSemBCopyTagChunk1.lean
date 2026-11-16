import AspisSemBCopyTagPredicate
set_option autoImplicit false
namespace AspisRefine.Semantic

theorem semB_tag_registry_chunk1 (i : Fin 68) :
    SemBTagRegistryAt ⟨i.val+68,by have := i.isLt; omega⟩ := by
  fin_cases i <;> unfold SemBTagRegistryAt <;> decide +kernel

#check semB_tag_registry_chunk1
#print axioms semB_tag_registry_chunk1
end AspisRefine.Semantic
