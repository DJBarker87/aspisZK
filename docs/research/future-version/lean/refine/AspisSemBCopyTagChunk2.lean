import AspisSemBCopyTagPredicate
set_option autoImplicit false
namespace AspisRefine.Semantic

theorem semB_tag_registry_chunk2 (i : Fin 68) :
    SemBTagRegistryAt ⟨i.val+136,by have := i.isLt; omega⟩ := by
  fin_cases i <;> unfold SemBTagRegistryAt <;> decide +kernel

#check semB_tag_registry_chunk2
#print axioms semB_tag_registry_chunk2
end AspisRefine.Semantic
