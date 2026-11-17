import AspisSemBCopyTagBase
import AspisSemBCopyTagChunk0
import AspisSemBCopyTagChunk1
import AspisSemBCopyTagChunk2
import AspisSemBCopyTagChunk3
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] SemBTagRegistryAt

theorem semB_tag_registry (i : Fin 272) :
    (arrayAt COPY_TAG_TERMS.1 ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBTagHigh i).val ∧
    (arrayAt COPY_TAG_TERMS.2 ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBNativeLink (semBTagLink i)).tag.val ∧
    (semBTagHigh i).val=(semBNativeEndpoint (semBTagLink i) (semBTagSide i)).row.val/16 ∧
    semBTagCoordinate i=semBEndpointGroup (semBTagLink i) (semBTagSide i) ∧
    semBTagOffset ⟨(semBTagCoordinate i).val,by have := (semBTagCoordinate i).isLt; omega⟩ ≤ i.val ∧
    i.val<semBTagOffset ⟨(semBTagCoordinate i).val+1,by have := (semBTagCoordinate i).isLt; omega⟩ := by
  suffices result : SemBTagRegistryAt i by
    simpa only [SemBTagRegistryAt] using result
  by_cases h0 : i.val<68
  · have hi := semB_tag_registry_chunk0 ⟨i.val,by omega⟩
    simpa only [Nat.add_zero] using hi
  · by_cases h1 : i.val<136
    · have hi := semB_tag_registry_chunk1 ⟨i.val-68,by omega⟩
      have e : (⟨i.val-68+68,by have := i.isLt; omega⟩ : Fin 272)=i := Fin.ext (by dsimp only; omega)
      rw [e] at hi
      exact hi
    · by_cases h2 : i.val<204
      · have hi := semB_tag_registry_chunk2 ⟨i.val-136,by omega⟩
        have e : (⟨i.val-136+136,by have := i.isLt; omega⟩ : Fin 272)=i := Fin.ext (by dsimp only; omega)
        rw [e] at hi
        exact hi
      · have hi := semB_tag_registry_chunk3 ⟨i.val-204,by have := i.isLt; omega⟩
        have e : (⟨i.val-204+204,by have := i.isLt; omega⟩ : Fin 272)=i := Fin.ext (by dsimp only; omega)
        rw [e] at hi
        exact hi

#check semB_tag_registry
#print axioms semB_tag_registry
end AspisRefine.Semantic
