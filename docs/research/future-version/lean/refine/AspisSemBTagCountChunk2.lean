import AspisSemBTagCount
import AspisSemBCopyTagBase
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
/-- Five finite descriptor counts, isolated from the symbolic source loops. -/
theorem semB_tag_count_chunk2 (j : Fin 5) :
    semBTagCount 136 (j.val+10)=semBTagOffset ⟨j.val+10+1,by omega⟩-
      semBTagOffset ⟨j.val+10,by omega⟩ := by
  fin_cases j <;> decide +kernel
#check semB_tag_count_chunk2
#print axioms semB_tag_count_chunk2
end AspisRefine.Semantic
