import AspisSemBCopyTagConstants
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
/-- Every raw-dot coefficient is canonical and every selector address bounded. -/
theorem semB_tag_word_bounds (i : Fin 272) :
    (arrayAt COPY_TAG_TERMS.1 ⟨i.val,by have := i.isLt; scalar_tac⟩).val<64 ∧
    CanonM31 (arrayAt COPY_TAG_TERMS.2 ⟨i.val,by have := i.isLt; scalar_tac⟩) := by
  fin_cases i <;> unfold CanonM31 <;> decide +kernel


theorem semB_tag_offset_bounds (c : Fin 30) :
    semBTagOffset ⟨c.val,by omega⟩≤semBTagOffset ⟨c.val+1,by omega⟩ ∧
    semBTagOffset ⟨c.val+1,by omega⟩≤272 := by
  fin_cases c <;> decide

/-- The sorted registry is a permutation of the 136 producer/consumer pairs. -/
theorem semB_tag_pair_left_inverse (i : Fin 272) :
    semBTagPosition (semBTagLink i) (semBTagSide i)=i := by
  fin_cases i <;> decide +kernel

theorem semB_tag_pair_injective : Function.Injective (fun i : Fin 272 => (semBTagLink i,semBTagSide i)) := by
  intro i j h
  have e := congrArg (fun p => semBTagPosition p.1 p.2) h
  simpa only [semB_tag_pair_left_inverse] using e


#check semB_tag_word_bounds
#print axioms semB_tag_word_bounds
#check semB_tag_offset_bounds
#print axioms semB_tag_offset_bounds
#check semB_tag_pair_left_inverse
#print axioms semB_tag_pair_left_inverse
#check semB_tag_pair_injective
#print axioms semB_tag_pair_injective
end AspisRefine.Semantic
