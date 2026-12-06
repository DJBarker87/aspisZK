import AspisSemBCopyCoordinates
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

theorem semB_pattern_output_interval (c : Fin 43) (g : Fin 4) :
    (semBPatternOffset ⟨g.val,by omega⟩≤(semBPatternOut c).val ∧
      (semBPatternOut c).val<semBPatternOffset ⟨g.val+1,by omega⟩) ↔
      (semBPatternKey c).1=g := by
  fin_cases g <;> fin_cases c <;> decide +kernel

#check semB_pattern_output_interval
#print axioms semB_pattern_output_interval
end AspisRefine.Semantic
