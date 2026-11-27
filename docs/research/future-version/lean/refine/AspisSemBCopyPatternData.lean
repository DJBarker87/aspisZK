import AspisSemBArrayCells
import AspisSemBWindow
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Coordinate-only adapters for the frozen pattern-basis registry. -/
def semBPatternOffset : Fin 5 → Nat := ![0,9,12,21,26]
def semBPatternId : Fin 26 → Fin 14 :=
  ![0,1,2,4,6,7,9,10,11,1,6,13,0,1,3,6,7,8,10,11,12,1,5,6,7,8]

theorem semB_pattern_offsets (g : Fin 5) :
    (arrayAt COPY_PATTERN_GROUP_OFFSETS ⟨g.val,by have := g.isLt; scalar_tac⟩).val=semBPatternOffset g := by
  fin_cases g <;> simp [COPY_PATTERN_GROUP_OFFSETS,arrayAt,Array.make,Array.from_val,semBPatternOffset]

theorem semB_pattern_ids (k : Fin 26) :
    (arrayAt COPY_PATTERN_COORDINATE_PATTERNS ⟨k.val,by have := k.isLt; scalar_tac⟩).val=(semBPatternId k).val := by
  fin_cases k <;> decide +kernel

theorem semB_pattern_group_bounds (g : Fin 4) :
    semBPatternOffset ⟨g.val,by omega⟩≤semBPatternOffset ⟨g.val+1,by omega⟩ ∧
    semBPatternOffset ⟨g.val+1,by omega⟩≤26 := by
  fin_cases g <;> decide

def semBPatternTerm (selectors : Array aspis_core.field.QM31 26#usize)
    (patterns : Array aspis_core.field.QM31 14#usize) (k : Nat) : QM31Exact :=
  if hk : k<26 then absQM31 (arrayAt patterns ⟨(semBPatternId ⟨k,hk⟩).val,
      by have := (semBPatternId ⟨k,hk⟩).isLt; scalar_tac⟩)*
    absQM31 (arrayAt selectors ⟨k,by scalar_tac⟩) else 0

def semBPatternRange (selectors : Array aspis_core.field.QM31 26#usize)
    (patterns : Array aspis_core.field.QM31 14#usize) (start stop : Nat) : QM31Exact :=
  ((List.range' start (stop-start)).map (semBPatternTerm selectors patterns)).sum

theorem semB_pattern_range_step (selectors : Array aspis_core.field.QM31 26#usize)
    (patterns : Array aspis_core.field.QM31 14#usize) (start stop : Nat) (hs : start<stop) :
    semBPatternRange selectors patterns start stop=semBPatternTerm selectors patterns start+
      semBPatternRange selectors patterns (start+1) stop := by
  unfold semBPatternRange
  rw [show stop-start=(stop-(start+1))+1 from by omega,List.range'_succ]
  simp only [List.map_cons,List.sum_cons]

#check semB_pattern_offsets
#check semB_pattern_ids
#check semB_pattern_group_bounds
#check semB_pattern_range_step
#print axioms semB_pattern_offsets
#print axioms semB_pattern_ids
#print axioms semB_pattern_group_bounds
#print axioms semB_pattern_range_step
end AspisRefine.Semantic
