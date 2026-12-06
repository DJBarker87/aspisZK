import AspisSemBArrayCells
import AspisPreparedClaim
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
theorem semB_read2_0 {α : Type} (a : Array α 2#usize) :
    Array.index_usize a 0#usize = .ok (arrayAt a ⟨0,by scalar_tac⟩) := by
  simpa only [show (0#usize).val=0 from by scalar_tac] using array_index_at a 0#usize (by scalar_tac)
theorem semB_update2_0 {α : Type} (a : Array α 2#usize) (x : α) :
    Array.update a 0#usize x = .ok (Aeneas.Std.Array.set a 0#usize x) :=
  AspisRefine.Relation.array_update_at a 0#usize (by scalar_tac) x
theorem semB_read2_1 {α : Type} (a : Array α 2#usize) :
    Array.index_usize a 1#usize = .ok (arrayAt a ⟨1,by scalar_tac⟩) := by
  simpa only [show (1#usize).val=1 from by scalar_tac] using array_index_at a 1#usize (by scalar_tac)
theorem semB_update2_1 {α : Type} (a : Array α 2#usize) (x : α) :
    Array.update a 1#usize x = .ok (Aeneas.Std.Array.set a 1#usize x) :=
  AspisRefine.Relation.array_update_at a 1#usize (by scalar_tac) x
theorem semB_read3_0 {α : Type} (a : Array α 3#usize) :
    Array.index_usize a 0#usize = .ok (arrayAt a ⟨0,by scalar_tac⟩) := by
  simpa only [show (0#usize).val=0 from by scalar_tac] using array_index_at a 0#usize (by scalar_tac)
theorem semB_read3_1 {α : Type} (a : Array α 3#usize) :
    Array.index_usize a 1#usize = .ok (arrayAt a ⟨1,by scalar_tac⟩) := by
  simpa only [show (1#usize).val=1 from by scalar_tac] using array_index_at a 1#usize (by scalar_tac)
theorem semB_read3_2 {α : Type} (a : Array α 3#usize) :
    Array.index_usize a 2#usize = .ok (arrayAt a ⟨2,by scalar_tac⟩) := by
  simpa only [show (2#usize).val=2 from by scalar_tac] using array_index_at a 2#usize (by scalar_tac)
#check semB_read2_0
#print axioms semB_read2_0
#check semB_update2_0
#print axioms semB_update2_0
#check semB_read2_1
#print axioms semB_read2_1
#check semB_update2_1
#print axioms semB_update2_1
#check semB_read3_0
#print axioms semB_read3_0
#check semB_read3_1
#print axioms semB_read3_1
#check semB_read3_2
#print axioms semB_read3_2
end AspisRefine.Semantic
