import AspisSemBPairAdd
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- Bounded reads after a native array setter, without expanding its list. -/
theorem semB_array_set {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (j : Fin n.val) :
    arrayAt (Aeneas.Std.Array.set a i v) j=if j.val=i.val then v else arrayAt a j := by
  simp [arrayAt,List.getElem_set,eq_comm]

theorem semB_repeat_at {α : Type} (n : Usize) (v : α) (j : Fin n.val) :
    arrayAt (Array.repeat n v) j=v := by
  simp only [arrayAt,Array.repeat,Array.from_val,List.getElem_replicate]

#check semB_array_set
#check semB_repeat_at
#print axioms semB_repeat_at
#print axioms semB_array_set
end AspisRefine.Semantic
