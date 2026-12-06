import AspisSemBArrayCells
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- Exact bounded slice read, independent of the allocation representation. -/
theorem semB_slice_index {α : Type} (s : Slice α) (i : Usize) (hi : i.val<s.val.length) :
    Slice.index_usize s i=.ok (s.val[i.val]'hi) := by
  simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem hi]

/-- Exact slice write with preserved length and one changed coordinate. -/
theorem semB_slice_update {α : Type} (s : Slice α) (i : Usize) (x : α) (hi : i.val<s.val.length) :
    ∃ out, Slice.update s i x=.ok out ∧ ∃ hlen : out.val.length=s.val.length,
      ∀ (j : Nat) (hj : j<s.val.length),
        out.val[j]'(by rw [hlen]; exact hj)=if j=i.val then x else s.val[j]'hj := by
  refine ⟨Slice.set s i x,?_,?_,?_⟩
  · simp [Slice.update,Slice.set,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem hi]
    rfl
  · simp only [Slice.set_val_eq,List.length_set]
  · intro j hj
    simp [Slice.set_val_eq,List.getElem_set,eq_comm]

#check semB_slice_index
#check semB_slice_update
#print axioms semB_slice_index
#print axioms semB_slice_update
end AspisRefine.Semantic
