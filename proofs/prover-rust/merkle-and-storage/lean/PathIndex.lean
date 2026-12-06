import PathFrame
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem index_read {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (x : α) (h : Array.index_usize a i = ok x) :
    x = a[i.val]! := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y he
    have hi : a.val[i.val]? = some y := by
      simpa only [Array.getElem?_Usize_eq] using he
    have hy : a.val[i.val]! = y := by
      exact List.getElem!_of_getElem? hi
    have heq := Result.ok_injective h
    rw [← heq, Array.getElem!_Nat_eq, hy]

#print axioms index_read
end I2
