import FS2.DuplexTrace

set_option autoImplicit false
namespace AspisRR.RoundKS113
open FS FS2.Duplex

/-- Consistent oracle logs preserve earlier table cells at later first reads. -/
theorem tableBefore_subtable {I A : Type} [DecidableEq I] (H : I → A)
    (tr : List (I × A)) (f g : I)
    (consistent : ∀ q ∈ tr, q.2 = H q.1) (order : Before tr f g) :
    ∀ a v, tableBefore emptyTable tr f a = some v →
      tableBefore emptyTable tr g a = some v := by
  intro a v h
  rw [tableBefore_eq H tr emptyTable f a consistent] at h
  by_cases before : Before tr a f
  · rw [if_pos before] at h
    have later : Before tr a g := before_trans tr before order
    rw [tableBefore_eq H tr emptyTable g a consistent, if_pos later]
    exact h
  · rw [if_neg before] at h
    cases h

#print axioms tableBefore_subtable
end AspisRR.RoundKS113
