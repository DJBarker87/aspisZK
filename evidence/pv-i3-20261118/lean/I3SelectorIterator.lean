import I3SelectorExpandLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem slice_iterator_step {T : Type} (s : Slice T) (i : Nat) (hi : i<s.val.length) :
    core.slice.iter.IteratorSliceIter.next { slice := s, i := i }=ok (some s.val[i],{ slice := s, i := i+1 }) := by
  simp [core.slice.iter.IteratorSliceIter.next,Slice.len,hi]

theorem slice_iterator_done {T : Type} (s : Slice T) (i : Nat) (hi : s.val.length ≤ i) :
    core.slice.iter.IteratorSliceIter.next { slice := s, i := i }=ok (none,{ slice := s, i := i }) := by
  simp [core.slice.iter.IteratorSliceIter.next,Slice.len,show ¬ i < s.val.length by omega]

#print axioms slice_iterator_step
#print axioms slice_iterator_done
end I3
