import I3BoundaryStep
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def boundaryRemaining (s : Slice aspis_core.field.QM31) (k : Nat) (l : Fin 4) : Nat :=
  ∑ i ∈ Finset.Ico k s.length, (limbWord s.val[i]! l.val).val

theorem boundaryRemaining_step (s : Slice aspis_core.field.QM31) (k : Nat) (l : Fin 4)
    (hk : k<s.length) : boundaryRemaining s k l=(limbWord s.val[k]! l.val).val+boundaryRemaining s (k+1) l :=
  Finset.sum_eq_sum_Ico_succ_bot hk _

theorem slice_next_some_i3 (iter iter1 : core.slice.iter.Iter aspis_core.field.QM31)
    (q : aspis_core.field.QM31) (h : core.slice.iter.IteratorSliceIter.next iter=ok (some q,iter1)) :
    iter1.slice=iter.slice ∧ iter1.i=iter.i+1 ∧ iter.i< iter.slice.length ∧ q=iter.slice.val[iter.i]! := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i hi
    cases Result.ok_injective h
    refine ⟨rfl,rfl,hi,?_⟩
    change iter.slice.val[iter.i]=iter.slice.val[iter.i]!
    exact (getElem!_pos iter.slice.val iter.i (by simpa using hi)).symm
  · cases Result.ok_injective h

theorem slice_next_none_i3 (iter iter1 : core.slice.iter.Iter aspis_core.field.QM31)
    (h : core.slice.iter.IteratorSliceIter.next iter=ok (none,iter1)) : iter.slice.length≤ iter.i := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · cases Result.ok_injective h
  · rename_i hi
    simpa only [Slice.len_val] using (Nat.le_of_not_gt hi)

#print axioms boundaryRemaining_step
#print axioms slice_next_some_i3
#print axioms slice_next_none_i3
end I3
