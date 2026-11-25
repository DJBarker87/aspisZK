import I3DotChunkModel
import I3MaskTables
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem dot_next_some (iter iter1 : core.ops.range.Range Usize) (k : Usize)
    (hs : iter.start.val ≤ iter.end.val) (he : iter.end.val ≤ 7)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter=ok (some k,iter1)) :
    k=iter.start ∧ iter1.start.val=iter.start.val+1 ∧ iter1.end=iter.end ∧ iter.start.val < iter.end.val := by
  exact small_next_some iter.end.val (by omega) iter iter1 k rfl hs h

theorem dot_next_none (iter iter1 : core.ops.range.Range Usize)
    (hs : iter.start.val ≤ iter.end.val) (he : iter.end.val ≤ 7)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter=ok (none,iter1)) :
    iter.start.val=iter.end.val := by
  exact small_next_none iter.end.val (by omega) iter iter1 rfl hs h

#print core.iter.adapters.step_by.skipN
#print core.iter.traits.iterator.Iterator.step_by.default
#print axioms dot_next_some
#print axioms dot_next_none
end I3
