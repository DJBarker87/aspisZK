import I3BoundedRange
namespace I3
open Aeneas Aeneas.Std Result

def inclusivePosition (it : core.ops.range.RangeInclusive Usize) : Nat :=
  it.start.val+(if it.exhausted then 1 else 0)

theorem inclusivePosition_active (it : core.ops.range.RangeInclusive Usize) (h : it.exhausted=false) :
    inclusivePosition it=it.start.val := by simp [inclusivePosition,h]

theorem inclusivePosition_finished (it : core.ops.range.RangeInclusive Usize) (h : it.exhausted=true) :
    inclusivePosition it=it.start.val+1 := by simp [inclusivePosition,h]

#print core.ops.range.RangeInclusive.is_empty
#print axioms inclusivePosition_active
#print axioms inclusivePosition_finished
end I3
