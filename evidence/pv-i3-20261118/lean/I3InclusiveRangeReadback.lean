import I3InclusiveRangeModel
namespace I3
open Aeneas Aeneas.Std Result
set_option backward.isDefEq.respectTransparency false

theorem inclusive_next_some (it it1 : core.ops.range.RangeInclusive Usize) (k : Usize)
    (hs : it.start.val ≤ it.end.val) (he : it.end.val ≤ 23)
    (success : core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize it=ok (some k,it1)) :
    k=it.start ∧ it.exhausted=false ∧ it1.end=it.end ∧ it1.start.val ≤ it.end.val ∧
      inclusivePosition it1=it.start.val+1 ∧ (it1.exhausted=true → it1.start=it1.end) := by
  have hmax : it.start.val < UScalar.max .Usize := by
    simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n:=2) (by omega) System.Platform.le_numBits
    omega
  cases hx : it.exhausted
  · by_cases hlt : it.start.val < it.end.val
    · simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.RangeInclusive.is_empty,pure,bind_ok,core.iter.range.StepUsize,core.iter.range.UScalarStep,
        core.iter.range.UScalarStep.forward_checked,core.cmp.impls.PartialOrdUsize.lt,
        core.cmp.impls.PartialOrdUsize.le,hx,hs,hlt,hmax] at success
      rcases success with ⟨ek,eit⟩
      subst k
      subst it1
      refine ⟨rfl,rfl,rfl,by simp; omega,?_,by simp⟩
      simp [inclusivePosition,hx]
    · simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.RangeInclusive.is_empty,pure,bind_ok,core.iter.range.StepUsize,core.iter.range.UScalarStep,
        core.cmp.impls.PartialOrdUsize.lt,core.cmp.impls.PartialOrdUsize.le,hx,hs,hlt] at success
      rcases success with ⟨ek,eit⟩
      subst k
      subst it1
      refine ⟨rfl,rfl,rfl,hs,by simp [inclusivePosition],?_⟩
      intro _
      apply UScalar.eq_of_val_eq
      change it.start.val=it.end.val
      omega
  · simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
      core.ops.range.RangeInclusive.is_empty,pure,bind_ok,hx] at success

theorem inclusive_next_none (it it1 : core.ops.range.RangeInclusive Usize)
    (hs : it.start.val ≤ it.end.val) (he : it.end.val ≤ 23)
    (finished : it.exhausted=true → it.start=it.end)
    (success : core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize it=ok (none,it1)) :
    inclusivePosition it=it.end.val+1 := by
  cases hx : it.exhausted
  · have hmax : it.start.val < UScalar.max .Usize := by
      simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
      have hp := Nat.pow_le_pow_right (n:=2) (by omega) System.Platform.le_numBits
      omega
    simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
      core.ops.range.RangeInclusive.is_empty,pure,bind_ok,core.iter.range.StepUsize,core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.forward_checked,core.cmp.impls.PartialOrdUsize.lt,
      core.cmp.impls.PartialOrdUsize.le,hx,hs,hmax] at success
    split at success <;> simp_all
  · rw [inclusivePosition_finished it hx,finished hx]

#print axioms inclusive_next_some
#print axioms inclusive_next_none
end I3
