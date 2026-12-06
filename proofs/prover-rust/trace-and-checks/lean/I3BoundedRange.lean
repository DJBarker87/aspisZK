import I3MaskTables
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
theorem bounded_next_some (n : Nat) (hn : n≤1024) (iter : core.ops.range.Range Usize) iter1 k
    (he : iter.end.val=n) (hs : iter.start.val≤n)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter=ok (some k,iter1)) :
    k=iter.start ∧ iter1.start.val=iter.start.val+1 ∧ iter1.end=iter.end ∧ iter.start.val<n := by
  have hmax : iter.start.val<UScalar.max .Usize := by
    simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n:=2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt,hmax,he] at h
  split at h
  · rename_i hl
    cases Result.ok_injective h
    exact ⟨rfl,by simp,rfl,hl⟩
  · simp at h

theorem bounded_next_none (n : Nat) (hn : n≤1024) (iter : core.ops.range.Range Usize) iter1
    (he : iter.end.val=n) (hs : iter.start.val≤n)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter=ok (none,iter1)) :
    iter.start.val=n := by
  have hmax : iter.start.val<UScalar.max .Usize := by
    simp only [UScalar.max,UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n:=2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next,core.iter.range.StepUsize,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt,hmax,he] at h
  split at h <;> simp_all
  all_goals omega


#print axioms bounded_next_some
#print axioms bounded_next_none
end I3
