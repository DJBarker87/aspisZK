import RawIdentity12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
theorem range24_some12 (iter : core.ops.range.Range U32) iter1 k
    (he : iter.end.val = 24) (hs : iter.start.val ≤ 24)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (some k,iter1)) :
    k = iter.start ∧ iter1.start.val = iter.start.val+1 ∧ iter1.end = iter.end ∧ iter.start.val < 24 := by
  have hmax : iter.start.val < U32.max := by
    simp only [U32.max,U32.numBits,UScalar.max,UScalarTy.numBits]
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdU32.lt,hmax,he] at h
  split at h
  · rename_i hl
    cases Result.ok_injective h
    exact ⟨rfl,by simp,rfl,hl⟩
  · simp at h

theorem range24_none12 (iter : core.ops.range.Range U32) iter1
    (he : iter.end.val = 24) (hs : iter.start.val ≤ 24)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter = ok (none,iter1)) :
    iter.start.val = 24 := by
  have hmax : iter.start.val < U32.max := by
    simp only [U32.max,U32.numBits,UScalar.max,UScalarTy.numBits]
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
    core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdU32.lt,hmax,he] at h
  split at h <;> simp_all
  all_goals omega


#print axioms range24_some12
#print axioms range24_none12
end I2
