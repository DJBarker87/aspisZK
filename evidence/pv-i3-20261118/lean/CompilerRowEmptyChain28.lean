import CompilerRowWalkEmptyTop28
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem range20_some28 (platform : I1.PlatformWord64) (iter : core.ops.range.Range Usize) iter1 k
    (he : iter.end.val = 20) (hs : iter.start.val ≤ 20)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some k, iter1)) :
    k = iter.start ∧ iter1.start.val = iter.start.val + 1 ∧ iter1.end = iter.end ∧ iter.start.val < 20 := by
  have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
    simp only [UScalar.max, UScalarTy.numBits, Usize.numBits, platform]
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, he] at h
  split at h
  · rename_i hl
    cases Result.ok_injective h
    exact ⟨rfl, by simp, rfl, hl⟩
  · simp at h

theorem range20_none28 (platform : I1.PlatformWord64) (iter : core.ops.range.Range Usize) iter1
    (he : iter.end.val = 20) (hs : iter.start.val ≤ 20)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none, iter1)) :
    iter.start.val = 20 := by
  have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
    simp only [UScalar.max, UScalarTy.numBits, Usize.numBits, platform]
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, he] at h
  split at h <;> simp_all
  all_goals omega

#print axioms range20_some28
#print axioms range20_none28
end I2
