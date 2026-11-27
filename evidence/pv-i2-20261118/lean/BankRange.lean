import CellTransportStatement
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- The actual bounded bank iterator advances by exactly one. -/
theorem bank_next_some (iter : core.ops.range.Range Usize) iter1 k
    (he : iter.end.val = 16384) (hs : iter.start.val ≤ 16384)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
      ok (some k, iter1)) :
    k = iter.start ∧ iter1.start.val = iter.start.val + 1 ∧
      iter1.end = iter.end ∧ iter.start.val < 16384 := by
  have hmax : iter.start.val < UScalar.max .Usize := by
    simp only [UScalar.max, UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, he] at h
  split at h
  · rename_i hl
    cases Result.ok_injective h
    exact ⟨rfl, by simp, rfl, hl⟩
  · simp at h

/-- Exhaustion of the same iterator reaches the end. -/
theorem bank_next_none (iter : core.ops.range.Range Usize) iter1
    (he : iter.end.val = 16384) (hs : iter.start.val ≤ 16384)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
      ok (none, iter1)) : iter.start.val = 16384 := by
  have hmax : iter.start.val < UScalar.max .Usize := by
    simp only [UScalar.max, UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, he] at h
  split at h <;> simp_all
  all_goals omega

#print axioms bank_next_some
#print axioms bank_next_none
end I2
