import I3TowerBasis
import I3LinearsPolynomial
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def maskExponent (second : Bool) (k : Nat) : Nat :=
  if second then (aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS[k]!).val
  else (aspis_core.state_only_hiding.FACTOR_EXPONENTS[k]!).val

theorem maskExponent_bound (second : Bool) (k : Nat) (hk : k<(if second then 10 else 16)) :
    maskExponent second k<27 := by
  cases second
  · change k<16 at hk
    interval_cases k <;> decide +kernel
  · change k<10 at hk
    interval_cases k <;> decide +kernel

theorem coordinate_mod (k : Usize) : (k &&& 3#usize).val=k.val%4 := by
  change Nat.land k.val 3=k.val%4
  exact Nat.and_two_pow_sub_one_eq_mod k.val 2

theorem small_next_some (n : Nat) (hn : n≤28) (iter : core.ops.range.Range Usize) iter1 k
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

theorem small_next_none (n : Nat) (hn : n≤28) (iter : core.ops.range.Range Usize) iter1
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

#print axioms maskExponent_bound
#print axioms coordinate_mod
#print axioms small_next_some
#print axioms small_next_none
end I3
