import R2LEffectsTape

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Small cursor conversion valid on every admitted platform; no giant word is
normalized. The loop uses at most sixteen and cannot approach usize overflow. -/
def drawIndex (k : Nat) (h : k ≤ 16) : Usize :=
  Usize.ofNatCore k (by
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    simp only [UScalarTy.Usize_numBits_eq]
    omega)

theorem drawIndex_val (k : Nat) (h : k ≤ 16) : (drawIndex k h).val = k := by
  exact Usize.ofNatCore_val_eq _

def drawRange (k : Nat) (h : k ≤ 16) : core.ops.range.Range Usize :=
  ⟨drawIndex k h,16#usize⟩

theorem drawRange_next (k : Nat) (h : k < 16) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (drawRange k (by omega)) =
      ok (some (drawIndex k (by omega)), drawRange (k+1) (by omega)) := by
  have hmax : (drawIndex k (by omega)).val < UScalar.max .Usize := by
    rw [drawIndex_val]
    simp only [UScalar.max, UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  have hkmax : k < UScalar.max .Usize := by simpa only [drawIndex_val] using hmax
  simp [drawRange, core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hkmax, drawIndex_val, h, bind_tc_eq, bind_ok]
  all_goals rfl

theorem drawRange_end :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (drawRange 16 (by decide)) =
      ok (none, drawRange 16 (by decide)) := by
  simp [drawRange, core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, drawIndex_val]

#print axioms drawIndex_val
#print axioms drawRange_next
#print axioms drawRange_end
end PTOP.R2L
end
