import R2LAttemptCWeightCoordinates
import R2LAttemptCWeightColumns
import R2LAttemptGuardField

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- All four stored native limbs are canonical when their QM31 value is. -/
theorem weight_limb_canonical (v : aspis_core.field.QM31) (cv : CanonQM31 v) (k : Nat) :
    CanonM31 (weightLimb v k) := by
  unfold weightLimb
  split
  · exact cv.1.1
  · split
    · exact cv.1.2
    · split
      · exact cv.2.1
      · exact cv.2.2

/-- Installation preserves canonicality on the entire 112-word row, including
all untouched words. -/
theorem weight_install_canonical (platform : I1.PlatformWord64) (c : WeightColumn)
    (a : Usize) (v : aspis_core.field.QM31) (small : a.val+3<112)
    (cc : ∀ k,k<112 → CanonM31 c[k]!) (cv : CanonQM31 v) :
    ∀ k,k<112 → CanonM31 (weightInstall c a v)[k]! := by
  intro k hk
  rw [weight_install_readback platform c a v small k hk]
  split
  · exact weight_limb_canonical v cv _
  · exact cc k hk

/-- The source address 4*(kind-1) never wraps for any of the 28 kind slots. -/
theorem weight_kind_address (platform : I1.PlatformWord64) (kind : Usize)
    (lower : 1 ≤ kind.val) (upper : kind.val ≤ 28) :
    (Usize.wrapping_mul 4#usize (Usize.wrapping_sub kind 1#usize)).val=4*(kind.val-1) := by
  have sub := I2.wrap_sub_small platform kind 1#usize (by exact lower)
  have mul := I2.wrap_mul_small platform 4#usize (Usize.wrapping_sub kind 1#usize)
    (by rw [sub]; change 4*(kind.val-1)<65536;omega)
  simpa only [sub,show (4#usize).val=4 from rfl,show (1#usize).val=1 from rfl] using mul

/-- A returning raw weight supplies the exact native kind write with canonical
output and all coordinate/frame equations; raw returningness is a separate leaf. -/
theorem weight_kind_action_readback (platform : I1.PlatformWord64)
    (w : weights.Weights) (j kind : Usize) (column : WeightColumn)
    (value : aspis_core.field.QM31) (lower : 1 ≤ kind.val) (upper : kind.val ≤ 28)
    (returned : weights.Weights.raw w kind j=ok value)
    (cv : CanonQM31 value) (cc : ∀ k,k<112 → CanonM31 column[k]!) :
    ∃ out, weightKindAction w j column kind=ok out ∧
      (∀ k,k<112 → CanonM31 out[k]!) ∧
      (∀ k,k<112 → out[k]! =
        if 4*(kind.val-1) ≤ k ∧ k<4*(kind.val-1)+4
        then weightLimb value (k-4*(kind.val-1)) else column[k]!) := by
  let address := Usize.wrapping_mul 4#usize (Usize.wrapping_sub kind 1#usize)
  have addressEq : address.val=4*(kind.val-1) := weight_kind_address platform kind lower upper
  have small : address.val+3<112 := by rw [addressEq];omega
  refine ⟨weightInstall column address value,?_,weight_install_canonical platform column address value small cc cv,?_⟩
  · simp only [weightKindAction,returned,bind_ok]
    exact guard_write_limbs_total platform column address value small
  · intro k hk
    simpa only [addressEq] using weight_install_readback platform column address value small k hk

#print axioms weight_limb_canonical
#print axioms weight_install_canonical
#print axioms weight_kind_address
#print axioms weight_kind_action_readback
end PTOP.R2L.C
end
