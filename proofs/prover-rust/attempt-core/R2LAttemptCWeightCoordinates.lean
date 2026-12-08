import R2LAttemptCWeightWrite
import PlatformWord

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Pure installation, in source limb order. -/
def weightInstall (c : WeightColumn) (a : Usize) (v : aspis_core.field.QM31) : WeightColumn :=
  (((c.set a v.c0.a).set (Usize.wrapping_add a 1#usize) v.c0.b).set
    (Usize.wrapping_add a 2#usize) v.c1.a).set (Usize.wrapping_add a 3#usize) v.c1.b

def weightLimb (v : aspis_core.field.QM31) (k : Nat) : aspis_core.field.M31 :=
  if k = 0 then v.c0.a else if k = 1 then v.c0.b else if k = 2 then v.c1.a else v.c1.b

theorem weight_offset_val (platform : I1.PlatformWord64) (a : Usize) (d : Nat)
    (small : a.val + 3 < 112) (hd : d ≤ 3) :
    (Usize.wrapping_add a (UScalar.ofNatCore d (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)))).val = a.val + d := by
  exact
    I2.wrap_add_small platform a (UScalar.ofNatCore d (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)))
      (by change a.val + d < 65536; omega)

theorem guard_write_limbs_total (platform : I1.PlatformWord64) (c : WeightColumn)
    (a : Usize) (v : aspis_core.field.QM31) (small : a.val + 3 < 112) :
    prover.guard_write_limbs c a v = ok (weightInstall c a v) := by
  have h1 := I2.wrap_add_small platform a 1#usize (by change a.val+1<65536; omega)
  have h2 := I2.wrap_add_small platform a 2#usize (by change a.val+2<65536; omega)
  have h3 := I2.wrap_add_small platform a 3#usize (by change a.val+3<65536; omega)
  have b0 : a.val < 112 := by omega
  have b1 : (Usize.wrapping_add a 1#usize).val < 112 := by rw [h1]; change a.val+1<112; omega
  have b2 : (Usize.wrapping_add a 2#usize).val < 112 := by rw [h2]; change a.val+2<112; omega
  have b3 : (Usize.wrapping_add a 3#usize).val < 112 := by rw [h3]; change a.val+3<112; omega
  simp only [guard_write_limbs_spec, weightWrite, b0,b1,b2,b3,ite_true,bind_ok,weightInstall]

theorem weight_set_readback (c : WeightColumn) (a : Usize) (v : aspis_core.field.M31)
    (k : Nat) (hk : k < 112) :
    (c.set a v)[k]! = if k = a.val then v else c[k]! := by
  by_cases h : k = a.val
  · rw [if_pos h]
    exact Array.getElem!_Nat_set_eq c a k v ⟨h.symm, by simpa only [Array.length, Array.property, show (112#usize).val = 112 from rfl] using hk⟩
  · rw [if_neg h]
    exact Array.getElem!_Nat_set_ne c a k v (Ne.symm h)

/-- Exact four coordinates and the frame on all other coordinates. -/
theorem weight_install_readback (platform : I1.PlatformWord64) (c : WeightColumn)
    (a : Usize) (v : aspis_core.field.QM31) (small : a.val+3<112)
    (k : Nat) (hk : k<112) :
    (weightInstall c a v)[k]! =
      if a.val ≤ k ∧ k < a.val+4 then weightLimb v (k-a.val) else c[k]! := by
  have h1 := I2.wrap_add_small platform a 1#usize (by change a.val+1<65536; omega)
  have h2 := I2.wrap_add_small platform a 2#usize (by change a.val+2<65536; omega)
  have h3 := I2.wrap_add_small platform a 3#usize (by change a.val+3<65536; omega)
  simp only [weightInstall, weight_set_readback _ _ _ k hk, h1,h2,h3,show (1#usize).val=1 from rfl,show (2#usize).val=2 from rfl,show (3#usize).val=3 from rfl]
  by_cases h0 : k = a.val
  · subst k; simp [weightLimb]
  · by_cases e1 : k = a.val+1
    · have diff : k-a.val=1 := by omega
      simp [e1,weightLimb,diff]
    · by_cases e2 : k = a.val+2
      · have diff : k-a.val=2 := by omega
        simp [e2,weightLimb,diff]
      · by_cases e3 : k = a.val+3
        · have diff : k-a.val=3 := by omega
          simp [e3,weightLimb,diff]
        · have outside : ¬ (a.val ≤ k ∧ k < a.val+4) := by omega
          simp only [h0,e1,e2,e3,outside,ite_false]

#print axioms weight_offset_val
#print axioms guard_write_limbs_total
#print axioms weight_set_readback
#print axioms weight_install_readback
end PTOP.R2L.C
end
