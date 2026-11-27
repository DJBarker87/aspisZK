import AspisSemanticPoseidonFullRound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- The actual three-product interpolator, with each no-wrap site discharged. -/
theorem state_interpolate_three_limb (w0 w1 w2 k0 k1 k2 : U32)
    (hw0 : w0.val<2147483647) (hw1 : w1.val<2147483647) (hw2 : w2.val<2147483647)
    (hk0 : k0.val<2147483647) (hk1 : k1.val<2147483647) (hk2 : k2.val<2147483647) :
    ∃ out, interpolate_three_constant_limb w0 w1 w2 k0 k1 k2 = .ok out ∧ CanonM31 out ∧
      absM31 out = (w0.val : M31Exact)*(k0.val : M31Exact) +
        (w1.val : M31Exact)*(k1.val : M31Exact) +
        (w2.val : M31Exact)*(k2.val : M31Exact) := by
  let a := U64.wrapping_mul (core.convert.num.FromU64U32.from w0) (core.convert.num.FromU64U32.from k0)
  let b := U64.wrapping_mul (core.convert.num.FromU64U32.from w1) (core.convert.num.FromU64U32.from k1)
  let c := U64.wrapping_mul (core.convert.num.FromU64U32.from w2) (core.convert.num.FromU64U32.from k2)
  have ba : w0.val*k0.val ≤ 2147483646*2147483646 := Nat.mul_le_mul (by omega) (by omega)
  have bb : w1.val*k1.val ≤ 2147483646*2147483646 := Nat.mul_le_mul (by omega) (by omega)
  have bc : w2.val*k2.val ≤ 2147483646*2147483646 := Nat.mul_le_mul (by omega) (by omega)
  have va : a.val=w0.val*k0.val := by
    apply u64_mul_no_wrap _ _
    simp only [core.convert.num.FromU64U32.from_val_eq]; omega
  have vb : b.val=w1.val*k1.val := by
    apply u64_mul_no_wrap _ _
    simp only [core.convert.num.FromU64U32.from_val_eq]; omega
  have vc : c.val=w2.val*k2.val := by
    apply u64_mul_no_wrap _ _
    simp only [core.convert.num.FromU64U32.from_val_eq]; omega
  let ab := U64.wrapping_add a b
  have vab : ab.val=a.val+b.val := u64_add_no_wrap a b (by omega)
  let abc := U64.wrapping_add ab c
  have vabc : abc.val=ab.val+c.val := u64_add_no_wrap ab c (by omega)
  obtain ⟨out,ho,co,eo⟩ := reduce_u64_refines abc
  refine ⟨out,?_,co,?_⟩
  · simp only [interpolate_three_constant_limb,lift,bind_ok]
    change aspis_core.field.M31.reduce_u64 abc = .ok out
    simp only [aspis_core.field.M31.reduce_u64,ho,bind_ok]
  · rw [eo,vabc,vab,va,vb,vc,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]

#print axioms state_interpolate_three_limb
end AspisRefine.Semantic
