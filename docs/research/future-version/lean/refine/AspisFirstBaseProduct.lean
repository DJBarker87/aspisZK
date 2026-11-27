import AspisFirstLazyBounds
import AspisGeometryNoWrap

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- S1 base_query product and accumulation, with the three-query invariant.
This is a scalar helper; the calling loop must establish the invariant. -/
theorem first_base_product (limb signed acc : U64) (count : Nat)
    (hl : limb.val < P) (hs : signed.val ≤ 2147483650) (hn : count < 3)
    (ha : acc.val ≤ 10737418238+count*4611686018427387900) :
    (U64.wrapping_mul limb signed).val = limb.val*signed.val ∧
    (U64.wrapping_add acc (U64.wrapping_mul limb signed)).val =
      acc.val+limb.val*signed.val ∧
    (U64.wrapping_add acc (U64.wrapping_mul limb signed)).val ≤
      10737418238+(count+1)*4611686018427387900 ∧
    ((U64.wrapping_add acc (U64.wrapping_mul limb signed)).val : M31Exact) =
      (acc.val : M31Exact)+(limb.val : M31Exact)*(signed.val : M31Exact) := by
  obtain ⟨hp,hadd,hbound⟩ := first_lazy_three_bound limb.val signed.val acc.val count hl hs hn ha
  have hm : (U64.wrapping_mul limb signed).val = limb.val*signed.val :=
    u64_mul_no_wrap _ _ (by omega)
  have hv : (U64.wrapping_add acc (U64.wrapping_mul limb signed)).val =
      acc.val+limb.val*signed.val := by
    rw [u64_add_no_wrap,hm]
    rw [hm]
    exact hadd
  refine ⟨hm,hv,?_,?_⟩
  · rw [hv]; exact hbound
  · rw [hv,Nat.cast_add,Nat.cast_mul]

/-- Every index arithmetic site of base_query's inner update, from its
actual lane/k/j guards. The caller uses base = 16*lane. -/
theorem first_base_indices (lane k j : Usize)
    (hl : lane.val < 26) (hk : k.val < 4) (hj : j.val < 4) :
    (Usize.wrapping_mul 16#usize lane).val = 16*lane.val ∧
    (Usize.wrapping_mul 4#usize k).val = 4*k.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize k) j).val = 4*k.val+j.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 16#usize lane)
      (Usize.wrapping_mul 4#usize k)).val = 16*lane.val+4*k.val ∧
    (Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul 16#usize lane)
      (Usize.wrapping_mul 4#usize k)) j).val = 16*lane.val+4*k.val+j.val ∧
    4*k.val+j.val < 16 ∧ 16*lane.val+4*k.val+j.val < 416 := by
  have hb : (Usize.wrapping_mul 16#usize lane).val = 16*lane.val := by
    apply geometry_small_mul
    change 16*lane.val < 4294967296
    omega
  have hm : (Usize.wrapping_mul 4#usize k).val = 4*k.val := by
    apply geometry_small_mul
    change 4*k.val < 4294967296
    omega
  have hkj : (Usize.wrapping_add (Usize.wrapping_mul 4#usize k) j).val = 4*k.val+j.val := by
    rw [geometry_small_add,hm]
    rw [hm]; omega
  have hbk : (Usize.wrapping_add (Usize.wrapping_mul 16#usize lane)
      (Usize.wrapping_mul 4#usize k)).val = 16*lane.val+4*k.val := by
    rw [geometry_small_add,hb,hm]
    rw [hb,hm]; omega
  refine ⟨hb,hm,hkj,hbk,?_,by omega,by omega⟩
  rw [geometry_small_add,hbk]
  rw [hbk]; omega

#print axioms first_base_product
#print axioms first_base_indices
end AspisRefine
