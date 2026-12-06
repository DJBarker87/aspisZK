import AspisAbsField

namespace AspisRefine
open Aeneas Aeneas.Std

/-- Shape lemma for the paired factor: three products of 31-bit limbs. -/
theorem final_pair_product_bound (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    a*b < 4611686018427387904 := by
  have h := Nat.mul_le_mul (show a ≤ 2147483647 by omega) (show b ≤ 2147483647 by omega)
  norm_num at h
  omega

/-- All multiplies and all left-associated additions of a paired factor
limb are exact u64 operations. delta=1 is limb 0; delta=0 is limbs 1..3. -/
theorem final_pair_limb_no_wrap (l0 l1 l01 x0 x1 x01 delta : U64)
    (hl0 : l0.val < 2147483648) (hl1 : l1.val < 2147483648)
    (hl01 : l01.val < 2147483648) (hx0 : x0.val < 2147483648)
    (hx1 : x1.val < 2147483648) (hx01 : x01.val < 2147483648)
    (hd : delta.val ≤ 1) :
    (U64.wrapping_mul l0 x0).val = l0.val*x0.val ∧
    (U64.wrapping_mul l1 x1).val = l1.val*x1.val ∧
    (U64.wrapping_mul l01 x01).val = l01.val*x01.val ∧
    (U64.wrapping_add delta (U64.wrapping_mul l0 x0)).val = delta.val+l0.val*x0.val ∧
    (U64.wrapping_add (U64.wrapping_add delta (U64.wrapping_mul l0 x0))
      (U64.wrapping_mul l1 x1)).val = delta.val+l0.val*x0.val+l1.val*x1.val ∧
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add delta (U64.wrapping_mul l0 x0))
      (U64.wrapping_mul l1 x1)) (U64.wrapping_mul l01 x01)).val =
        delta.val+l0.val*x0.val+l1.val*x1.val+l01.val*x01.val ∧
    delta.val+l0.val*x0.val+l1.val*x1.val+l01.val*x01.val < 3*2^62+1 ∧
    delta.val+l0.val*x0.val+l1.val*x1.val+l01.val*x01.val < 2^64 := by
  have h0 := final_pair_product_bound _ _ hl0 hx0
  have h1 := final_pair_product_bound _ _ hl1 hx1
  have h01 := final_pair_product_bound _ _ hl01 hx01
  have e0 : (U64.wrapping_mul l0 x0).val = l0.val*x0.val := by
    rw [U64.wrapping_mul_val_eq,UScalar.size_def]
    apply Nat.mod_eq_of_lt; change l0.val*x0.val < 18446744073709551616; omega
  have e1 : (U64.wrapping_mul l1 x1).val = l1.val*x1.val := by
    rw [U64.wrapping_mul_val_eq,UScalar.size_def]
    apply Nat.mod_eq_of_lt; change l1.val*x1.val < 18446744073709551616; omega
  have e01 : (U64.wrapping_mul l01 x01).val = l01.val*x01.val := by
    rw [U64.wrapping_mul_val_eq,UScalar.size_def]
    apply Nat.mod_eq_of_lt; change l01.val*x01.val < 18446744073709551616; omega
  have add (a b : U64) (h : a.val+b.val < 18446744073709551616) :
      (U64.wrapping_add a b).val = a.val+b.val := by
    rw [U64.wrapping_add_val_eq,UScalar.size_def]
    exact Nat.mod_eq_of_lt h
  have ea := add delta (U64.wrapping_mul l0 x0) (by rw [e0]; omega)
  have eb := add (U64.wrapping_add delta (U64.wrapping_mul l0 x0))
    (U64.wrapping_mul l1 x1) (by rw [ea,e1]; omega)
  have ec := add (U64.wrapping_add (U64.wrapping_add delta (U64.wrapping_mul l0 x0))
    (U64.wrapping_mul l1 x1)) (U64.wrapping_mul l01 x01) (by rw [eb,ea,e1,e01]; omega)
  refine ⟨e0,e1,e01,?_,?_,?_,?_,?_⟩
  · simpa only [e0] using ea
  · simpa only [ea,e0,e1] using eb
  · simpa only [eb,ea,e0,e1,e01] using ec
  · norm_num; omega
  · norm_num; omega

#print axioms final_pair_product_bound
#print axioms final_pair_limb_no_wrap
end AspisRefine
