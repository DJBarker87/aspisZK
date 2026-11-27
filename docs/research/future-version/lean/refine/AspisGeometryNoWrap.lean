import AspisGeometryScalar

namespace AspisRefine
open Aeneas Aeneas.Std

theorem geometry_word_size_lower : 4294967296 ≤ 2^UScalarTy.Usize.numBits := by
  exact @Nat.pow_le_pow_right 2 (by decide) 32 UScalarTy.Usize.numBits System.Platform.le_numBits

theorem geometry_small_mul (a b : Usize) (hb : a.val*b.val < 4294967296) :
    (Usize.wrapping_mul a b).val = a.val*b.val := by
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hb geometry_word_size_lower)

theorem geometry_small_add (a b : Usize) (hb : a.val+b.val < 4294967296) :
    (Usize.wrapping_add a b).val = a.val+b.val := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hb geometry_word_size_lower)

/-- :11363/:11373/:11374 after the first checked FibreIndex.new. -/
theorem geometry_quad_index_no_wrap (i : Usize) (hi : i.val < 65536) :
    (Usize.wrapping_mul i 4#usize).val = i.val*4 ∧
    (Usize.wrapping_add (Usize.wrapping_mul i 4#usize) 3#usize).val = i.val*4+3 := by
  have hm : (Usize.wrapping_mul i 4#usize).val = i.val*4 := by
    apply geometry_small_mul; change i.val*4 < 4294967296; omega
  refine ⟨hm, ?_⟩
  have hb : (Usize.wrapping_mul i 4#usize).val + (3#usize).val < 4294967296 := by
    rw [hm]; change i.val*4+3 < 4294967296; omega
  simpa only [hm, UScalar.ofNatCore_val_eq] using geometry_small_add _ _ hb

/-- :11148--:11160, including every offset 0..4. -/
theorem geometry_group_index_no_wrap (i count offset : Usize)
    (hi : i.val < count.val) (hc : count.val ≤ 22) (ho : offset.val ≤ 4) :
    (Usize.wrapping_mul 5#usize i).val = 5*i.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 5#usize i) offset).val = 5*i.val+offset.val := by
  have hm : (Usize.wrapping_mul 5#usize i).val = 5*i.val := by
    apply geometry_small_mul; change 5*i.val < 4294967296; omega
  refine ⟨hm, ?_⟩
  rw [geometry_small_add, hm]
  rw [hm]
  omega

/-- :11165 (group increment) and :11279 (prefix increment): the actual
loop guard is sufficient, without a small-array restriction. -/
theorem geometry_guard_increment_no_wrap (i bound : Usize) (h : i.val < bound.val) :
    (Usize.wrapping_add i 1#usize).val = i.val+1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  simp only [UScalar.ofNatCore_val_eq]
  apply Nat.mod_eq_of_lt
  have := bound.hBounds
  omega

/-- :11212, from the backwards-loop guard. -/
theorem geometry_suffix_decrement_no_wrap (i : Usize) (hi : 0 < i.val) :
    (Usize.wrapping_sub i 1#usize).val = i.val-1 := by
  exact usize_sub_no_wrap i 1#usize (by change 1 ≤ i.val; omega)

/-- :11496/:11498/:11499, from the emitted range guards. -/
theorem geometry_capacity_no_wrap (s e : Usize) (hs : s.val ≤ e.val) (he : e.val ≤ 22) :
    (Usize.wrapping_sub e s).val = e.val-s.val ∧
    (Usize.wrapping_mul (Usize.wrapping_sub e s) 5#usize).val = (e.val-s.val)*5 := by
  have hd := usize_sub_no_wrap e s hs
  refine ⟨hd, ?_⟩
  have hb : (Usize.wrapping_sub e s).val * (5#usize).val < 4294967296 := by
    rw [hd]; change (e.val-s.val)*5 < 4294967296; omega
  simpa only [hd, UScalar.ofNatCore_val_eq] using geometry_small_mul _ _ hb

#print axioms geometry_word_size_lower
#print axioms geometry_small_mul
#print axioms geometry_small_add
#print axioms geometry_quad_index_no_wrap
#print axioms geometry_group_index_no_wrap
#print axioms geometry_guard_increment_no_wrap
#print axioms geometry_suffix_decrement_no_wrap
#print axioms geometry_capacity_no_wrap
end AspisRefine
