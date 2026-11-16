import Aeneas

/-! Width-generic no-wrap facts for the four pinned WideExact encoder
wrapping sites (Funs.lean:1240,1241,1242,1251). -/
namespace AspisRefine
open Aeneas Aeneas.Std

/-- The encoder guard alone bounds all four wrapping index operations.
This works for either platform word width and assumes no PlatformWord64 fact. -/
theorem wide_encoder_index_no_wrap (index : Usize) (h : index.val < 8) :
    (Usize.wrapping_mul 4#usize index).val = 4 * index.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize index) 4#usize).val =
      4 * index.val + 4 ∧
    (Usize.wrapping_add index 1#usize).val = index.val + 1 := by
  have hs : 32 < UScalar.size .Usize := by
    simp only [UScalar.size_def, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  have hm : 4 * index.val < UScalar.size .Usize := by omega
  have ha : 4 * index.val + 4 < UScalar.size .Usize := by omega
  have hi : index.val + 1 < UScalar.size .Usize := by omega
  have he : (Usize.wrapping_mul 4#usize index).val = 4 * index.val := by
    rw [Usize.wrapping_mul_val_eq]
    simpa using Nat.mod_eq_of_lt hm
  refine ⟨he, ?_, ?_⟩
  · rw [Usize.wrapping_add_val_eq, he]
    simpa using Nat.mod_eq_of_lt ha
  · rw [Usize.wrapping_add_val_eq]
    simpa using Nat.mod_eq_of_lt hi

#print axioms wide_encoder_index_no_wrap
end AspisRefine
