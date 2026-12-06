import Operations
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false

theorem add32_no_wrap (x y : U32) (h : x.val + y.val < 4294967296) :
    (U32.wrapping_add x y).val = x.val + y.val := by
  rw [U32.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

theorem sub32_no_wrap (x y : U32) (h : y.val ≤ x.val) :
    (U32.wrapping_sub x y).val = x.val - y.val := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (4294967296 - y.val)) % 4294967296 = x.val - y.val
  have hx := U32.le_max x
  have hy := U32.le_max y
  have he : x.val + (4294967296 - y.val) = (x.val - y.val) + 4294967296 := by omega
  rw [he, Nat.add_mod]
  have hb : x.val - y.val < 4294967296 := by omega
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hb]

theorem conditional_sub_canonical (s : U32) (hs : s.val < 4294967294) :
    CanonM (if s ≥ aspis_core.field.P then U32.wrapping_sub s aspis_core.field.P else s) := by
  split_ifs with h
  · have hg : 2147483647 ≤ s.val := by simpa [aspis_core.field.P, UScalar.le_equiv] using h
    unfold CanonM
    rw [sub32_no_wrap _ _ (by simpa [aspis_core.field.P] using hg)]
    simp [aspis_core.field.P]
    omega
  · have hg : ¬ 2147483647 ≤ s.val := by simpa [aspis_core.field.P, UScalar.le_equiv] using h
    unfold CanonM
    omega

theorem field_add_canonical (x y z : M31) (hx : CanonM x) (hy : CanonM y)
    (h : aspis_core.field.M31.add x y = ok z) : CanonM z := by
  have hv := add32_no_wrap x y (by unfold CanonM at hx hy; omega)
  have hb : (U32.wrapping_add x y).val < 4294967294 := by
    rw [hv]; unfold CanonM at hx hy; omega
  have hc := conditional_sub_canonical _ hb
  simp only [aspis_core.field.M31.add, lift, bind_ok] at h
  split_ifs at h with hg
  · have he := Result.ok_injective h
    rw [if_pos hg] at hc
    rwa [he] at hc
  · have he := Result.ok_injective h
    rw [if_neg hg] at hc
    rwa [he] at hc

theorem field_sub_canonical (x y z : M31) (hx : CanonM x) (hy : CanonM y)
    (h : aspis_core.field.M31.sub x y = ok z) : CanonM z := by
  have ha : (U32.wrapping_add x aspis_core.field.P).val = x.val + 2147483647 := by
    rw [add32_no_wrap]
    · simp [aspis_core.field.P]
    · simp [aspis_core.field.P]
      unfold CanonM at hx; omega
  have hs : (U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y).val =
      x.val + 2147483647 - y.val := by
    rw [sub32_no_wrap, ha]
    rw [ha]; unfold CanonM at hy; omega
  have hb : (U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y).val < 4294967294 := by
    rw [hs]; unfold CanonM at hx hy; omega
  have hc := conditional_sub_canonical _ hb
  simp only [aspis_core.field.M31.sub, lift, bind_ok] at h
  split_ifs at h with hg
  · have he := Result.ok_injective h
    rw [if_pos hg] at hc
    rwa [he] at hc
  · have he := Result.ok_injective h
    rw [if_neg hg] at hc
    rwa [he] at hc

#print axioms field_add_canonical
#print axioms field_sub_canonical
end I1
