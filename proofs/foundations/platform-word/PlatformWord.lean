import Aeneas

/-!
# Word-Width-Polymorphic `Usize` Foundation (`PlatformWord`)

Shared foundation module sitting at the bottom of the privacy proof import order.
Replaces the 64-bit-only `System.Platform.numBits = 64` assumption with the
platform-independent disjunction `System.Platform.numBits = 32 ∨ System.Platform.numBits = 64`,
proved once from Lean 4's built-in `System.Platform.numBits_eq` (`platformWord_holds`).

Every arithmetic, shift, literal, and cast helper in this module holds on both
32-bit (`wasm32`) and 64-bit (`x86_64`) targets with zero extra axioms.
-/

set_option autoImplicit false

/-- The platform word-width fact true on every supported Lean 4 target (32-bit and 64-bit). -/
abbrev PlatformWord : Prop :=
  System.Platform.numBits = 32 ∨ System.Platform.numBits = 64

/-- Unconditional proof of `PlatformWord` from Lean 4's built-in `System.Platform.numBits_eq`. -/
theorem platformWord_holds : PlatformWord :=
  System.Platform.numBits_eq

namespace PlatformWord

open Aeneas Aeneas.Std Result

private theorem exists_of_wp_spec {α : Type _} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
  | vis e k => exact ((Aeneas.Std.WP.spec_vis e k).mp h).elim

/-! ## 1. Word width, size, and max bounds -/

theorem numBits_eq : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 :=
  platformWord_holds

theorem numBits_ge_32 : 32 ≤ System.Platform.numBits := by
  rcases platformWord_holds with h | h <;> rw [h] <;> decide

theorem numBits_le_64 : System.Platform.numBits ≤ 64 := by
  rcases platformWord_holds with h | h <;> rw [h] <;> decide

theorem usize_numBits_eq : UScalarTy.Usize.numBits = System.Platform.numBits := by
  simp [UScalarTy.numBits]

theorem usize_numBits_eq' : Usize.numBits = System.Platform.numBits := by
  simp [Usize.numBits]

theorem usize_numBits_ge_32 : 32 ≤ UScalarTy.Usize.numBits := by
  rw [usize_numBits_eq]; exact numBits_ge_32

theorem usize_numBits_le_64 : UScalarTy.Usize.numBits ≤ 64 := by
  rw [usize_numBits_eq]; exact numBits_le_64

theorem usize_numBits_ge_32' : 32 ≤ Usize.numBits := by
  rw [usize_numBits_eq']; exact numBits_ge_32

theorem usize_numBits_le_64' : Usize.numBits ≤ 64 := by
  rw [usize_numBits_eq']; exact numBits_le_64

theorem two_pow_32_le_two_pow_numBits : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
  Nat.pow_le_pow_right (by decide) numBits_ge_32

theorem two_pow_numBits_le_two_pow_64 : 2 ^ System.Platform.numBits ≤ 2 ^ 64 :=
  Nat.pow_le_pow_right (by decide) numBits_le_64

theorem two_pow_32_le_two_pow_usize_numBits : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
  rw [usize_numBits_eq]; exact two_pow_32_le_two_pow_numBits

theorem two_pow_usize_numBits_le_two_pow_64 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
  rw [usize_numBits_eq]; exact two_pow_numBits_le_two_pow_64

theorem uscalar_usize_size_eq_usize_size : UScalar.size .Usize = Usize.size := by
  simp [UScalar.size_def, Usize.size, UScalarTy.numBits, Usize.numBits]

theorem uscalar_usize_max_eq_usize_max : UScalar.max .Usize = Usize.max := by
  simp [UScalar.max, Usize.max, UScalar.size_def, UScalarTy.numBits, Usize.numBits]

theorem uscalar_usize_size_ge : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def]; exact two_pow_32_le_two_pow_usize_numBits

theorem uscalar_usize_size_le : UScalar.size .Usize ≤ 2 ^ 64 := by
  rw [UScalar.size_def]; exact two_pow_usize_numBits_le_two_pow_64

theorem usize_size_ge : 2 ^ 32 ≤ Usize.size := by
  rw [← uscalar_usize_size_eq_usize_size]; exact uscalar_usize_size_ge

theorem usize_size_le : Usize.size ≤ 2 ^ 64 := by
  rw [← uscalar_usize_size_eq_usize_size]; exact uscalar_usize_size_le

theorem uscalar_usize_max_ge : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by
  have hs := uscalar_usize_size_ge
  rw [UScalar.max, UScalar.size_def] at *
  omega

theorem uscalar_usize_max_le : UScalar.max .Usize ≤ 2 ^ 64 - 1 := by
  have hs := uscalar_usize_size_le
  rw [UScalar.max, UScalar.size_def] at *
  omega

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [← uscalar_usize_max_eq_usize_max]; exact uscalar_usize_max_ge

theorem usize_max_le : Usize.max ≤ 2 ^ 64 - 1 := by
  rw [← uscalar_usize_max_eq_usize_max]; exact uscalar_usize_max_le

theorem usize_val_lt_uscalar_size (x : Usize) : x.val < UScalar.size .Usize := by
  rw [UScalar.size_def]; exact x.bv.isLt

theorem usize_val_lt_size (x : Usize) : x.val < Usize.size := by
  rw [← uscalar_usize_size_eq_usize_size]; exact usize_val_lt_uscalar_size x

theorem usize_val_lt_two_pow_numBits (x : Usize) : x.val < 2 ^ System.Platform.numBits := by
  have h := x.bv.isLt
  simpa [UScalarTy.numBits] using h

theorem usize_val_lt_two_pow_64 (x : Usize) : x.val < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (usize_val_lt_size x) usize_size_le

theorem lt_usize_size_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) : n < Usize.size :=
  Nat.lt_of_lt_of_le h usize_size_ge

theorem lt_uscalar_usize_size_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) : n < UScalar.size .Usize :=
  Nat.lt_of_lt_of_le h uscalar_usize_size_ge

theorem lt_two_pow_numBits_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ System.Platform.numBits :=
  Nat.lt_of_lt_of_le h two_pow_32_le_two_pow_numBits

theorem lt_two_pow_usize_numBits_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ UScalarTy.Usize.numBits :=
  Nat.lt_of_lt_of_le h two_pow_32_le_two_pow_usize_numBits

theorem le_usize_max_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) : n ≤ Usize.max := by
  have hm := usize_max_ge; omega

theorem le_uscalar_usize_max_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) : n ≤ UScalar.max .Usize := by
  rw [uscalar_usize_max_eq_usize_max]; exact le_usize_max_of_lt_2_32 h

theorem mod_usize_size_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) : n % Usize.size = n :=
  Nat.mod_eq_of_lt (lt_usize_size_of_lt_2_32 h)

theorem mod_two_pow_numBits_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) :
    n % 2 ^ System.Platform.numBits = n :=
  Nat.mod_eq_of_lt (lt_two_pow_numBits_of_lt_2_32 h)

theorem mod_two_pow_usize_numBits_of_lt_2_32 {n : Nat} (h : n < 2 ^ 32) :
    n % 2 ^ UScalarTy.Usize.numBits = n :=
  Nat.mod_eq_of_lt (lt_two_pow_usize_numBits_of_lt_2_32 h)

/-! ## 2. Literals and `UScalar.ofNat` / `Usize.ofNatCore` -/

theorem usize_cMax_eq : UScalar.cMax .Usize = 2 ^ 32 - 1 := by
  decide

theorem usize_ofNatCore_val (n : Nat) (h : n < 2 ^ UScalarTy.Usize.numBits) :
    (Usize.ofNatCore n h).val = n :=
  Usize.ofNatCore_val_eq h

theorem usize_ofNatCore_val_of_lt_2_32 (n : Nat) (h : n < 2 ^ 32) :
    (Usize.ofNatCore n (lt_two_pow_usize_numBits_of_lt_2_32 h)).val = n :=
  Usize.ofNatCore_val_eq (lt_two_pow_usize_numBits_of_lt_2_32 h)

theorem usize_ofNat_val (n : Nat) (h : n ≤ UScalar.cMax .Usize) :
    (UScalar.ofNat (ty := .Usize) n h).val = n := by
  simp [UScalar.ofNat, UScalar.ofNatCore_val_eq]

theorem usize_ofNat_val_of_lt_2_32 (n : Nat) (h : n < 2 ^ 32) :
    (UScalar.ofNat (ty := .Usize) n (by rw [usize_cMax_eq]; omega)).val = n :=
  usize_ofNat_val n (by rw [usize_cMax_eq]; omega)

theorem usize_ofNat_bv_toNat (n : Nat) (h : n ≤ UScalar.cMax .Usize) :
    (UScalar.ofNat (ty := .Usize) n h).bv.toNat = n :=
  usize_ofNat_val n h

theorem usize_lit_val (n : Nat) (h : n ≤ UScalar.cMax .Usize) :
    (Usize.ofNat n h).val = n :=
  usize_ofNat_val n h

/-! ## 3. No-overflow arithmetic on `Usize` (results `< 2 ^ 32`) -/

theorem usize_wrapping_add_val (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_lt_2_32 h)

theorem usize_wrapping_add_one (a : Usize) (h : a.val + 1 < 2 ^ 32) :
    (Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  have h1 : (1#usize).val = 1 := rfl
  simpa [h1] using usize_wrapping_add_val a 1#usize (by omega)

theorem usize_wrapping_sub_val (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := usize_val_lt_uscalar_size a
  have hb : b.val < UScalar.size .Usize := usize_val_lt_uscalar_size b
  have he : a.val + (UScalar.size .Usize - b.val) =
      (a.val - b.val) + UScalar.size .Usize := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem usize_wrapping_mul_val (a b : Usize) (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt (lt_uscalar_usize_size_of_lt_2_32 h)

theorem usize_add_ok (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val :=
  exists_of_wp_spec (UScalar.add_spec (le_uscalar_usize_max_of_lt_2_32 h))

theorem usize_sub_ok (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc, hpost⟩ := exists_of_wp_spec (UScalar.sub_spec h)
  exact ⟨c, hc, hpost.1⟩

theorem usize_mul_ok (a b : Usize) (h : a.val * b.val < 2 ^ 32) :
    ∃ c : Usize, a * b = ok c ∧ c.val = a.val * b.val :=
  exists_of_wp_spec (UScalar.mul_spec (le_uscalar_usize_max_of_lt_2_32 h))

/-! ## 4. Shifts on `Usize` (shift `< 32`, left-shift result `< 2 ^ 32`) -/

theorem usize_shiftLeft_ok (x : Usize) (s : Nat)
    (hs : s < 32) (hr : x.val * 2 ^ s < 2 ^ 32) :
    ∃ y : Usize, UScalar.shiftLeft x s = ok y ∧ y.val = x.val * 2 ^ s := by
  have hlt : s < UScalarTy.Usize.numBits :=
    Nat.lt_of_lt_of_le hs usize_numBits_ge_32
  refine ⟨⟨x.bv.shiftLeft s⟩, ?_, ?_⟩
  · unfold UScalar.shiftLeft
    simp only [hlt, ↓reduceIte]
  · change (x.bv <<< s).toNat = x.val * 2 ^ s
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact mod_two_pow_usize_numBits_of_lt_2_32 hr

theorem usize_shiftLeft_uscalar_ok {tys : UScalarTy} (x : Usize) (s : UScalar tys)
    (hs : s.val < 32) (hr : x.val * 2 ^ s.val < 2 ^ 32) :
    ∃ y : Usize, x <<< s = ok y ∧ y.val = x.val * 2 ^ s.val := by
  change ∃ y : Usize, UScalar.shiftLeft x s.val = ok y ∧ y.val = x.val * 2 ^ s.val
  exact usize_shiftLeft_ok x s.val hs hr

theorem usize_shiftLeft_iscalar_ok {tys : IScalarTy} (x : Usize) (s : IScalar tys)
    (hnn : 0 ≤ s.val) (hs : s.val.toNat < 32) (hr : x.val * 2 ^ s.val.toNat < 2 ^ 32) :
    ∃ y : Usize, x <<< s = ok y ∧ y.val = x.val * 2 ^ s.val.toNat := by
  change ∃ y : Usize, UScalar.shiftLeft_IScalar x s = ok y ∧ y.val = x.val * 2 ^ s.val.toNat
  unfold UScalar.shiftLeft_IScalar
  have hge : s.val ≥ 0 := hnn
  simp only [hge, ↓reduceIte]
  have htn : s.toNat = s.val.toNat := rfl
  rw [htn]
  exact usize_shiftLeft_ok x s.val.toNat hs hr

theorem usize_shiftLeft_uscalar_eq {tys : UScalarTy} (x : Usize) (s : UScalar tys)
    (hs : s.val < 32) (hr : x.val * 2 ^ s.val < 2 ^ 32)
    (y : Usize) (hy : y.val = x.val * 2 ^ s.val) :
    x <<< s = ok y := by
  obtain ⟨z, hz, hzv⟩ := usize_shiftLeft_uscalar_ok x s hs hr
  have hzy : z = y := UScalar.eq_of_val_eq (hzv.trans hy.symm)
  rwa [← hzy]

theorem usize_shiftLeft_iscalar_eq {tys : IScalarTy} (x : Usize) (s : IScalar tys)
    (hnn : 0 ≤ s.val) (hs : s.val.toNat < 32) (hr : x.val * 2 ^ s.val.toNat < 2 ^ 32)
    (y : Usize) (hy : y.val = x.val * 2 ^ s.val.toNat) :
    x <<< s = ok y := by
  obtain ⟨z, hz, hzv⟩ := usize_shiftLeft_iscalar_ok x s hnn hs hr
  have hzy : z = y := UScalar.eq_of_val_eq (hzv.trans hy.symm)
  rwa [← hzy]

theorem usize_one_shiftLeft_uscalar_ok {tys : UScalarTy} (s : UScalar tys)
    (hs : s.val < 32) :
    ∃ y : Usize, 1#usize <<< s = ok y ∧ y.val = 2 ^ s.val := by
  have h1 : (1#usize).val = 1 := rfl
  have hr : (1#usize).val * 2 ^ s.val < 2 ^ 32 := by
    rw [h1, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hs
  obtain ⟨y, hy, hyv⟩ := usize_shiftLeft_uscalar_ok 1#usize s hs hr
  exact ⟨y, hy, by simpa [h1] using hyv⟩

theorem usize_one_shiftLeft_iscalar_ok {tys : IScalarTy} (s : IScalar tys)
    (hnn : 0 ≤ s.val) (hs : s.val.toNat < 32) :
    ∃ y : Usize, 1#usize <<< s = ok y ∧ y.val = 2 ^ s.val.toNat := by
  have h1 : (1#usize).val = 1 := rfl
  have hr : (1#usize).val * 2 ^ s.val.toNat < 2 ^ 32 := by
    rw [h1, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hs
  obtain ⟨y, hy, hyv⟩ := usize_shiftLeft_iscalar_ok 1#usize s hnn hs hr
  exact ⟨y, hy, by simpa [h1] using hyv⟩

theorem usize_shiftRight_ok (x : Usize) (s : Nat) (hs : s < 32) :
    ∃ y : Usize, UScalar.shiftRight x s = ok y ∧ y.val = x.val / 2 ^ s := by
  have hlt : s < UScalarTy.Usize.numBits :=
    Nat.lt_of_lt_of_le hs usize_numBits_ge_32
  refine ⟨⟨x.bv.ushiftRight s⟩, ?_, ?_⟩
  · unfold UScalar.shiftRight
    simp only [hlt, ↓reduceIte]
  · change (x.bv.ushiftRight s).toNat = x.val / 2 ^ s
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl

theorem usize_shiftRight_uscalar_ok {tys : UScalarTy} (x : Usize) (s : UScalar tys)
    (hs : s.val < 32) :
    ∃ y : Usize, x >>> s = ok y ∧ y.val = x.val / 2 ^ s.val := by
  change ∃ y : Usize, UScalar.shiftRight x s.val = ok y ∧ y.val = x.val / 2 ^ s.val
  exact usize_shiftRight_ok x s.val hs

theorem usize_shiftRight_iscalar_ok {tys : IScalarTy} (x : Usize) (s : IScalar tys)
    (hnn : 0 ≤ s.val) (hs : s.val.toNat < 32) :
    ∃ y : Usize, x >>> s = ok y ∧ y.val = x.val / 2 ^ s.val.toNat := by
  change ∃ y : Usize, UScalar.shiftRight_IScalar x s = ok y ∧ y.val = x.val / 2 ^ s.val.toNat
  unfold UScalar.shiftRight_IScalar
  have hge : s.val ≥ 0 := hnn
  simp only [hge, ↓reduceIte]
  have htn : s.toNat = s.val.toNat := rfl
  rw [htn]
  exact usize_shiftRight_ok x s.val.toNat hs

theorem usize_wrapping_shl_val (x : Usize) (s : U32)
    (hs : s.val < 32) (hr : x.val * 2 ^ s.val < 2 ^ 32) :
    (Usize.wrapping_shl x s).val = x.val * 2 ^ s.val := by
  have hlt : s.val < UScalarTy.Usize.numBits :=
    Nat.lt_of_lt_of_le hs usize_numBits_ge_32
  change (x.bv <<< (s.val % UScalarTy.Usize.numBits)).toNat = x.val * 2 ^ s.val
  rw [Nat.mod_eq_of_lt hlt, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact mod_two_pow_usize_numBits_of_lt_2_32 hr

theorem usize_wrapping_shr_val (x : Usize) (s : U32) (hs : s.val < 32) :
    (Usize.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  have hlt : s.val < UScalarTy.Usize.numBits :=
    Nat.lt_of_lt_of_le hs usize_numBits_ge_32
  change (x.bv.ushiftRight (s.val % UScalarTy.Usize.numBits)).toNat = x.val / 2 ^ s.val
  rw [Nat.mod_eq_of_lt hlt, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-! ## 5. Casts to and from `Usize` -/

theorem cast_u8_to_usize_val (x : U8) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx : x.val < 2 ^ 32 := Nat.lt_trans x.bv.isLt (by decide)
  exact mod_two_pow_usize_numBits_of_lt_2_32 hx

theorem cast_u16_to_usize_val (x : U16) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx : x.val < 2 ^ 32 := Nat.lt_trans x.bv.isLt (by decide)
  exact mod_two_pow_usize_numBits_of_lt_2_32 hx

theorem cast_u32_to_usize_val (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx : x.val < 2 ^ 32 := x.bv.isLt
  exact mod_two_pow_usize_numBits_of_lt_2_32 hx

theorem cast_bool_to_usize_val (b : Bool) : (UScalar.cast_fromBool .Usize b).val = b.toNat :=
  UScalar.cast_fromBool_val_eq .Usize b

theorem cast_usize_to_u32_val (x : Usize) (h : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

theorem cast_usize_to_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (usize_val_lt_two_pow_64 x)

theorem cast_u64_to_usize_val (x : U64) (h : x.val < 2 ^ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact mod_two_pow_usize_numBits_of_lt_2_32 h

theorem u64_and_0xff_val (x : U64) : (x &&& 255#u64).val = x.val % 256 := by
  change (x.bv &&& BitVec.ofNat 64 255).toNat = x.val % 256
  rw [BitVec.toNat_and]
  change x.val &&& 255 = x.val % 256
  simpa using Nat.and_two_pow_sub_one_eq_mod x.val 8

theorem u64_and_0xff_lt (x : U64) : (x &&& 255#u64).val < 256 := by
  rw [u64_and_0xff_val]
  exact Nat.mod_lt _ (by decide)

theorem cast_u64_and_0xff_to_usize_val (x : U64) :
    (UScalar.cast .Usize (x &&& 255#u64)).val = x.val % 256 := by
  rw [cast_u64_to_usize_val _ (Nat.lt_trans (u64_and_0xff_lt x) (by decide)), u64_and_0xff_val]

theorem cast_u64_and_0xff_to_usize_lt (x : U64) :
    (UScalar.cast .Usize (x &&& 255#u64)).val < 256 := by
  rw [cast_u64_and_0xff_to_usize_val]
  exact Nat.mod_lt _ (by decide)

end PlatformWord
