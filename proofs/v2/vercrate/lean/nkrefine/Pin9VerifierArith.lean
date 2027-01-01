import AspisV2.Funs
import AspisV2Pin8.Funs
import nkrefine.CrateFieldBridge

/-!
# VERCRATE-FULL Verifier Field-Layer Refinement (`Pin9VerifierArith`)

Bridges the `solmath-fields`-backed verifier translation `AspisV2Pin8` back to the pinned
`AspisV2` implementation by discharging every swapped M31, Quintic, Prepared, DenseDot,
ScalarDot, Decic, and DenseDotGF operation through `CrateFieldBridge` (which consumes
`CrateVerifierEq` and the crate's own Lean proofs `Field.lean`, `Inv.lean`, `Bytes.lean`,
`Quintic.lean`, and `Decic.lean`).
-/

namespace V2.NKRefine.Pin9VerifierArith
open Aeneas Aeneas.Std
open V2.NKRefine.CrateVerifierEq V2.NKRefine.CrateFieldBridge
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ### Basic constants and arithmetic helpers -/

theorem p_u64_eq :
    AspisV2Pin8.solmath_fields.quintic.P_U64 = AspisV2.aspis_core.field.quintic.P_U64 :=
  eq_crate_P_U64_old

theorem p_u64_val : AspisV2.aspis_core.field.quintic.P_U64.val = 2147483647 := by
  unfold AspisV2.aspis_core.field.quintic.P_U64; rfl

theorem p_u32_eq :
    AspisV2Pin8.solmath_fields.quintic.P_U32 = AspisV2.aspis_core.field.quintic.P_U32 :=
  eq_crate_P_U32_old

theorem p_u32_val : AspisV2.aspis_core.field.quintic.P_U32.val = 2147483647 := by
  unfold AspisV2.aspis_core.field.quintic.P_U32; rfl

theorem u64_add_val_of_lt (a b : Std.U64) (h : a.val + b.val < 18446744073709551616) :
    (Std.U64.wrapping_add a b).val = a.val + b.val := by
  rw [Std.U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

theorem u64_mul_val_of_lt (a b : Std.U64) (h : a.val * b.val < 18446744073709551616) :
    (Std.U64.wrapping_mul a b).val = a.val * b.val := by
  rw [Std.U64.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

theorem u64_sub_val_of_le (a b : Std.U64) (h : b.val ≤ a.val) :
    (Std.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [Std.U64.wrapping_sub_val_eq, UScalar.size_def]
  have ha := a.hBounds; have hb := b.hBounds
  change a.val < 18446744073709551616 at ha; change b.val < 18446744073709551616 at hb
  change (a.val + (18446744073709551616 - b.val)) % 18446744073709551616 = _
  omega

theorem sub_mod_congr {a b c d p : ℕ} (hp : 0 < p) (hab : b ≤ a) (hcd : d ≤ c)
    (hac : a % p = c % p) (hbd : b % p = d % p) :
    (a - b) % p = (c - d) % p := by
  have haux : ∀ x y : ℕ, y ≤ x → (x - y) % p = (x % p + (p - y % p)) % p := by
    intro x y hyx
    have hdm := Nat.div_add_mod y p
    have hmy := Nat.mod_lt y hp
    have hmul : p * (y / p + 1) = p * (y / p) + p := Nat.mul_succ p (y / p)
    calc (x - y) % p = ((x - y) + p * (y / p + 1)) % p := by rw [Nat.add_mul_mod_self_left]
      _ = (x + (p - y % p)) % p := by congr 1; omega
      _ = (x % p + (p - y % p) % p) % p := Nat.add_mod x (p - y % p) p
      _ = (x % p + (p - y % p)) % p := by rw [← Nat.add_mod, Nat.mod_add_mod]
  rw [haux a b hab, haux c d hcd, hac, hbd]

theorem cast_u32_u64_le (x : Std.U32) : (UScalar.cast .U64 x).val ≤ 4294967295 := by
  rw [U32.cast_U64_val_eq]; have := x.hBounds; change x.val < 4294967296 at this; omega

theorem arr5_idx_ok {α : Type} (a : Array α 5#usize) (i : Usize) (hi : i.val < 5) :
    ∃ x, Array.index_usize a i = Result.ok x ∧ a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], by simp [Array.index_usize, List.getElem?_eq_getElem hlt], List.getElem?_eq_getElem hlt⟩

theorem arr5_mk_idx {α : Type} (x0 x1 x2 x3 x4 : α) :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 0#usize = Result.ok x0 ∧
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 1#usize = Result.ok x1 ∧
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 2#usize = Result.ok x2 ∧
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 3#usize = Result.ok x3 ∧
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 4#usize = Result.ok x4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mod_fold_eq (n : ℕ) :
    (n % 2147483648 + n / 2147483648) % 2147483647 = n % 2147483647 := by
  have h : n = (n / 2147483648) * 2147483647 + (n % 2147483648 + n / 2147483648) := by omega
  conv_rhs => rw [h, Nat.mul_add_mod_self_right]

theorem add_mod_congr {a a' b b' m : ℕ}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a + b) % m = (a' + b') % m := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem mul_mod_congr {a a' b b' m : ℕ}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a * b) % m = (a' * b') % m := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

/-! ### Canonicality predicates -/

def CanonF (q : AspisV2.aspis_core.field.quintic.Quintic) : Prop :=
  ∀ i < 5, (q.val[i]?.getD 0#u32).val < 2147483647

def LePF (q : AspisV2.aspis_core.field.quintic.Quintic) : Prop :=
  ∀ i < 5, (q.val[i]?.getD 0#u32).val ≤ 2147483647

theorem CanonF.lePF {q : AspisV2.aspis_core.field.quintic.Quintic} (hq : CanonF q) : LePF q :=
  fun i hi => Nat.le_of_lt (hq i hi)

def CanonG (g : AspisV2.aspis_core.field.decic.Decic) : Prop :=
  CanonF g.lo ∧ CanonF g.hi

theorem canonF_iff_canon5 (q : AspisV2.aspis_core.field.quintic.Quintic) :
    CanonF q ↔ SolmathFields.Correct.Canon5 q :=
  (canon5_iff_forall q).symm

theorem canonG_iff_refine_canonG (g : AspisV2.aspis_core.field.decic.Decic) :
    CanonG g ↔ V2.Refine.CanonG g :=
  ⟨fun ⟨h1, h2⟩ => ⟨(canonF_iff_canon5 g.lo).mp h1, (canonF_iff_canon5 g.hi).mp h2⟩,
   fun ⟨h1, h2⟩ => ⟨(canonF_iff_canon5 g.lo).mpr h1, (canonF_iff_canon5 g.hi).mpr h2⟩⟩

/-! ### Reducers (`fold_m31`, `red_u64`, `red1`) and `M31` -/

theorem fold_m31_ok (x : Std.U64) :
    ∃ y : Std.U64, AspisV2.aspis_core.field.quintic.fold_m31 x = Result.ok y ∧
      y.val = x.val % 2147483648 + x.val / 2147483648 ∧
      y.val ≤ 10737418238 := by
  unfold AspisV2.aspis_core.field.quintic.fold_m31
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hx := x.hBounds
  change x.val < 18446744073709551616 at hx
  have hand : (x &&& AspisV2.aspis_core.field.quintic.P_U64).val = x.val % 2147483648 := by
    rw [UScalar.val_and, p_u64_val]
    exact Nat.and_two_pow_sub_one_eq_mod x.val 31
  have hshr : (Std.U64.wrapping_shr x 31#u32).val = x.val / 2147483648 := by
    change (x.bv.ushiftRight (31 % 64)).toNat = _
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hval : (Std.U64.wrapping_add (x &&& AspisV2.aspis_core.field.quintic.P_U64)
      (Std.U64.wrapping_shr x 31#u32)).val = x.val % 2147483648 + x.val / 2147483648 := by
    rw [Std.U64.wrapping_add_val_eq, UScalar.size_def, hand, hshr]
    change (x.val % 2147483648 + x.val / 2147483648) % 18446744073709551616 = _
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨_, rfl, hval, by omega⟩

theorem rem_p_u64_ok (x : Std.U64) :
    ∃ r : Std.U64, (x % AspisV2Pin8.solmath_fields.quintic.P_U64) = Result.ok r ∧
      r.val = x.val % 2147483647 := by
  have hp : AspisV2Pin8.solmath_fields.quintic.P_U64.val = 2147483647 := by
    rw [p_u64_eq, p_u64_val]
  have hne : AspisV2Pin8.solmath_fields.quintic.P_U64.val ≠ 0 := by rw [hp]; decide
  have hspec := @UScalar.rem_spec .U64 x AspisV2Pin8.solmath_fields.quintic.P_U64 hne
  cases h : (x % AspisV2Pin8.solmath_fields.quintic.P_U64) with
  | ret r =>
    rw [h] at hspec
    exact ⟨r, rfl, by simpa [Aeneas.Std.WP.spec_ok, hp] using hspec⟩
  | vis e k => rw [h] at hspec; cases e; simp at hspec
  | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec

theorem fold_m31_foldpin_ok (x : Std.U64) :
    ∃ y : Std.U64, AspisV2Pin8.solmath_fields.quintic.fold_m31 x = Result.ok y ∧
      y.val = x.val % 2147483647 ∧ y.val < 2147483647 :=
  crate_fold_m31_ok x

theorem fold_m31_foldpin_le_old (x : Std.U64) :
    ∃ y9 y5 : Std.U64,
      AspisV2Pin8.solmath_fields.quintic.fold_m31 x = Result.ok y9 ∧
      AspisV2.aspis_core.field.quintic.fold_m31 x = Result.ok y5 ∧
      y9.val = x.val % 2147483647 ∧
      y9.val < 2147483647 ∧
      y5.val ≤ 10737418238 ∧
      y9.val ≤ y5.val ∧
      y9.val % 2147483647 = y5.val % 2147483647 := by
  obtain ⟨y9, h9, h9v, h9lt⟩ := fold_m31_foldpin_ok x
  obtain ⟨y5, h5, h5v, h5le⟩ := fold_m31_ok x
  have hmod : y5.val % 2147483647 = x.val % 2147483647 := by rw [h5v, mod_fold_eq]
  refine ⟨y9, y5, h9, h5, h9v, h9lt, h5le, ?_, ?_⟩
  · have := Nat.mod_le y5.val 2147483647; omega
  · omega

theorem fold_m31_eq_of_lt (x : Std.U64) (hx : x.val < 2147483647) :
    AspisV2Pin8.solmath_fields.quintic.fold_m31 x =
      AspisV2.aspis_core.field.quintic.fold_m31 x := by
  obtain ⟨y9, h9, h9v, _⟩ := fold_m31_foldpin_ok x
  obtain ⟨y5, h5, h5v, _⟩ := fold_m31_ok x
  rw [h9, h5]; congr 1; apply UScalar.val_eq_imp; omega

theorem eq_foldpin_M31_mul :
    AspisV2Pin8.aspis_core.field.M31.mul = AspisV2.aspis_core.field.M31.mul :=
  eq_vercrate_M31_mul

theorem eq_foldpin_M31_reduce_u64 :
    AspisV2Pin8.aspis_core.field.M31.reduce_u64 = AspisV2.aspis_core.field.M31.reduce_u64 :=
  eq_vercrate_M31_reduce_u64

theorem red_u64_pin9_ok (x : Std.U64) :
    ∃ y : Std.U32, AspisV2Pin8.solmath_fields.quintic.red_u64 x = Result.ok y ∧
      y.val = x.val % 2147483647 ∧ y.val < 2147483647 :=
  crate_red_u64_ok x

theorem eq_pin9_red_u64 :
    AspisV2Pin8.solmath_fields.quintic.red_u64 = AspisV2.aspis_core.field.quintic.red_u64 := by
  funext x
  obtain ⟨y9, h9, hv9, hlt9⟩ := crate_red_u64_ok x
  obtain ⟨y1, h1, hv1, hle1⟩ := fold_m31_ok x
  obtain ⟨y2, h2, hv2, hle2⟩ := fold_m31_ok y1
  have hmod1 : y1.val % 2147483647 = x.val % 2147483647 := by rw [hv1, mod_fold_eq]
  have hmod2 : y2.val % 2147483647 = x.val % 2147483647 := by rw [hv2, mod_fold_eq, hmod1]
  have hy2_lt : y2.val < 2 * 2147483647 := by omega
  unfold AspisV2.aspis_core.field.quintic.red_u64
  simp only [h1, h2, Aeneas.Std.bind_ok]
  rw [h9]
  split_ifs with hge <;> simp only [Aeneas.Std.bind_ok]
  · congr 1; apply UScalar.val_eq_imp
    have hge' : y2.val ≥ 2147483647 := by
      have : AspisV2.aspis_core.field.quintic.P_U64.val ≤ y2.val := hge; rw [p_u64_val] at this; exact this
    have hsub : (Std.U64.wrapping_sub y2 AspisV2.aspis_core.field.quintic.P_U64).val = y2.val - 2147483647 := by
      rw [u64_sub_val_of_le y2 _ (by rw [p_u64_val]; exact hge'), p_u64_val]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by rw [hsub]; change y2.val - 2147483647 < 2 ^ 32; omega),
      hsub, hv9]
    have : (y2.val - 2147483647) % 2147483647 = y2.val % 2147483647 := by
      conv_rhs => rw [show y2.val = (y2.val - 2147483647) + 2147483647 by omega, Nat.add_mod_right]
    omega
  · congr 1; apply UScalar.val_eq_imp
    have hlt2 : y2.val < 2147483647 := by
      have : ¬ (AspisV2.aspis_core.field.quintic.P_U64.val ≤ y2.val) := hge; rw [p_u64_val] at this; omega
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by change y2.val < 2 ^ 32; omega), hv9, ← hmod2]; omega

theorem red_u64_eq_of_mod (x y : Std.U64) (hmod : x.val % 2147483647 = y.val % 2147483647) :
    AspisV2Pin8.solmath_fields.quintic.red_u64 x =
      AspisV2.aspis_core.field.quintic.red_u64 y := by
  rw [← eq_pin9_red_u64]
  obtain ⟨rx, hx, hvx, _⟩ := red_u64_pin9_ok x
  obtain ⟨ry, hy, hvy, _⟩ := red_u64_pin9_ok y
  rw [hx, hy]; congr 1; apply UScalar.val_eq_imp; omega

theorem red1_pin9_ok (x : Std.U64) :
    ∃ y : Std.U32, AspisV2Pin8.solmath_fields.quintic.red1 x = Result.ok y ∧
      y.val = x.val % 2147483647 ∧ y.val < 2147483647 :=
  crate_red1_ok x

theorem red1_eq_of_lt (x : Std.U64) (hx : x.val < 2147483647 * 2147483648) :
    AspisV2Pin8.solmath_fields.quintic.red1 x = AspisV2.aspis_core.field.quintic.red1 x := by
  obtain ⟨y9, h9, hv9, _⟩ := red1_pin9_ok x
  obtain ⟨y5, h5, hv5, _⟩ := fold_m31_ok x
  have hmod : y5.val % 2147483647 = x.val % 2147483647 := by rw [hv5, mod_fold_eq]
  have hy5_lt : y5.val < 2 * 2147483647 := by omega
  unfold AspisV2.aspis_core.field.quintic.red1
  simp only [h5, Aeneas.Std.bind_ok]
  rw [h9]
  split_ifs with hge <;> simp only [Aeneas.Std.bind_ok]
  · congr 1; apply UScalar.val_eq_imp
    have hge' : y5.val ≥ 2147483647 := by
      have : AspisV2.aspis_core.field.quintic.P_U64.val ≤ y5.val := hge; rw [p_u64_val] at this; exact this
    have hsub : (Std.U64.wrapping_sub y5 AspisV2.aspis_core.field.quintic.P_U64).val = y5.val - 2147483647 := by
      rw [u64_sub_val_of_le y5 _ (by rw [p_u64_val]; exact hge'), p_u64_val]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by rw [hsub]; change y5.val - 2147483647 < 2 ^ 32; omega),
      hsub, hv9]
    have : (y5.val - 2147483647) % 2147483647 = y5.val % 2147483647 := by
      conv_rhs => rw [show y5.val = (y5.val - 2147483647) + 2147483647 by omega, Nat.add_mod_right]
    omega
  · congr 1; apply UScalar.val_eq_imp
    have hlt5 : y5.val < 2147483647 := by
      have : ¬ (AspisV2.aspis_core.field.quintic.P_U64.val ≤ y5.val) := hge; rw [p_u64_val] at this; omega
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by change y5.val < 2 ^ 32; omega), hv9, ← hmod]; omega

theorem red1_eq_of_mod_lt (x y : Std.U64) (hy : y.val < 2147483647 * 2147483648)
    (hmod : x.val % 2147483647 = y.val % 2147483647) :
    AspisV2Pin8.solmath_fields.quintic.red1 x = AspisV2.aspis_core.field.quintic.red1 y := by
  rw [← red1_eq_of_lt y hy]
  obtain ⟨rx, hx, hvx, _⟩ := red1_pin9_ok x
  obtain ⟨ry, hy', hvy, _⟩ := red1_pin9_ok y
  rw [hx, hy']; congr 1; apply UScalar.val_eq_imp; omega

/-! ### Crate-discharged `Quintic` and `Prepared` theorems -/

theorem Quintic_mul_eq_of_canon (self rhs : AspisV2.aspis_core.field.quintic.Quintic)
    (h1 : CanonF self) (h2 : CanonF rhs) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.mul self rhs = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.Quintic.mul self rhs = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Quintic_mul_eq_of_canon self rhs
    ((canonF_iff_canon5 self).mp h1) ((canonF_iff_canon5 rhs).mp h2)
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hc⟩

theorem Quintic_mul_add_eq_of_canon (self rhs add : AspisV2.aspis_core.field.quintic.Quintic)
    (h1 : CanonF self) (h2 : CanonF rhs) (h3 : CanonF add) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add self rhs add = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.Quintic.mul_add self rhs add = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Quintic_mul_add_eq_of_canon self rhs add
    ((canonF_iff_canon5 self).mp h1) ((canonF_iff_canon5 rhs).mp h2) ((canonF_iff_canon5 add).mp h3)
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hc⟩

theorem Quintic_square_eq_of_canon (self : AspisV2.aspis_core.field.quintic.Quintic)
    (h1 : CanonF self) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.square self = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.Quintic.square self = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Quintic_square_eq_of_canon self
    ((canonF_iff_canon5 self).mp h1)
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hc⟩

theorem Prepared_new_rel_canon (value : AspisV2.aspis_core.field.quintic.Quintic) (hv : CanonF value) :
    ∃ p9 p5,
      AspisV2Pin8.aspis_core.field.quintic.Prepared.new value = Result.ok p9 ∧
      AspisV2.aspis_core.field.quintic.Prepared.new value = Result.ok p5 ∧
      PreparedRel p9 p5 :=
  Prepared_new_rel value ((canonF_iff_canon5 value).mp hv)

theorem Prepared_mul_eq_of_rel_canon {p9 : AspisV2Pin8.aspis_core.field.quintic.Prepared}
    {p5 : AspisV2.aspis_core.field.quintic.Prepared} (hrel : PreparedRel p9 p5)
    (x : AspisV2.aspis_core.field.quintic.Quintic) (hx : CanonF x) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Prepared.mul p9 x = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.Prepared.mul p5 x = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hc⟩ := Prepared_mul_eq_of_rel hrel x ((canonF_iff_canon5 x).mp hx)
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hc⟩

theorem Prepared_mul_add_eq_of_rel_canon {p9 : AspisV2Pin8.aspis_core.field.quintic.Prepared}
    {p5 : AspisV2.aspis_core.field.quintic.Prepared} (hrel : PreparedRel p9 p5)
    (x add : AspisV2.aspis_core.field.quintic.Quintic) (hx : CanonF x) (ha : CanonF add) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add p9 x add = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.Prepared.mul_add p5 x add = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hc⟩ := Prepared_mul_add_eq_of_rel hrel x add
    ((canonF_iff_canon5 x).mp hx) ((canonF_iff_canon5 add).mp ha)
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hc⟩

end V2.NKRefine.Pin9VerifierArith
