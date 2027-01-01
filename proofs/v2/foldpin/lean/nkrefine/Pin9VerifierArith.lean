import AspisV2.Funs
import AspisV2Pin8.Funs

/-!
# FOLDPIN Verifier Modular-Reduction and Lazy-Reduction Refinement (`Pin9VerifierArith`)

Bridges the FOLDPIN verifier translation `AspisV2Pin8` (components A, B and verifier-only C)
back to the base folded implementation in `AspisV2`:

1. **Component C (`aspis_core.field.reduce_u64`)**:
   `eq_foldpin_field_reduce_u64` proves unconditional bare function equality (`funext x`) for
   every `x : U64`, transporting `M31.mul`, `M31.reduce_u64` and `CM31.mul` unconditionally.
2. **Component A (`fold_m31`, `red_u64`, `red1`)**:
   `fold_m31_foldpin_ok` establishes `y.val = x.val % P < P`, `fold_m31_foldpin_le_old`
   establishes `new ≤ old` and congruence modulo `P` for all `U64`, `eq_pin9_red_u64` and
   `red1_eq_of_lt` match V2-PIN-9, and `eq_pin9_frob_apply`, `eq_pin9_inv_f`,
   `eq_pin9_Prepared_new` and `eq_pin9_pack_base4` remain unconditional equalities.
3. **Component B (lazy reduction, no-overflow proofs and value-level specifications)**:
   - `mul_lazy_spec_of_le_p`: explicit no-overflow proofs for every `u64` multiplication and
     addition in `Quintic.mul_lazy` for limbs `≤ P` (`r0 ≤ P^2 + 6(P-1)`, `r1 ≤ 2P^2 + 7(P-1)`,
     `r2 ≤ 3P^2 + 7(P-1)`, `r3 ≤ 4P^2 + 7(P-1)`, `r4 ≤ P^2 + 2(P-1)`) and congruence with
     `AspisV2.Quintic.mul_raw`.
   - `mul_lazy_add_tight_margin`: proves the tightest margin `r3 + add ≤ 2^64 - 12 < 2^64`.
   - `Quintic_mul_eq_of_le_p`, `Quintic_mul_add_eq_of_le_p`, `Quintic_square_eq_of_le_p`,
     `Prepared_mul_eq_of_canon`, `Prepared_mul_add_eq_of_canon`: explicit no-overflow and exact
     equality with `AspisV2` plus canonical output guarantees (`CanonF`).
   - `mul_raw_rel_of_canon`, `Decic_{mul,mul_add,mul_f,mul_f_add,square}_eq_of_canon`,
     `DenseDotRel` and `ScalarDotRel` (with exact equality of `finish`).
-/

namespace V2.NKRefine.Pin9VerifierArith
open Aeneas Aeneas.Std
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ### Basic constants and arithmetic helpers -/

theorem p_u64_eq :
    AspisV2Pin8.aspis_core.field.quintic.P_U64 = AspisV2.aspis_core.field.quintic.P_U64 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.P_U64 AspisV2.aspis_core.field.quintic.P_U64; rfl

theorem p_u64_val : AspisV2.aspis_core.field.quintic.P_U64.val = 2147483647 := by
  unfold AspisV2.aspis_core.field.quintic.P_U64; rfl

private theorem p_u32_eq :
    AspisV2Pin8.aspis_core.field.quintic.P_U32 = AspisV2.aspis_core.field.quintic.P_U32 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.P_U32 AspisV2.aspis_core.field.quintic.P_U32; rfl

theorem p_u32_val : AspisV2.aspis_core.field.quintic.P_U32.val = 2147483647 := by
  unfold AspisV2.aspis_core.field.quintic.P_U32; rfl

private theorem field_P_eq :
    AspisV2Pin8.aspis_core.field.P = AspisV2.aspis_core.field.P := by
  unfold AspisV2Pin8.aspis_core.field.P AspisV2.aspis_core.field.P; rfl

private theorem field_P_val : AspisV2.aspis_core.field.P.val = 2147483647 := by
  unfold AspisV2.aspis_core.field.P; rfl

theorem quintic_add_eq :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.add =
      AspisV2.aspis_core.field.quintic.Quintic.add := by
  have hb : AspisV2Pin8.aspis_core.field.quintic.Quintic.add_loop.body =
      AspisV2.aspis_core.field.quintic.Quintic.add_loop.body := by
    unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add_loop.body
      AspisV2.aspis_core.field.quintic.Quintic.add_loop.body
    rw [p_u32_eq]
  have hl : AspisV2Pin8.aspis_core.field.quintic.Quintic.add_loop =
      AspisV2.aspis_core.field.quintic.Quintic.add_loop := by
    unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add_loop
      AspisV2.aspis_core.field.quintic.Quintic.add_loop
    rw [hb]
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add
    AspisV2.aspis_core.field.quintic.Quintic.add
  rw [hl]

private theorem bind_vis_eq {α β : Type} (e : RustEffect.Input)
    (k : RustEffect.Output e → Result α) (f g : α → Result β) :
    (Result.vis e k >>= f) = (Result.vis e k >>= g) := by
  cases e
  simp only [Bind.bind, Aeneas.Std.bind_vis]
  congr 1; funext r; exact PEmpty.elim r

private theorem bind_div_eq {α β : Type} (f g : α → Result β) :
    (Result.div >>= f) = (Result.div >>= g) := by
  simp only [Bind.bind, Aeneas.Std.bind_div]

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

private theorem u64_sub_p_val (v : Std.U64) (h : v.val ≥ 2147483647) :
    (Std.U64.wrapping_sub v AspisV2.aspis_core.field.quintic.P_U64).val = v.val - 2147483647 := by
  rw [u64_sub_val_of_le v _ (by rw [p_u64_val]; exact h), p_u64_val]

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

/-- Canonical quintic element: every limb is strictly below `p = 2^31 - 1`. -/
def CanonF (q : AspisV2.aspis_core.field.quintic.Quintic) : Prop :=
  ∀ i < 5, (q.val[i]?.getD 0#u32).val < 2147483647

/-- Relaxed bound: every limb is at most `p = 2^31 - 1`. -/
def LePF (q : AspisV2.aspis_core.field.quintic.Quintic) : Prop :=
  ∀ i < 5, (q.val[i]?.getD 0#u32).val ≤ 2147483647

theorem CanonF.lePF {q : AspisV2.aspis_core.field.quintic.Quintic} (hq : CanonF q) : LePF q :=
  fun i hi => Nat.le_of_lt (hq i hi)

/-- Canonical decic element: both `lo` and `hi` quintic halves are canonical. -/
def CanonG (g : AspisV2.aspis_core.field.decic.Decic) : Prop :=
  CanonF g.lo ∧ CanonF g.hi

/-- Canonical `Prepared` multiplier: `value` limbs and all eight precomputed scalars are `< p`. -/
def CanonPrep (p : AspisV2.aspis_core.field.quintic.Prepared) : Prop :=
  CanonF p.value ∧
  p.m1.val < 2147483647 ∧ p.m2.val < 2147483647 ∧ p.m3.val < 2147483647 ∧ p.m4.val < 2147483647 ∧
  p.s0.val < 2147483647 ∧ p.s1.val < 2147483647 ∧ p.s2.val < 2147483647 ∧ p.s3.val < 2147483647

/-! ### Component A and C: `fold_m31`, `red_u64`, `red1`, and `field.reduce_u64` -/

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
    change x.val &&& (2 ^ 31 - 1) = x.val % 2 ^ 31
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
    ∃ r : Std.U64, (x % AspisV2Pin8.aspis_core.field.quintic.P_U64) = Result.ok r ∧
      r.val = x.val % 2147483647 := by
  have hp : AspisV2Pin8.aspis_core.field.quintic.P_U64.val = 2147483647 := by
    rw [p_u64_eq, p_u64_val]
  have hne : AspisV2Pin8.aspis_core.field.quintic.P_U64.val ≠ 0 := by rw [hp]; decide
  have hspec := @UScalar.rem_spec .U64 x AspisV2Pin8.aspis_core.field.quintic.P_U64 hne
  have hspec' : ∃ r, (x % AspisV2Pin8.aspis_core.field.quintic.P_U64) = Result.ok r ∧
      r.val = x.val % AspisV2Pin8.aspis_core.field.quintic.P_U64.val := by
    cases h : (x % AspisV2Pin8.aspis_core.field.quintic.P_U64) with
    | ret r => rw [h] at hspec; exact ⟨r, rfl, by simpa [Aeneas.Std.WP.spec_ok] using hspec⟩
    | vis e k => rw [h] at hspec; cases e; simp at hspec
    | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec
  obtain ⟨r, hr, hval⟩ := hspec'
  exact ⟨r, hr, by rw [hval, hp]⟩

/-- Component A: `fold_m31` in FOLDPIN returns `x % P < P`. -/
theorem fold_m31_foldpin_ok (x : Std.U64) :
    ∃ y : Std.U64, AspisV2Pin8.aspis_core.field.quintic.fold_m31 x = Result.ok y ∧
      y.val = x.val % 2147483647 ∧ y.val < 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.fold_m31
  obtain ⟨r, hr, hr_val⟩ := rem_p_u64_ok x
  exact ⟨r, hr, hr_val, by omega⟩

/-- Component A: FOLDPIN `fold_m31` is congruent modulo `P` to and at most the folded `AspisV2.fold_m31`. -/
theorem fold_m31_foldpin_le_old (x : Std.U64) :
    ∃ y9 y5 : Std.U64,
      AspisV2Pin8.aspis_core.field.quintic.fold_m31 x = Result.ok y9 ∧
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

/-- Component A: on inputs `< P`, FOLDPIN `fold_m31` equals `AspisV2.fold_m31`. -/
theorem fold_m31_eq_of_lt (x : Std.U64) (hx : x.val < 2147483647) :
    AspisV2Pin8.aspis_core.field.quintic.fold_m31 x =
      AspisV2.aspis_core.field.quintic.fold_m31 x := by
  obtain ⟨y9, h9, h9v, _⟩ := fold_m31_foldpin_ok x
  obtain ⟨y5, h5, h5v, _⟩ := fold_m31_ok x
  rw [h9, h5]; congr 1; apply UScalar.val_eq_imp; omega

/-- Component C: unconditional bare function equality for `aspis_core.field.reduce_u64` (`(x % P) as u32`). -/
theorem eq_foldpin_field_reduce_u64 :
    AspisV2Pin8.aspis_core.field.reduce_u64 = AspisV2.aspis_core.field.reduce_u64 := by
  funext x
  unfold AspisV2Pin8.aspis_core.field.reduce_u64 AspisV2.aspis_core.field.reduce_u64
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hp64_eq : UScalar.cast .U64 AspisV2Pin8.aspis_core.field.P = AspisV2Pin8.aspis_core.field.quintic.P_U64 := by
    apply UScalar.val_eq_imp
    rw [U32.cast_U64_val_eq, field_P_eq, field_P_val, p_u64_eq, p_u64_val]
  have hp64_eq5 : UScalar.cast .U64 AspisV2.aspis_core.field.P = AspisV2.aspis_core.field.quintic.P_U64 := by
    apply UScalar.val_eq_imp
    rw [U32.cast_U64_val_eq, field_P_val, p_u64_val]
  rw [hp64_eq, hp64_eq5]
  obtain ⟨r, hr, hr_val⟩ := rem_p_u64_ok x
  rw [hr]; simp only [Aeneas.Std.bind_ok]
  have hfold : ∀ u : Std.U64,
      (Std.U64.wrapping_add (u &&& AspisV2.aspis_core.field.quintic.P_U64)
        (Std.U64.wrapping_shr u 31#u32)).val = u.val % 2147483648 + u.val / 2147483648 ∧
      (Std.U64.wrapping_add (u &&& AspisV2.aspis_core.field.quintic.P_U64)
        (Std.U64.wrapping_shr u 31#u32)).val ≤ 10737418238 := by
    intro u
    obtain ⟨y, hy, hyv, hyle⟩ := fold_m31_ok u
    unfold AspisV2.aspis_core.field.quintic.fold_m31 at hy
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq] at hy
    subst hy; exact ⟨hyv, hyle⟩
  set x1 := Std.U64.wrapping_add (x &&& AspisV2.aspis_core.field.quintic.P_U64) (Std.U64.wrapping_shr x 31#u32)
  set x2 := Std.U64.wrapping_add (x1 &&& AspisV2.aspis_core.field.quintic.P_U64) (Std.U64.wrapping_shr x1 31#u32)
  have hx1_val : x1.val = x.val % 2147483648 + x.val / 2147483648 := (hfold x).1
  have hx1_le : x1.val ≤ 10737418238 := (hfold x).2
  have hx2_val : x2.val = x1.val % 2147483648 + x1.val / 2147483648 := (hfold x1).1
  have hx2_lt : x2.val < 2 * 2147483647 := by omega
  have hx2_mod : x2.val % 2147483647 = x.val % 2147483647 := by
    rw [hx2_val, mod_fold_eq, hx1_val, mod_fold_eq]
  have hx3_val : (UScalar.cast .U32 x2).val = x2.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change x2.val < 4294967296; omega)
  have hr32_val : (UScalar.cast .U32 r).val = r.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)
  split_ifs with hge
  · congr 1; apply UScalar.val_eq_imp
    have hge_val : 2147483647 ≤ x2.val := by
      have : AspisV2.aspis_core.field.P.val ≤ (UScalar.cast .U32 x2).val := hge
      rw [field_P_val, hx3_val] at this; exact this
    rw [hr32_val, Std.U32.wrapping_sub_val_eq, UScalar.size_def, hx3_val, field_P_val]
    change r.val = (x2.val + (4294967296 - 2147483647)) % 4294967296
    omega
  · congr 1; apply UScalar.val_eq_imp
    have hlt_val : x2.val < 2147483647 := by
      have : (UScalar.cast .U32 x2).val < AspisV2.aspis_core.field.P.val := lt_of_not_ge hge
      rw [field_P_val, hx3_val] at this; exact this
    rw [hr32_val, hx3_val]; omega

/-- Component C corollary: unconditional equality for `M31.mul`. -/
theorem eq_foldpin_M31_mul :
    AspisV2Pin8.aspis_core.field.M31.mul = AspisV2.aspis_core.field.M31.mul := by
  unfold AspisV2Pin8.aspis_core.field.M31.mul AspisV2.aspis_core.field.M31.mul
  rw [eq_foldpin_field_reduce_u64]

/-- Component C corollary: unconditional equality for `M31.reduce_u64`. -/
theorem eq_foldpin_M31_reduce_u64 :
    AspisV2Pin8.aspis_core.field.M31.reduce_u64 = AspisV2.aspis_core.field.M31.reduce_u64 := by
  unfold AspisV2Pin8.aspis_core.field.M31.reduce_u64 AspisV2.aspis_core.field.M31.reduce_u64
  rw [eq_foldpin_field_reduce_u64]

/-- Component C corollary: unconditional equality for `CM31.mul`. -/
theorem eq_foldpin_CM31_mul :
    AspisV2Pin8.aspis_core.field.CM31.mul = AspisV2.aspis_core.field.CM31.mul := by
  have hsub : AspisV2Pin8.aspis_core.field.M31.sub = AspisV2.aspis_core.field.M31.sub := by
    unfold AspisV2Pin8.aspis_core.field.M31.sub AspisV2.aspis_core.field.M31.sub; rw [field_P_eq]
  unfold AspisV2Pin8.aspis_core.field.CM31.mul AspisV2.aspis_core.field.CM31.mul
  rw [eq_foldpin_M31_mul, eq_foldpin_M31_reduce_u64, hsub]

/-- Unconditional bare function equality for `quintic.red_u64` (`(x % P_U64) as u32`). -/
theorem eq_pin9_red_u64 :
    AspisV2Pin8.aspis_core.field.quintic.red_u64 = AspisV2.aspis_core.field.quintic.red_u64 := by
  funext x
  unfold AspisV2Pin8.aspis_core.field.quintic.red_u64 AspisV2.aspis_core.field.quintic.red_u64
  obtain ⟨r, hr, hr_val⟩ := rem_p_u64_ok x
  obtain ⟨f1, hf1, hf1_val, hf1_le⟩ := fold_m31_ok x
  obtain ⟨f2, hf2, hf2_val, _⟩ := fold_m31_ok f1
  rw [hr, hf1]; simp only [Aeneas.Std.bind_ok]; rw [hf2]; simp only [Aeneas.Std.bind_ok]
  have hf2_le : f2.val < 2 * 2147483647 := by omega
  have hf2_mod : f2.val % 2147483647 = x.val % 2147483647 := by
    rw [hf2_val, mod_fold_eq, hf1_val, mod_fold_eq]
  split_ifs with hge
  · simp only [Aeneas.Std.bind_ok]; congr 1; apply UScalar.val_eq_imp
    have hge_val : f2.val ≥ 2147483647 := p_u64_val ▸ (show AspisV2.aspis_core.field.quintic.P_U64.val ≤ f2.val from hge)
    have hsub := u64_sub_p_val f2 hge_val
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change _ < 4294967296; omega)]
    omega
  · simp only [Aeneas.Std.bind_ok]; congr 1; apply UScalar.val_eq_imp
    have hlt_val : f2.val < 2147483647 := by rw [← p_u64_val]; exact lt_of_not_ge hge
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change f2.val < 4294967296; omega)]
    omega

/-- `red_u64` always succeeds and returns `x % P < P`. -/
theorem red_u64_pin9_ok (x : Std.U64) :
    ∃ z : Std.U32, AspisV2Pin8.aspis_core.field.quintic.red_u64 x = Result.ok z ∧
      z.val = x.val % 2147483647 ∧ z.val < 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.red_u64
  obtain ⟨r, hr, hr_val⟩ := rem_p_u64_ok x
  rw [hr]; simp only [Aeneas.Std.bind_ok]
  refine ⟨UScalar.cast .U32 r, rfl, ?_, ?_⟩
  · rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]; exact hr_val
  · rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]; omega

theorem red_u64_eq_of_mod (x y : Std.U64) (hmod : x.val % 2147483647 = y.val % 2147483647) :
    AspisV2Pin8.aspis_core.field.quintic.red_u64 x =
      AspisV2.aspis_core.field.quintic.red_u64 y := by
  rw [← eq_pin9_red_u64]
  obtain ⟨zx, hzx, vzx, _⟩ := red_u64_pin9_ok x
  obtain ⟨zy, hzy, vzy, _⟩ := red_u64_pin9_ok y
  rw [hzx, hzy]; congr 1; apply UScalar.val_eq_imp; omega

/-- `red1` always succeeds and returns `x % P < P`. -/
theorem red1_pin9_ok (x : Std.U64) :
    ∃ z : Std.U32, AspisV2Pin8.aspis_core.field.quintic.red1 x = Result.ok z ∧
      z.val = x.val % 2147483647 ∧ z.val < 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.red1
  obtain ⟨r, hr, hr_val⟩ := rem_p_u64_ok x
  rw [hr]; simp only [Aeneas.Std.bind_ok]
  refine ⟨UScalar.cast .U32 r, rfl, ?_, ?_⟩
  · rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]; exact hr_val
  · rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]; omega

/-- Exact equality of `red1` and `AspisV2.red1` on every `x < P * 2^31`. -/
theorem red1_eq_of_lt (x : Std.U64) (hx : x.val < 2147483647 * 2147483648) :
    AspisV2Pin8.aspis_core.field.quintic.red1 x = AspisV2.aspis_core.field.quintic.red1 x := by
  unfold AspisV2Pin8.aspis_core.field.quintic.red1 AspisV2.aspis_core.field.quintic.red1
  obtain ⟨r, hr, hr_val⟩ := rem_p_u64_ok x
  obtain ⟨f1, hf1, hf1_val, _⟩ := fold_m31_ok x
  rw [hr, hf1]; simp only [Aeneas.Std.bind_ok]
  have hf1_lt : f1.val < 2 * 2147483647 := by omega
  have hf1_mod : f1.val % 2147483647 = x.val % 2147483647 := by rw [hf1_val, mod_fold_eq]
  split_ifs with hge
  · simp only [Aeneas.Std.bind_ok]; congr 1; apply UScalar.val_eq_imp
    have hge_val : f1.val ≥ 2147483647 := p_u64_val ▸ (show AspisV2.aspis_core.field.quintic.P_U64.val ≤ f1.val from hge)
    have hsub := u64_sub_p_val f1 hge_val
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change _ < 4294967296; omega)]
    omega
  · simp only [Aeneas.Std.bind_ok]; congr 1; apply UScalar.val_eq_imp
    have hlt_val : f1.val < 2147483647 := by rw [← p_u64_val]; exact lt_of_not_ge hge
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change f1.val < 4294967296; omega)]
    omega

/-- Equality of `AspisV2Pin8.red1 x` and `AspisV2.red1 y` whenever `x ≡ y (mod P)` and `y < P * 2^31`. -/
theorem red1_eq_of_mod_lt (x y : Std.U64) (hy : y.val < 2147483647 * 2147483648)
    (hmod : x.val % 2147483647 = y.val % 2147483647) :
    AspisV2Pin8.aspis_core.field.quintic.red1 x = AspisV2.aspis_core.field.quintic.red1 y := by
  rw [← red1_eq_of_lt y hy]
  obtain ⟨zx, hzx, vzx, _⟩ := red1_pin9_ok x
  obtain ⟨zy, hzy, vzy, _⟩ := red1_pin9_ok y
  rw [hzx, hzy]; congr 1; apply UScalar.val_eq_imp; omega

/-! ### `Quintic.mul_raw` (old bound + Component A relation on canonical inputs) -/

/-- Every limb returned by `AspisV2.Quintic.mul_raw` is unconditionally at most `8 * 10737418238`. -/
theorem mul_raw_bound (self rhs : AspisV2.aspis_core.field.quintic.Quintic) :
    ∃ r0 r1 r2 r3 r4 : Std.U64,
      AspisV2.aspis_core.field.quintic.Quintic.mul_raw self rhs =
        Result.ok (Array.make 5#usize [r0, r1, r2, r3, r4]) ∧
      r0.val ≤ 85899345904 ∧ r1.val ≤ 85899345904 ∧ r2.val ≤ 85899345904 ∧
      r3.val ≤ 85899345904 ∧ r4.val ≤ 85899345904 := by
  unfold AspisV2.aspis_core.field.quintic.Quintic.mul_raw
  obtain ⟨a0, ha0, _⟩ := arr5_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr5_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr5_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr5_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr5_idx_ok self 4#usize (by decide)
  obtain ⟨b0, hb0, _⟩ := arr5_idx_ok rhs 0#usize (by decide)
  obtain ⟨b1, hb1, _⟩ := arr5_idx_ok rhs 1#usize (by decide)
  obtain ⟨b2, hb2, _⟩ := arr5_idx_ok rhs 2#usize (by decide)
  obtain ⟨b3, hb3, _⟩ := arr5_idx_ok rhs 3#usize (by decide)
  obtain ⟨b4, hb4, _⟩ := arr5_idx_ok rhs 4#usize (by decide)
  simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨c5, hc5, _, hc5_le⟩ := fold_m31_ok _
  rw [hc5]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c6, hc6, _, hc6_le⟩ := fold_m31_ok _
  rw [hc6]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c7, hc7, _, hc7_le⟩ := fold_m31_ok _
  rw [hc7]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c8, hc8, _, hc8_le⟩ := fold_m31_ok _
  rw [hc8]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f0, hf0, _, hf0_le⟩ := fold_m31_ok _
  rw [hf0]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f1, hf1, _, hf1_le⟩ := fold_m31_ok _
  rw [hf1]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f2, hf2, _, hf2_le⟩ := fold_m31_ok _
  rw [hf2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f3, hf3, _, hf3_le⟩ := fold_m31_ok _
  rw [hf3]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f4a, hf4a, _, _⟩ := fold_m31_ok _
  rw [hf4a]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f4, hf4, _, hf4_le⟩ := fold_m31_ok _
  rw [hf4]; simp only [Aeneas.Std.bind_ok]
  refine ⟨_, _, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u64_add_val_of_lt, u64_mul_val_of_lt]
    · change f0.val + 6 * c5.val ≤ _; omega
    · change 6 * c5.val < _; omega
    · rw [u64_mul_val_of_lt]; change f0.val + 6 * c5.val < _; omega; change 6 * c5.val < _; omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, u64_mul_val_of_lt]
    · change f1.val + c5.val + 6 * c6.val ≤ _; omega
    · change 6 * c6.val < _; omega
    · omega
    · rw [u64_add_val_of_lt, u64_mul_val_of_lt]
      · change f1.val + c5.val + 6 * c6.val < _; omega
      · change 6 * c6.val < _; omega
      · omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, u64_mul_val_of_lt]
    · change f2.val + c6.val + 6 * c7.val ≤ _; omega
    · change 6 * c7.val < _; omega
    · omega
    · rw [u64_add_val_of_lt, u64_mul_val_of_lt]
      · change f2.val + c6.val + 6 * c7.val < _; omega
      · change 6 * c7.val < _; omega
      · omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, u64_mul_val_of_lt]
    · change f3.val + c7.val + 6 * c8.val ≤ _; omega
    · change 6 * c8.val < _; omega
    · omega
    · rw [u64_add_val_of_lt, u64_mul_val_of_lt]
      · change f3.val + c7.val + 6 * c8.val < _; omega
      · change 6 * c8.val < _; omega
      · omega
  · rw [u64_add_val_of_lt] <;> omega

theorem u64_mul_cast_le_p (a b : Std.U32) (ha : a.val ≤ 2147483647) (hb : b.val ≤ 2147483647) :
    (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val * b.val ∧
    a.val * b.val ≤ 4611686014132420609 := by
  have hprod : a.val * b.val ≤ 4611686014132420609 := Nat.mul_le_mul ha hb
  refine ⟨?_, hprod⟩
  rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega

/-- Component A: for limbs `≤ P`, FOLDPIN `Quintic.mul_raw` (which uses `% P_U64` folds)
succeeds with limbs `≤ 8 * (P - 1)` and agrees modulo `P` with `AspisV2.Quintic.mul_raw`. -/
theorem mul_raw_rel_of_le_p (self rhs : AspisV2.aspis_core.field.quintic.Quintic)
    (hs : LePF self) (hr : LePF rhs) :
    ∃ r0 r1 r2 r3 r4 o0 o1 o2 o3 o4 : Std.U64,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_raw self rhs =
        Result.ok (Array.make 5#usize [r0, r1, r2, r3, r4]) ∧
      AspisV2.aspis_core.field.quintic.Quintic.mul_raw self rhs =
        Result.ok (Array.make 5#usize [o0, o1, o2, o3, o4]) ∧
      r0.val ≤ 17179869168 ∧ r1.val ≤ 17179869168 ∧ r2.val ≤ 17179869168 ∧
      r3.val ≤ 17179869168 ∧ r4.val ≤ 17179869168 ∧
      o0.val ≤ 85899345904 ∧ o1.val ≤ 85899345904 ∧ o2.val ≤ 85899345904 ∧
      o3.val ≤ 85899345904 ∧ o4.val ≤ 85899345904 ∧
      r0.val % 2147483647 = o0.val % 2147483647 ∧
      r1.val % 2147483647 = o1.val % 2147483647 ∧
      r2.val % 2147483647 = o2.val % 2147483647 ∧
      r3.val % 2147483647 = o3.val % 2147483647 ∧
      r4.val % 2147483647 = o4.val % 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_raw
    AspisV2.aspis_core.field.quintic.Quintic.mul_raw
  obtain ⟨a0, ha0, ga0⟩ := arr5_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, ga1⟩ := arr5_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, ga2⟩ := arr5_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, ga3⟩ := arr5_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, ga4⟩ := arr5_idx_ok self 4#usize (by decide)
  obtain ⟨b0, hb0, gb0⟩ := arr5_idx_ok rhs 0#usize (by decide)
  obtain ⟨b1, hb1, gb1⟩ := arr5_idx_ok rhs 1#usize (by decide)
  obtain ⟨b2, hb2, gb2⟩ := arr5_idx_ok rhs 2#usize (by decide)
  obtain ⟨b3, hb3, gb3⟩ := arr5_idx_ok rhs 3#usize (by decide)
  obtain ⟨b4, hb4, gb4⟩ := arr5_idx_ok rhs 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at ga0 ga1 ga2 ga3 ga4 gb0 gb1 gb2 gb3 gb4
  have la4 : a4.val ≤ 2147483647 := by have := hs 4 (by decide); rw [ga4] at this; exact this
  have lb0 : b0.val ≤ 2147483647 := by have := hr 0 (by decide); rw [gb0] at this; exact this
  simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨c5n, c5o, hc5n, hc5o, _, c5n_lt, c5o_le, _, c5_mod⟩ := fold_m31_foldpin_le_old _
  rw [hc5n, hc5o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c6n, c6o, hc6n, hc6o, _, c6n_lt, c6o_le, _, c6_mod⟩ := fold_m31_foldpin_le_old _
  rw [hc6n, hc6o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c7n, c7o, hc7n, hc7o, _, c7n_lt, c7o_le, _, c7_mod⟩ := fold_m31_foldpin_le_old _
  rw [hc7n, hc7o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c8n, c8o, hc8n, hc8o, _, c8n_lt, c8o_le, _, c8_mod⟩ := fold_m31_foldpin_le_old _
  rw [hc8n, hc8o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f0n, f0o, hf0n, hf0o, _, f0n_lt, f0o_le, _, f0_mod⟩ := fold_m31_foldpin_le_old _
  rw [hf0n, hf0o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f1n, f1o, hf1n, hf1o, _, f1n_lt, f1o_le, _, f1_mod⟩ := fold_m31_foldpin_le_old _
  rw [hf1n, hf1o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f2n, f2o, hf2n, hf2o, _, f2n_lt, f2o_le, _, f2_mod⟩ := fold_m31_foldpin_le_old _
  rw [hf2n, hf2o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f3n, f3o, hf3n, hf3o, _, f3n_lt, f3o_le, _, f3_mod⟩ := fold_m31_foldpin_le_old _
  rw [hf3n, hf3o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f4an, f4ao, hf4an, hf4ao, _, f4an_lt, f4ao_le, _, f4a_mod⟩ := fold_m31_foldpin_le_old _
  rw [hf4an, hf4ao]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨hp40, hp40_le⟩ := u64_mul_cast_le_p a4 b0 la4 lb0
  set p40 := Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 b0)
  have hf4n_add : (Std.U64.wrapping_add f4an p40).val = f4an.val + p40.val :=
    u64_add_val_of_lt f4an p40 (by omega)
  have hf4o_add : (Std.U64.wrapping_add f4ao p40).val = f4ao.val + p40.val :=
    u64_add_val_of_lt f4ao p40 (by omega)
  obtain ⟨f4n, hf4n, f4nv, f4n_lt⟩ := fold_m31_foldpin_ok (Std.U64.wrapping_add f4an p40)
  obtain ⟨f4o, hf4o, f4ov, f4o_le⟩ := fold_m31_ok (Std.U64.wrapping_add f4ao p40)
  rw [hf4n, hf4o]; simp only [Aeneas.Std.bind_ok]
  have f4_mod : f4n.val % 2147483647 = f4o.val % 2147483647 := by
    rw [f4nv, f4ov, mod_fold_eq, hf4n_add, hf4o_add, Nat.mod_mod]
    exact add_mod_congr f4a_mod rfl
  have h6 : ∀ u : Std.U64, u.val ≤ 10737418238 → (Std.U64.wrapping_mul 6#u64 u).val = 6 * u.val := by
    intro u hu; rw [u64_mul_val_of_lt]; rfl; change 6 * u.val < _; omega
  refine ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u64_add_val_of_lt, h6 c5n (by omega)]; omega; rw [h6 c5n (by omega)]; omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c6n (by omega)]; omega; omega; rw [u64_add_val_of_lt, h6 c6n (by omega)] <;> omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c7n (by omega)]; omega; omega; rw [u64_add_val_of_lt, h6 c7n (by omega)] <;> omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c8n (by omega)]; omega; omega; rw [u64_add_val_of_lt, h6 c8n (by omega)] <;> omega
  · rw [u64_add_val_of_lt] <;> omega
  · rw [u64_add_val_of_lt, h6 c5o c5o_le]; omega; rw [h6 c5o c5o_le]; omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c6o c6o_le]; omega; omega; rw [u64_add_val_of_lt, h6 c6o c6o_le] <;> omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c7o c7o_le]; omega; omega; rw [u64_add_val_of_lt, h6 c7o c7o_le] <;> omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c8o c8o_le]; omega; omega; rw [u64_add_val_of_lt, h6 c8o c8o_le] <;> omega
  · rw [u64_add_val_of_lt] <;> omega
  · rw [u64_add_val_of_lt, h6 c5n (by omega), u64_add_val_of_lt, h6 c5o c5o_le]
    · exact add_mod_congr f0_mod (mul_mod_congr rfl c5_mod)
    · rw [h6 c5o c5o_le]; omega
    · rw [h6 c5n (by omega)]; omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c6n (by omega), u64_add_val_of_lt, u64_add_val_of_lt, h6 c6o c6o_le]
    · exact add_mod_congr (add_mod_congr f1_mod c5_mod) (mul_mod_congr rfl c6_mod)
    · omega
    · rw [u64_add_val_of_lt, h6 c6o c6o_le] <;> omega
    · omega
    · rw [u64_add_val_of_lt, h6 c6n (by omega)] <;> omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c7n (by omega), u64_add_val_of_lt, u64_add_val_of_lt, h6 c7o c7o_le]
    · exact add_mod_congr (add_mod_congr f2_mod c6_mod) (mul_mod_congr rfl c7_mod)
    · omega
    · rw [u64_add_val_of_lt, h6 c7o c7o_le] <;> omega
    · omega
    · rw [u64_add_val_of_lt, h6 c7n (by omega)] <;> omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c8n (by omega), u64_add_val_of_lt, u64_add_val_of_lt, h6 c8o c8o_le]
    · exact add_mod_congr (add_mod_congr f3_mod c7_mod) (mul_mod_congr rfl c8_mod)
    · omega
    · rw [u64_add_val_of_lt, h6 c8o c8o_le] <;> omega
    · omega
    · rw [u64_add_val_of_lt, h6 c8n (by omega)] <;> omega
  · rw [u64_add_val_of_lt, u64_add_val_of_lt]
    · exact add_mod_congr f4_mod c8_mod
    · omega
    · omega

/-! ### Component B: explicit no-overflow proofs for `Quintic.mul_lazy`, `mul`, `mul_add`, `square` -/

/-- Tightest margin of FOLDPIN component B: even for limbs `≤ P` and canonical addend `< P`,
`r3 + add ≤ 4P^2 + 8P - 8 = 2^64 - 12 < 2^64`. -/
theorem mul_lazy_add_tight_margin (r3 : Std.U64) (d : Std.U32)
    (hr3 : r3.val ≤ 4 * 4611686014132420609 + 7 * 2147483646)
    (hd : d.val < 2147483647) :
    r3.val + d.val ≤ 18446744073709551604 ∧
    18446744073709551604 + 12 = 2 ^ 64 ∧
    (Std.U64.wrapping_add r3 (UScalar.cast .U64 d)).val = r3.val + d.val := by
  refine ⟨by omega, by decide, ?_⟩
  rw [u64_add_val_of_lt, U32.cast_U64_val_eq]
  rw [U32.cast_U64_val_eq]; omega

/-- Component B: explicit no-overflow bounds and congruence with `AspisV2.Quintic.mul_raw`
for `Quintic.mul_lazy` on all inputs with limbs `≤ P`. -/
theorem mul_lazy_spec_of_le_p (self rhs : AspisV2.aspis_core.field.quintic.Quintic)
    (hs : LePF self) (hr : LePF rhs) :
    ∃ r0 r1 r2 r3 r4 o0 o1 o2 o3 o4 : Std.U64,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_lazy self rhs =
        Result.ok (Array.make 5#usize [r0, r1, r2, r3, r4]) ∧
      AspisV2.aspis_core.field.quintic.Quintic.mul_raw self rhs =
        Result.ok (Array.make 5#usize [o0, o1, o2, o3, o4]) ∧
      r0.val ≤ 4611686014132420609 + 6 * 2147483646 ∧
      r1.val ≤ 2 * 4611686014132420609 + 7 * 2147483646 ∧
      r2.val ≤ 3 * 4611686014132420609 + 7 * 2147483646 ∧
      r3.val ≤ 4 * 4611686014132420609 + 7 * 2147483646 ∧
      r4.val ≤ 4611686014132420609 + 2 * 2147483646 ∧
      o0.val ≤ 85899345904 ∧ o1.val ≤ 85899345904 ∧ o2.val ≤ 85899345904 ∧
      o3.val ≤ 85899345904 ∧ o4.val ≤ 85899345904 ∧
      r0.val % 2147483647 = o0.val % 2147483647 ∧
      r1.val % 2147483647 = o1.val % 2147483647 ∧
      r2.val % 2147483647 = o2.val % 2147483647 ∧
      r3.val % 2147483647 = o3.val % 2147483647 ∧
      r4.val % 2147483647 = o4.val % 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_lazy
    AspisV2.aspis_core.field.quintic.Quintic.mul_raw
  obtain ⟨a0, ha0, ga0⟩ := arr5_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, ga1⟩ := arr5_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, ga2⟩ := arr5_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, ga3⟩ := arr5_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, ga4⟩ := arr5_idx_ok self 4#usize (by decide)
  obtain ⟨b0, hb0, gb0⟩ := arr5_idx_ok rhs 0#usize (by decide)
  obtain ⟨b1, hb1, gb1⟩ := arr5_idx_ok rhs 1#usize (by decide)
  obtain ⟨b2, hb2, gb2⟩ := arr5_idx_ok rhs 2#usize (by decide)
  obtain ⟨b3, hb3, gb3⟩ := arr5_idx_ok rhs 3#usize (by decide)
  obtain ⟨b4, hb4, gb4⟩ := arr5_idx_ok rhs 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at ga0 ga1 ga2 ga3 ga4 gb0 gb1 gb2 gb3 gb4
  have la0 : a0.val ≤ 2147483647 := by have := hs 0 (by decide); rw [ga0] at this; exact this
  have la1 : a1.val ≤ 2147483647 := by have := hs 1 (by decide); rw [ga1] at this; exact this
  have la2 : a2.val ≤ 2147483647 := by have := hs 2 (by decide); rw [ga2] at this; exact this
  have la3 : a3.val ≤ 2147483647 := by have := hs 3 (by decide); rw [ga3] at this; exact this
  have la4 : a4.val ≤ 2147483647 := by have := hs 4 (by decide); rw [ga4] at this; exact this
  have lb0 : b0.val ≤ 2147483647 := by have := hr 0 (by decide); rw [gb0] at this; exact this
  have lb1 : b1.val ≤ 2147483647 := by have := hr 1 (by decide); rw [gb1] at this; exact this
  have lb2 : b2.val ≤ 2147483647 := by have := hr 2 (by decide); rw [gb2] at this; exact this
  have lb3 : b3.val ≤ 2147483647 := by have := hr 3 (by decide); rw [gb3] at this; exact this
  have lb4 : b4.val ≤ 2147483647 := by have := hr 4 (by decide); rw [gb4] at this; exact this
  simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  -- Bound every limb product (a_i * b_j ≤ P^2 = 4611686014132420609)
  have h00 := u64_mul_cast_le_p a0 b0 la0 lb0
  have h01 := u64_mul_cast_le_p a0 b1 la0 lb1
  have h10 := u64_mul_cast_le_p a1 b0 la1 lb0
  have h02 := u64_mul_cast_le_p a0 b2 la0 lb2
  have h11 := u64_mul_cast_le_p a1 b1 la1 lb1
  have h20 := u64_mul_cast_le_p a2 b0 la2 lb0
  have h03 := u64_mul_cast_le_p a0 b3 la0 lb3
  have h12 := u64_mul_cast_le_p a1 b2 la1 lb2
  have h21 := u64_mul_cast_le_p a2 b1 la2 lb1
  have h30 := u64_mul_cast_le_p a3 b0 la3 lb0
  have h04 := u64_mul_cast_le_p a0 b4 la0 lb4
  have h13 := u64_mul_cast_le_p a1 b3 la1 lb3
  have h22 := u64_mul_cast_le_p a2 b2 la2 lb2
  have h31 := u64_mul_cast_le_p a3 b1 la3 lb1
  have h40 := u64_mul_cast_le_p a4 b0 la4 lb0
  -- Evaluate c5..c8 on both sides
  obtain ⟨c5n, hc5n, c5nv⟩ := rem_p_u64_ok _
  obtain ⟨c5o, hc5o, c5ov, c5o_le⟩ := fold_m31_ok _
  rw [hc5n, hc5o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c6n, hc6n, c6nv⟩ := rem_p_u64_ok _
  obtain ⟨c6o, hc6o, c6ov, c6o_le⟩ := fold_m31_ok _
  rw [hc6n, hc6o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c7n, hc7n, c7nv⟩ := rem_p_u64_ok _
  obtain ⟨c7o, hc7o, c7ov, c7o_le⟩ := fold_m31_ok _
  rw [hc7n, hc7o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c8n, hc8n, c8nv⟩ := rem_p_u64_ok _
  obtain ⟨c8o, hc8o, c8ov, c8o_le⟩ := fold_m31_ok _
  rw [hc8n, hc8o]; simp only [Aeneas.Std.bind_ok]
  have c5_mod : c5n.val % 2147483647 = c5o.val % 2147483647 := by rw [c5nv, c5ov, mod_fold_eq, Nat.mod_mod]
  have c6_mod : c6n.val % 2147483647 = c6o.val % 2147483647 := by rw [c6nv, c6ov, mod_fold_eq, Nat.mod_mod]
  have c7_mod : c7n.val % 2147483647 = c7o.val % 2147483647 := by rw [c7nv, c7ov, mod_fold_eq, Nat.mod_mod]
  have c8_mod : c8n.val % 2147483647 = c8o.val % 2147483647 := by rw [c8nv, c8ov, mod_fold_eq, Nat.mod_mod]
  have c5n_le : c5n.val ≤ 2147483646 := by omega
  have c6n_le : c6n.val ≤ 2147483646 := by omega
  have c7n_le : c7n.val ≤ 2147483646 := by omega
  have c8n_le : c8n.val ≤ 2147483646 := by omega
  -- Evaluate old f0..f3, f4a, f4 and new f4an
  obtain ⟨f0o, hf0o, f0ov, f0o_le⟩ := fold_m31_ok _
  rw [hf0o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f1o, hf1o, f1ov, f1o_le⟩ := fold_m31_ok _
  rw [hf1o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f2o, hf2o, f2ov, f2o_le⟩ := fold_m31_ok _
  rw [hf2o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f3o, hf3o, f3ov, f3o_le⟩ := fold_m31_ok _
  rw [hf3o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f4ao, hf4ao, f4aov, f4ao_le⟩ := fold_m31_ok _
  rw [hf4ao]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f4o, hf4o, f4ov, f4o_le⟩ := fold_m31_ok _
  rw [hf4o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f4an, hf4an, f4anv⟩ := rem_p_u64_ok _
  rw [hf4an]; simp only [Aeneas.Std.bind_ok]
  have f4an_le : f4an.val ≤ 2147483646 := by omega
  have f4a_mod : f4an.val % 2147483647 = f4ao.val % 2147483647 := by rw [f4anv, f4aov, mod_fold_eq, Nat.mod_mod]
  -- Abstract low products as U64s with linear bounds so omega stays fast
  set u00 := Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b0)
  set u01 := Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b1)
  set u10 := Std.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b0)
  set u02 := Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b2)
  set u11 := Std.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b1)
  set u20 := Std.U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b0)
  set u03 := Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b3)
  set u12 := Std.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b2)
  set u21 := Std.U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b1)
  set u30 := Std.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b0)
  set u40 := Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 b0)
  have bu00 : u00.val ≤ 4611686014132420609 := by rw [h00.1]; exact h00.2
  have bu01 : u01.val ≤ 4611686014132420609 := by rw [h01.1]; exact h01.2
  have bu10 : u10.val ≤ 4611686014132420609 := by rw [h10.1]; exact h10.2
  have bu02 : u02.val ≤ 4611686014132420609 := by rw [h02.1]; exact h02.2
  have bu11 : u11.val ≤ 4611686014132420609 := by rw [h11.1]; exact h11.2
  have bu20 : u20.val ≤ 4611686014132420609 := by rw [h20.1]; exact h20.2
  have bu03 : u03.val ≤ 4611686014132420609 := by rw [h03.1]; exact h03.2
  have bu12 : u12.val ≤ 4611686014132420609 := by rw [h12.1]; exact h12.2
  have bu21 : u21.val ≤ 4611686014132420609 := by rw [h21.1]; exact h21.2
  have bu30 : u30.val ≤ 4611686014132420609 := by rw [h30.1]; exact h30.2
  have bu40 : u40.val ≤ 4611686014132420609 := by rw [h40.1]; exact h40.2
  set s1 := Std.U64.wrapping_add u01 u10
  have hs1 : s1.val = u01.val + u10.val := u64_add_val_of_lt u01 u10 (by omega)
  set s2a := Std.U64.wrapping_add u02 u11
  have hs2a : s2a.val = u02.val + u11.val := u64_add_val_of_lt u02 u11 (by omega)
  set s2 := Std.U64.wrapping_add s2a u20
  have hs2 : s2.val = s2a.val + u20.val := u64_add_val_of_lt s2a u20 (by omega)
  set s3a := Std.U64.wrapping_add u03 u12
  have hs3a : s3a.val = u03.val + u12.val := u64_add_val_of_lt u03 u12 (by omega)
  set s3b := Std.U64.wrapping_add s3a u21
  have hs3b : s3b.val = s3a.val + u21.val := u64_add_val_of_lt s3a u21 (by omega)
  set s3 := Std.U64.wrapping_add s3b u30
  have hs3 : s3.val = s3b.val + u30.val := u64_add_val_of_lt s3b u30 (by omega)
  have h6 : ∀ u : Std.U64, u.val ≤ 10737418238 → (Std.U64.wrapping_mul 6#u64 u).val = 6 * u.val := by
    intro u hu; rw [u64_mul_val_of_lt]; rfl; change 6 * u.val < _; omega
  have hr0_val : (Std.U64.wrapping_add u00 (Std.U64.wrapping_mul 6#u64 c5n)).val = u00.val + 6 * c5n.val := by
    rw [u64_add_val_of_lt, h6 c5n (by omega)]; rw [h6 c5n (by omega)]; omega
  have hr1_val : (Std.U64.wrapping_add (Std.U64.wrapping_add s1 c5n) (Std.U64.wrapping_mul 6#u64 c6n)).val =
      s1.val + c5n.val + 6 * c6n.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c6n (by omega)]
    · omega
    · rw [u64_add_val_of_lt, h6 c6n (by omega)] <;> omega
  have hr2_val : (Std.U64.wrapping_add (Std.U64.wrapping_add s2 c6n) (Std.U64.wrapping_mul 6#u64 c7n)).val =
      s2.val + c6n.val + 6 * c7n.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c7n (by omega)]
    · omega
    · rw [u64_add_val_of_lt, h6 c7n (by omega)] <;> omega
  have hr3_val : (Std.U64.wrapping_add (Std.U64.wrapping_add s3 c7n) (Std.U64.wrapping_mul 6#u64 c8n)).val =
      s3.val + c7n.val + 6 * c8n.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c8n (by omega)]
    · omega
    · rw [u64_add_val_of_lt, h6 c8n (by omega)] <;> omega
  have hr4_val : (Std.U64.wrapping_add (Std.U64.wrapping_add f4an u40) c8n).val =
      f4an.val + u40.val + c8n.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt]
    · omega
    · rw [u64_add_val_of_lt] <;> omega
  have ho0_val : (Std.U64.wrapping_add f0o (Std.U64.wrapping_mul 6#u64 c5o)).val = f0o.val + 6 * c5o.val := by
    rw [u64_add_val_of_lt, h6 c5o c5o_le]; rw [h6 c5o c5o_le]; omega
  have ho1_val : (Std.U64.wrapping_add (Std.U64.wrapping_add f1o c5o) (Std.U64.wrapping_mul 6#u64 c6o)).val =
      f1o.val + c5o.val + 6 * c6o.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c6o c6o_le]
    · omega
    · rw [u64_add_val_of_lt, h6 c6o c6o_le] <;> omega
  have ho2_val : (Std.U64.wrapping_add (Std.U64.wrapping_add f2o c6o) (Std.U64.wrapping_mul 6#u64 c7o)).val =
      f2o.val + c6o.val + 6 * c7o.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c7o c7o_le]
    · omega
    · rw [u64_add_val_of_lt, h6 c7o c7o_le] <;> omega
  have ho3_val : (Std.U64.wrapping_add (Std.U64.wrapping_add f3o c7o) (Std.U64.wrapping_mul 6#u64 c8o)).val =
      f3o.val + c7o.val + 6 * c8o.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c8o c8o_le]
    · omega
    · rw [u64_add_val_of_lt, h6 c8o c8o_le] <;> omega
  have ho4_val : (Std.U64.wrapping_add f4o c8o).val = f4o.val + c8o.val :=
    u64_add_val_of_lt f4o c8o (by omega)
  have hf4o_add : (Std.U64.wrapping_add f4ao u40).val = f4ao.val + u40.val :=
    u64_add_val_of_lt f4ao u40 (by omega)
  refine ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr0_val]; omega
  · rw [hr1_val]; omega
  · rw [hr2_val]; omega
  · rw [hr3_val]; omega
  · rw [hr4_val]; omega
  · rw [ho0_val]; omega
  · rw [ho1_val]; omega
  · rw [ho2_val]; omega
  · rw [ho3_val]; omega
  · rw [ho4_val]; omega
  · rw [hr0_val, ho0_val]
    exact add_mod_congr (by rw [f0ov, mod_fold_eq]) (mul_mod_congr rfl c5_mod)
  · rw [hr1_val, ho1_val]
    exact add_mod_congr (add_mod_congr (by rw [f1ov, mod_fold_eq]) c5_mod) (mul_mod_congr rfl c6_mod)
  · rw [hr2_val, ho2_val]
    exact add_mod_congr (add_mod_congr (by rw [f2ov, mod_fold_eq]) c6_mod) (mul_mod_congr rfl c7_mod)
  · rw [hr3_val, ho3_val]
    exact add_mod_congr (add_mod_congr (by rw [f3ov, mod_fold_eq]) c7_mod) (mul_mod_congr rfl c8_mod)
  · rw [hr4_val, ho4_val]
    have h4m : (f4an.val + u40.val) % 2147483647 = f4o.val % 2147483647 := by
      rw [f4ov, mod_fold_eq, hf4o_add]; exact add_mod_congr f4a_mod rfl
    exact add_mod_congr h4m c8_mod

/-- Component B: `Quintic.mul` equals `AspisV2.Quintic.mul` for limbs `≤ P` and returns `CanonF`. -/
theorem Quintic_mul_eq_of_le_p (self rhs : AspisV2.aspis_core.field.quintic.Quintic)
    (hs : LePF self) (hr : LePF rhs) :
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul self rhs = Result.ok q ∧
      AspisV2.aspis_core.field.quintic.Quintic.mul self rhs = Result.ok q ∧
      CanonF q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul
    AspisV2.aspis_core.field.quintic.Quintic.mul
  obtain ⟨r0, r1, r2, r3, r4, o0, o1, o2, o3, o4, hml, hmr, _, _, _, _, _,
    bo0, bo1, bo2, bo3, bo4, m0, m1, m2, m3, m4⟩ := mul_lazy_spec_of_le_p self rhs hs hr
  rw [hml, hmr]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨ir0, ir1, ir2, ir3, ir4⟩ := arr5_mk_idx r0 r1 r2 r3 r4
  obtain ⟨io0, io1, io2, io3, io4⟩ := arr5_mk_idx o0 o1 o2 o3 o4
  rw [ir0, ir1, ir2, ir3, ir4, io0, io1, io2, io3, io4]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨z0, hz0, _, cz0⟩ := red1_pin9_ok r0
  obtain ⟨z1, hz1, _, cz1⟩ := red1_pin9_ok r1
  obtain ⟨z2, hz2, _, cz2⟩ := red1_pin9_ok r2
  obtain ⟨z3, hz3, _, cz3⟩ := red1_pin9_ok r3
  obtain ⟨z4, hz4, _, cz4⟩ := red1_pin9_ok r4
  have e0 : AspisV2.aspis_core.field.quintic.red1 o0 = Result.ok z0 := by
    rw [← red1_eq_of_mod_lt r0 o0 (by omega) m0]; exact hz0
  have e1 : AspisV2.aspis_core.field.quintic.red1 o1 = Result.ok z1 := by
    rw [← red1_eq_of_mod_lt r1 o1 (by omega) m1]; exact hz1
  have e2 : AspisV2.aspis_core.field.quintic.red1 o2 = Result.ok z2 := by
    rw [← red1_eq_of_mod_lt r2 o2 (by omega) m2]; exact hz2
  have e3 : AspisV2.aspis_core.field.quintic.red1 o3 = Result.ok z3 := by
    rw [← red1_eq_of_mod_lt r3 o3 (by omega) m3]; exact hz3
  have e4 : AspisV2.aspis_core.field.quintic.red1 o4 = Result.ok z4 := by
    rw [← red1_eq_of_mod_lt r4 o4 (by omega) m4]; exact hz4
  rw [hz0, hz1, hz2, hz3, hz4, e0, e1, e2, e3, e4]; simp only [Aeneas.Std.bind_ok]
  refine ⟨Array.make 5#usize [z0, z1, z2, z3, z4], rfl, rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact cz0 | 1, _ => exact cz1 | 2, _ => exact cz2 | 3, _ => exact cz3 | 4, _ => exact cz4

theorem Quintic_mul_eq_of_canon (self rhs : AspisV2.aspis_core.field.quintic.Quintic)
    (hs : CanonF self) (hr : CanonF rhs) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul self rhs =
      AspisV2.aspis_core.field.quintic.Quintic.mul self rhs := by
  obtain ⟨q, h9, h5, _⟩ := Quintic_mul_eq_of_le_p self rhs hs.lePF hr.lePF
  rw [h9, h5]

/-- Component B: `Quintic.mul_add` equals `AspisV2.Quintic.mul_add` for `self, rhs ≤ P` and
canonical `add < P` (using the tight margin `r3 + add ≤ 2^64 - 12`), returning `CanonF`. -/
theorem Quintic_mul_add_eq_of_le_p (self rhs add : AspisV2.aspis_core.field.quintic.Quintic)
    (hs : LePF self) (hr : LePF rhs) (ha : CanonF add) :
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add self rhs add = Result.ok q ∧
      AspisV2.aspis_core.field.quintic.Quintic.mul_add self rhs add = Result.ok q ∧
      CanonF q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add
    AspisV2.aspis_core.field.quintic.Quintic.mul_add
  obtain ⟨r0, r1, r2, r3, r4, o0, o1, o2, o3, o4, hml, hmr, br0, br1, br2, br3, br4,
    bo0, bo1, bo2, bo3, bo4, m0, m1, m2, m3, m4⟩ := mul_lazy_spec_of_le_p self rhs hs hr
  obtain ⟨d0, hd0, gd0⟩ := arr5_idx_ok add 0#usize (by decide)
  obtain ⟨d1, hd1, gd1⟩ := arr5_idx_ok add 1#usize (by decide)
  obtain ⟨d2, hd2, gd2⟩ := arr5_idx_ok add 2#usize (by decide)
  obtain ⟨d3, hd3, gd3⟩ := arr5_idx_ok add 3#usize (by decide)
  obtain ⟨d4, hd4, gd4⟩ := arr5_idx_ok add 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at gd0 gd1 gd2 gd3 gd4
  have cd0 : d0.val < 2147483647 := by have := ha 0 (by decide); rw [gd0] at this; exact this
  have cd1 : d1.val < 2147483647 := by have := ha 1 (by decide); rw [gd1] at this; exact this
  have cd2 : d2.val < 2147483647 := by have := ha 2 (by decide); rw [gd2] at this; exact this
  have cd3 : d3.val < 2147483647 := by have := ha 3 (by decide); rw [gd3] at this; exact this
  have cd4 : d4.val < 2147483647 := by have := ha 4 (by decide); rw [gd4] at this; exact this
  rw [hml, hmr]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨ir0, ir1, ir2, ir3, ir4⟩ := arr5_mk_idx r0 r1 r2 r3 r4
  obtain ⟨io0, io1, io2, io3, io4⟩ := arr5_mk_idx o0 o1 o2 o3 o4
  simp only [ir0, ir1, ir2, ir3, ir4, io0, io1, io2, io3, io4,
    hd0, hd1, hd2, hd3, hd4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hn0 : (Std.U64.wrapping_add r0 (UScalar.cast .U64 d0)).val = r0.val + d0.val := by
    rw [u64_add_val_of_lt, U32.cast_U64_val_eq]; rw [U32.cast_U64_val_eq]; omega
  have hn1 : (Std.U64.wrapping_add r1 (UScalar.cast .U64 d1)).val = r1.val + d1.val := by
    rw [u64_add_val_of_lt, U32.cast_U64_val_eq]; rw [U32.cast_U64_val_eq]; omega
  have hn2 : (Std.U64.wrapping_add r2 (UScalar.cast .U64 d2)).val = r2.val + d2.val := by
    rw [u64_add_val_of_lt, U32.cast_U64_val_eq]; rw [U32.cast_U64_val_eq]; omega
  have hn3 : (Std.U64.wrapping_add r3 (UScalar.cast .U64 d3)).val = r3.val + d3.val :=
    (mul_lazy_add_tight_margin r3 d3 br3 cd3).2.2
  have hn4 : (Std.U64.wrapping_add r4 (UScalar.cast .U64 d4)).val = r4.val + d4.val := by
    rw [u64_add_val_of_lt, U32.cast_U64_val_eq]; rw [U32.cast_U64_val_eq]; omega
  have ho0 : (Std.U64.wrapping_add o0 (UScalar.cast .U64 d0)).val = o0.val + d0.val := by
    rw [u64_add_val_of_lt, U32.cast_U64_val_eq]; rw [U32.cast_U64_val_eq]; omega
  have ho1 : (Std.U64.wrapping_add o1 (UScalar.cast .U64 d1)).val = o1.val + d1.val := by
    rw [u64_add_val_of_lt, U32.cast_U64_val_eq]; rw [U32.cast_U64_val_eq]; omega
  have ho2 : (Std.U64.wrapping_add o2 (UScalar.cast .U64 d2)).val = o2.val + d2.val := by
    rw [u64_add_val_of_lt, U32.cast_U64_val_eq]; rw [U32.cast_U64_val_eq]; omega
  have ho3 : (Std.U64.wrapping_add o3 (UScalar.cast .U64 d3)).val = o3.val + d3.val := by
    rw [u64_add_val_of_lt, U32.cast_U64_val_eq]; rw [U32.cast_U64_val_eq]; omega
  have ho4 : (Std.U64.wrapping_add o4 (UScalar.cast .U64 d4)).val = o4.val + d4.val := by
    rw [u64_add_val_of_lt, U32.cast_U64_val_eq]; rw [U32.cast_U64_val_eq]; omega
  obtain ⟨z0, hz0, _, cz0⟩ := red1_pin9_ok (Std.U64.wrapping_add r0 (UScalar.cast .U64 d0))
  obtain ⟨z1, hz1, _, cz1⟩ := red1_pin9_ok (Std.U64.wrapping_add r1 (UScalar.cast .U64 d1))
  obtain ⟨z2, hz2, _, cz2⟩ := red1_pin9_ok (Std.U64.wrapping_add r2 (UScalar.cast .U64 d2))
  obtain ⟨z3, hz3, _, cz3⟩ := red1_pin9_ok (Std.U64.wrapping_add r3 (UScalar.cast .U64 d3))
  obtain ⟨z4, hz4, _, cz4⟩ := red1_pin9_ok (Std.U64.wrapping_add r4 (UScalar.cast .U64 d4))
  have e0 : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add o0 (UScalar.cast .U64 d0)) = Result.ok z0 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by rw [hn0, ho0]; exact add_mod_congr m0 rfl)]; exact hz0
  have e1 : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add o1 (UScalar.cast .U64 d1)) = Result.ok z1 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by rw [hn1, ho1]; exact add_mod_congr m1 rfl)]; exact hz1
  have e2 : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add o2 (UScalar.cast .U64 d2)) = Result.ok z2 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by rw [hn2, ho2]; exact add_mod_congr m2 rfl)]; exact hz2
  have e3 : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add o3 (UScalar.cast .U64 d3)) = Result.ok z3 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by rw [hn3, ho3]; exact add_mod_congr m3 rfl)]; exact hz3
  have e4 : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add o4 (UScalar.cast .U64 d4)) = Result.ok z4 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by rw [hn4, ho4]; exact add_mod_congr m4 rfl)]; exact hz4
  rw [hz0, hz1, hz2, hz3, hz4, e0, e1, e2, e3, e4]; simp only [Aeneas.Std.bind_ok]
  refine ⟨Array.make 5#usize [z0, z1, z2, z3, z4], rfl, rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact cz0 | 1, _ => exact cz1 | 2, _ => exact cz2 | 3, _ => exact cz3 | 4, _ => exact cz4

theorem Quintic_mul_add_eq_of_canon (self rhs add : AspisV2.aspis_core.field.quintic.Quintic)
    (hs : CanonF self) (hr : CanonF rhs) (ha : CanonF add) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add self rhs add =
      AspisV2.aspis_core.field.quintic.Quintic.mul_add self rhs add := by
  obtain ⟨q, h9, h5, _⟩ := Quintic_mul_add_eq_of_le_p self rhs add hs.lePF hr.lePF ha
  rw [h9, h5]

/-- Component B: explicit no-overflow and exact equality for `Quintic.square` on limbs `≤ P`,
returning `CanonF`. -/
theorem Quintic_square_eq_of_le_p (self : AspisV2.aspis_core.field.quintic.Quintic)
    (hs : LePF self) :
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.square self = Result.ok q ∧
      AspisV2.aspis_core.field.quintic.Quintic.square self = Result.ok q ∧
      CanonF q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.square
    AspisV2.aspis_core.field.quintic.Quintic.square
  obtain ⟨a0, ha0, ga0⟩ := arr5_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, ga1⟩ := arr5_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, ga2⟩ := arr5_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, ga3⟩ := arr5_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, ga4⟩ := arr5_idx_ok self 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at ga0 ga1 ga2 ga3 ga4
  have la0 : a0.val ≤ 2147483647 := by have := hs 0 (by decide); rw [ga0] at this; exact this
  have la1 : a1.val ≤ 2147483647 := by have := hs 1 (by decide); rw [ga1] at this; exact this
  have la2 : a2.val ≤ 2147483647 := by have := hs 2 (by decide); rw [ga2] at this; exact this
  have la3 : a3.val ≤ 2147483647 := by have := hs 3 (by decide); rw [ga3] at this; exact this
  have la4 : a4.val ≤ 2147483647 := by have := hs 4 (by decide); rw [ga4] at this; exact this
  simp only [ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have h00 := u64_mul_cast_le_p a0 a0 la0 la0
  have h01 := u64_mul_cast_le_p a0 a1 la0 la1
  have h02 := u64_mul_cast_le_p a0 a2 la0 la2
  have h11 := u64_mul_cast_le_p a1 a1 la1 la1
  have h03 := u64_mul_cast_le_p a0 a3 la0 la3
  have h12 := u64_mul_cast_le_p a1 a2 la1 la2
  have h22 := u64_mul_cast_le_p a2 a2 la2 la2
  -- c5..c8
  obtain ⟨c5n, hc5n, c5nv⟩ := rem_p_u64_ok _
  obtain ⟨c5o, hc5o, c5ov, c5o_le⟩ := fold_m31_ok _
  rw [hc5n, hc5o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c6n, hc6n, c6nv⟩ := rem_p_u64_ok _
  obtain ⟨c6o, hc6o, c6ov, c6o_le⟩ := fold_m31_ok _
  rw [hc6n, hc6o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c7n, hc7n, c7nv⟩ := rem_p_u64_ok _
  obtain ⟨c7o, hc7o, c7ov, c7o_le⟩ := fold_m31_ok _
  rw [hc7n, hc7o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨c8n, hc8n, c8nv⟩ := rem_p_u64_ok _
  obtain ⟨c8o, hc8o, c8ov, c8o_le⟩ := fold_m31_ok _
  rw [hc8n, hc8o]; simp only [Aeneas.Std.bind_ok]
  have c5_mod : c5n.val % 2147483647 = c5o.val % 2147483647 := by rw [c5nv, c5ov, mod_fold_eq, Nat.mod_mod]
  have c6_mod : c6n.val % 2147483647 = c6o.val % 2147483647 := by rw [c6nv, c6ov, mod_fold_eq, Nat.mod_mod]
  have c7_mod : c7n.val % 2147483647 = c7o.val % 2147483647 := by rw [c7nv, c7ov, mod_fold_eq, Nat.mod_mod]
  have c8_mod : c8n.val % 2147483647 = c8o.val % 2147483647 := by rw [c8nv, c8ov, mod_fold_eq, Nat.mod_mod]
  have c5n_le : c5n.val ≤ 2147483646 := by omega
  have c6n_le : c6n.val ≤ 2147483646 := by omega
  have c7n_le : c7n.val ≤ 2147483646 := by omega
  have c8n_le : c8n.val ≤ 2147483646 := by omega
  have h6 : ∀ u : Std.U64, u.val ≤ 10737418238 → (Std.U64.wrapping_mul 6#u64 u).val = 6 * u.val := by
    intro u hu; rw [u64_mul_val_of_lt]; rfl; change 6 * u.val < _; omega
  -- r0
  set u00 := Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 a0)
  have bu00 : u00.val ≤ 4611686014132420609 := by rw [h00.1]; exact h00.2
  obtain ⟨f0o, hf0o, f0ov, f0o_le⟩ := fold_m31_ok u00
  rw [hf0o]; simp only [Aeneas.Std.bind_ok]
  have hn0 : (Std.U64.wrapping_add u00 (Std.U64.wrapping_mul 6#u64 c5n)).val = u00.val + 6 * c5n.val := by
    rw [u64_add_val_of_lt, h6 c5n (by omega)]; rw [h6 c5n (by omega)]; omega
  have ho0 : (Std.U64.wrapping_add f0o (Std.U64.wrapping_mul 6#u64 c5o)).val = f0o.val + 6 * c5o.val := by
    rw [u64_add_val_of_lt, h6 c5o c5o_le]; rw [h6 c5o c5o_le]; omega
  obtain ⟨r0, hr0n, _, cr0⟩ := red1_pin9_ok (Std.U64.wrapping_add u00 (Std.U64.wrapping_mul 6#u64 c5n))
  have hr0o : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add f0o (Std.U64.wrapping_mul 6#u64 c5o)) = Result.ok r0 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by rw [hn0, ho0]; exact add_mod_congr (by rw [f0ov, mod_fold_eq]) (mul_mod_congr rfl c5_mod))]
    exact hr0n
  rw [hr0n, hr0o]; simp only [Aeneas.Std.bind_ok]
  -- r1
  set u01 := Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 a1)
  have bu01 : u01.val ≤ 4611686014132420609 := by rw [h01.1]; exact h01.2
  set d01 := Std.U64.wrapping_mul 2#u64 u01
  have bd01 : d01.val = 2 * u01.val := by rw [u64_mul_val_of_lt]; rfl; change 2 * u01.val < _; omega
  obtain ⟨f1o, hf1o, f1ov, f1o_le⟩ := fold_m31_ok d01
  rw [hf1o]; simp only [Aeneas.Std.bind_ok]
  have hn1 : (Std.U64.wrapping_add (Std.U64.wrapping_add d01 c5n) (Std.U64.wrapping_mul 6#u64 c6n)).val =
      d01.val + c5n.val + 6 * c6n.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c6n (by omega)]; omega; rw [u64_add_val_of_lt, h6 c6n (by omega)] <;> omega
  have ho1 : (Std.U64.wrapping_add (Std.U64.wrapping_add f1o c5o) (Std.U64.wrapping_mul 6#u64 c6o)).val =
      f1o.val + c5o.val + 6 * c6o.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c6o c6o_le]; omega; rw [u64_add_val_of_lt, h6 c6o c6o_le] <;> omega
  obtain ⟨r1, hr1n, _, cr1⟩ := red1_pin9_ok (Std.U64.wrapping_add (Std.U64.wrapping_add d01 c5n) (Std.U64.wrapping_mul 6#u64 c6n))
  have hr1o : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add (Std.U64.wrapping_add f1o c5o) (Std.U64.wrapping_mul 6#u64 c6o)) = Result.ok r1 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by rw [hn1, ho1]; exact add_mod_congr (add_mod_congr (by rw [f1ov, mod_fold_eq]) c5_mod) (mul_mod_congr rfl c6_mod))]
    exact hr1n
  rw [hr1n, hr1o]; simp only [Aeneas.Std.bind_ok]
  -- r2
  set u02 := Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 a2)
  set u11 := Std.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 a1)
  have bu02 : u02.val ≤ 4611686014132420609 := by rw [h02.1]; exact h02.2
  have bu11 : u11.val ≤ 4611686014132420609 := by rw [h11.1]; exact h11.2
  set d02 := Std.U64.wrapping_mul 2#u64 u02
  have bd02 : d02.val = 2 * u02.val := by rw [u64_mul_val_of_lt]; rfl; change 2 * u02.val < _; omega
  set s2 := Std.U64.wrapping_add d02 u11
  have bs2 : s2.val = d02.val + u11.val := u64_add_val_of_lt d02 u11 (by omega)
  obtain ⟨f2o, hf2o, f2ov, f2o_le⟩ := fold_m31_ok s2
  rw [hf2o]; simp only [Aeneas.Std.bind_ok]
  have hn2 : (Std.U64.wrapping_add (Std.U64.wrapping_add s2 c6n) (Std.U64.wrapping_mul 6#u64 c7n)).val =
      s2.val + c6n.val + 6 * c7n.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c7n (by omega)]; omega; rw [u64_add_val_of_lt, h6 c7n (by omega)] <;> omega
  have ho2 : (Std.U64.wrapping_add (Std.U64.wrapping_add f2o c6o) (Std.U64.wrapping_mul 6#u64 c7o)).val =
      f2o.val + c6o.val + 6 * c7o.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c7o c7o_le]; omega; rw [u64_add_val_of_lt, h6 c7o c7o_le] <;> omega
  obtain ⟨r2, hr2n, _, cr2⟩ := red1_pin9_ok (Std.U64.wrapping_add (Std.U64.wrapping_add s2 c6n) (Std.U64.wrapping_mul 6#u64 c7n))
  have hr2o : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add (Std.U64.wrapping_add f2o c6o) (Std.U64.wrapping_mul 6#u64 c7o)) = Result.ok r2 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by rw [hn2, ho2]; exact add_mod_congr (add_mod_congr (by rw [f2ov, mod_fold_eq]) c6_mod) (mul_mod_congr rfl c7_mod))]
    exact hr2n
  rw [hr2n, hr2o]; simp only [Aeneas.Std.bind_ok]
  -- r3
  set u03 := Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 a3)
  set u12 := Std.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 a2)
  have bu03 : u03.val ≤ 4611686014132420609 := by rw [h03.1]; exact h03.2
  have bu12 : u12.val ≤ 4611686014132420609 := by rw [h12.1]; exact h12.2
  set t3 := Std.U64.wrapping_add u03 u12
  have bt3 : t3.val = u03.val + u12.val := u64_add_val_of_lt u03 u12 (by omega)
  set s3 := Std.U64.wrapping_mul 2#u64 t3
  have bs3 : s3.val = 2 * t3.val := by rw [u64_mul_val_of_lt]; rfl; change 2 * t3.val < _; omega
  obtain ⟨f3o, hf3o, f3ov, f3o_le⟩ := fold_m31_ok s3
  rw [hf3o]; simp only [Aeneas.Std.bind_ok]
  have hn3 : (Std.U64.wrapping_add (Std.U64.wrapping_add s3 c7n) (Std.U64.wrapping_mul 6#u64 c8n)).val =
      s3.val + c7n.val + 6 * c8n.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c8n (by omega)]; omega; rw [u64_add_val_of_lt, h6 c8n (by omega)] <;> omega
  have ho3 : (Std.U64.wrapping_add (Std.U64.wrapping_add f3o c7o) (Std.U64.wrapping_mul 6#u64 c8o)).val =
      f3o.val + c7o.val + 6 * c8o.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, h6 c8o c8o_le]; omega; rw [u64_add_val_of_lt, h6 c8o c8o_le] <;> omega
  obtain ⟨r3, hr3n, _, cr3⟩ := red1_pin9_ok (Std.U64.wrapping_add (Std.U64.wrapping_add s3 c7n) (Std.U64.wrapping_mul 6#u64 c8n))
  have hr3o : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add (Std.U64.wrapping_add f3o c7o) (Std.U64.wrapping_mul 6#u64 c8o)) = Result.ok r3 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by rw [hn3, ho3]; exact add_mod_congr (add_mod_congr (by rw [f3ov, mod_fold_eq]) c7_mod) (mul_mod_congr rfl c8_mod))]
    exact hr3n
  rw [hr3n, hr3o]; simp only [Aeneas.Std.bind_ok]
  -- r4
  obtain ⟨f4an, hf4an, f4anv⟩ := rem_p_u64_ok _
  obtain ⟨f4ao, hf4ao, f4aov, f4ao_le⟩ := fold_m31_ok _
  rw [hf4an, hf4ao]; simp only [Aeneas.Std.bind_ok]
  set u22 := Std.U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 a2)
  have bu22 : u22.val ≤ 4611686014132420609 := by rw [h22.1]; exact h22.2
  have f4an_le : f4an.val ≤ 2147483646 := by omega
  have f4a_mod : f4an.val % 2147483647 = f4ao.val % 2147483647 := by rw [f4anv, f4aov, mod_fold_eq, Nat.mod_mod]
  obtain ⟨f4o, hf4o, f4ov, f4o_le⟩ := fold_m31_ok (Std.U64.wrapping_add f4ao u22)
  rw [hf4o]; simp only [Aeneas.Std.bind_ok]
  have hf4o_add : (Std.U64.wrapping_add f4ao u22).val = f4ao.val + u22.val :=
    u64_add_val_of_lt f4ao u22 (by omega)
  have hn4 : (Std.U64.wrapping_add (Std.U64.wrapping_add f4an u22) c8n).val =
      f4an.val + u22.val + c8n.val := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt]; omega; rw [u64_add_val_of_lt] <;> omega
  have ho4 : (Std.U64.wrapping_add f4o c8o).val = f4o.val + c8o.val :=
    u64_add_val_of_lt f4o c8o (by omega)
  obtain ⟨r4, hr4n, _, cr4⟩ := red1_pin9_ok (Std.U64.wrapping_add (Std.U64.wrapping_add f4an u22) c8n)
  have hr4o : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add f4o c8o) = Result.ok r4 := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) (by
      rw [hn4, ho4]
      exact add_mod_congr (by rw [f4ov, mod_fold_eq, hf4o_add]; exact add_mod_congr f4a_mod rfl) c8_mod)]
    exact hr4n
  rw [hr4n, hr4o]; simp only [Aeneas.Std.bind_ok]
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], rfl, rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact cr0 | 1, _ => exact cr1 | 2, _ => exact cr2 | 3, _ => exact cr3 | 4, _ => exact cr4

theorem Quintic_square_eq_of_canon (self : AspisV2.aspis_core.field.quintic.Quintic)
    (hs : CanonF self) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.square self =
      AspisV2.aspis_core.field.quintic.Quintic.square self := by
  obtain ⟨q, h9, h5, _⟩ := Quintic_square_eq_of_le_p self hs.lePF
  rw [h9, h5]

/-! ### Component B: `Prepared.new`, `Prepared.mul`, `Prepared.mul_add` -/

/-- Unconditional bare function equality for `Prepared.new`. -/
theorem eq_pin9_Prepared_new :
    AspisV2Pin8.aspis_core.field.quintic.Prepared.new =
      AspisV2.aspis_core.field.quintic.Prepared.new := by
  funext value
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.new
    AspisV2.aspis_core.field.quintic.Prepared.new
  obtain ⟨b0, hb0, _⟩ := arr5_idx_ok value 0#usize (by decide)
  obtain ⟨b1, hb1, _⟩ := arr5_idx_ok value 1#usize (by decide)
  obtain ⟨b2, hb2, _⟩ := arr5_idx_ok value 2#usize (by decide)
  obtain ⟨b3, hb3, _⟩ := arr5_idx_ok value 3#usize (by decide)
  obtain ⟨b4, hb4, _⟩ := arr5_idx_ok value 4#usize (by decide)
  simp only [hb0, hb1, hb2, hb3, hb4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have c0 := cast_u32_u64_le b0; have c1 := cast_u32_u64_le b1
  have c2 := cast_u32_u64_le b2; have c3 := cast_u32_u64_le b3; have c4 := cast_u32_u64_le b4
  have hbm1 : (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 b1)).val < 2147483647 * 2147483648 := by
    rw [u64_mul_val_of_lt]; change 6 * _ < _; omega; change 6 * _ < _; omega
  have hbm2 : (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 b2)).val < 2147483647 * 2147483648 := by
    rw [u64_mul_val_of_lt]; change 6 * _ < _; omega; change 6 * _ < _; omega
  have hbm3 : (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 b3)).val < 2147483647 * 2147483648 := by
    rw [u64_mul_val_of_lt]; change 6 * _ < _; omega; change 6 * _ < _; omega
  have hbm4 : (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 b4)).val < 2147483647 * 2147483648 := by
    rw [u64_mul_val_of_lt]; change 6 * _ < _; omega; change 6 * _ < _; omega
  obtain ⟨m1, hm1, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 b1))
  obtain ⟨m2, hm2, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 b2))
  obtain ⟨m3, hm3, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 b3))
  obtain ⟨m4, hm4, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 b4))
  rw [← red1_eq_of_lt _ hbm1, hm1, ← red1_eq_of_lt _ hbm2, hm2,
      ← red1_eq_of_lt _ hbm3, hm3, ← red1_eq_of_lt _ hbm4, hm4]
  simp only [Aeneas.Std.bind_ok]
  have cm2 := cast_u32_u64_le m2; have cm3 := cast_u32_u64_le m3; have cm4 := cast_u32_u64_le m4
  rw [red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
      red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
      red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
      red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega)]

theorem Prepared_new_canon (value : AspisV2.aspis_core.field.quintic.Quintic) (hv : CanonF value) :
    ∃ p, AspisV2.aspis_core.field.quintic.Prepared.new value = Result.ok p ∧ CanonPrep p := by
  rw [← eq_pin9_Prepared_new]
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.new
  obtain ⟨b0, hb0, _⟩ := arr5_idx_ok value 0#usize (by decide)
  obtain ⟨b1, hb1, _⟩ := arr5_idx_ok value 1#usize (by decide)
  obtain ⟨b2, hb2, _⟩ := arr5_idx_ok value 2#usize (by decide)
  obtain ⟨b3, hb3, _⟩ := arr5_idx_ok value 3#usize (by decide)
  obtain ⟨b4, hb4, _⟩ := arr5_idx_ok value 4#usize (by decide)
  simp only [hb0, hb1, hb2, hb3, hb4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨m1, hm1, _, cm1⟩ := red1_pin9_ok _; rw [hm1]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨m2, hm2, _, cm2⟩ := red1_pin9_ok _; rw [hm2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨m3, hm3, _, cm3⟩ := red1_pin9_ok _; rw [hm3]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨m4, hm4, _, cm4⟩ := red1_pin9_ok _; rw [hm4]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s0, hs0, _, cs0⟩ := red1_pin9_ok _; rw [hs0]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s1, hs1, _, cs1⟩ := red1_pin9_ok _; rw [hs1]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s2, hs2, _, cs2⟩ := red1_pin9_ok _; rw [hs2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s3, hs3, _, cs3⟩ := red1_pin9_ok _; rw [hs3]; simp only [Aeneas.Std.bind_ok]
  exact ⟨_, rfl, hv, cm1, cm2, cm3, cm4, cs0, cs1, cs2, cs3⟩

private theorem prepared_limb_eq (x : Std.U64) (a3 b3 a4 b4 : Std.U32)
    (ha3 : a3.val < 2147483647) (hb3 : b3.val < 2147483647)
    (ha4 : a4.val < 2147483647) (hb4 : b4.val < 2147483647) :
    ∃ (m f1 f2 : Std.U64) (r : Std.U32),
      x % AspisV2Pin8.aspis_core.field.quintic.P_U64 = Result.ok m ∧
      AspisV2Pin8.aspis_core.field.quintic.red1
        (Std.U64.wrapping_add
          (Std.U64.wrapping_add m (Std.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3)))
          (Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 b4))) = Result.ok r ∧
      AspisV2.aspis_core.field.quintic.fold_m31 x = Result.ok f1 ∧
      AspisV2.aspis_core.field.quintic.fold_m31
        (Std.U64.wrapping_add
          (Std.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3))
          (Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 b4))) = Result.ok f2 ∧
      AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add f1 f2) = Result.ok r ∧
      r.val < 2147483647 := by
  obtain ⟨m, hm, mv⟩ := rem_p_u64_ok x
  obtain ⟨f1, hf1, f1v, f1le⟩ := fold_m31_ok x
  have hp3 := u64_mul_cast_le_p a3 b3 (Nat.le_of_lt ha3) (Nat.le_of_lt hb3)
  have hp4 := u64_mul_cast_le_p a4 b4 (Nat.le_of_lt ha4) (Nat.le_of_lt hb4)
  set p3 := Std.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3)
  set p4 := Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 b4)
  have bp3 : p3.val ≤ 4611686014132420609 := by rw [hp3.1]; exact hp3.2
  have bp4 : p4.val ≤ 4611686014132420609 := by rw [hp4.1]; exact hp4.2
  obtain ⟨f2, hf2, f2v, f2le⟩ := fold_m31_ok (Std.U64.wrapping_add p3 p4)
  have h34 : (Std.U64.wrapping_add p3 p4).val = p3.val + p4.val := u64_add_val_of_lt p3 p4 (by omega)
  have ht1 : (Std.U64.wrapping_add m p3).val = m.val + p3.val := u64_add_val_of_lt m p3 (by omega)
  have ht2 : (Std.U64.wrapping_add (Std.U64.wrapping_add m p3) p4).val = m.val + p3.val + p4.val := by
    rw [u64_add_val_of_lt, ht1]; omega
  have ho : (Std.U64.wrapping_add f1 f2).val = f1.val + f2.val := u64_add_val_of_lt f1 f2 (by omega)
  obtain ⟨r, hr, _, cr⟩ := red1_pin9_ok (Std.U64.wrapping_add (Std.U64.wrapping_add m p3) p4)
  have hmod : (Std.U64.wrapping_add (Std.U64.wrapping_add m p3) p4).val % 2147483647 =
      (Std.U64.wrapping_add f1 f2).val % 2147483647 := by
    rw [ht2, ho, Nat.add_assoc]
    have hm1 : m.val % 2147483647 = f1.val % 2147483647 := by rw [mv, f1v, mod_fold_eq, Nat.mod_mod]
    have hm2 : (p3.val + p4.val) % 2147483647 = f2.val % 2147483647 := by rw [f2v, mod_fold_eq, h34]
    exact add_mod_congr hm1 hm2
  have hro : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add f1 f2) = Result.ok r := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) hmod]; exact hr
  exact ⟨m, f1, f2, r, hm, hr, hf1, hf2, hro, cr⟩

private theorem prepared_limb_add_eq (x : Std.U64) (a3 b3 a4 b4 d : Std.U32)
    (ha3 : a3.val < 2147483647) (hb3 : b3.val < 2147483647)
    (ha4 : a4.val < 2147483647) (hb4 : b4.val < 2147483647)
    (hd : d.val < 2147483647) :
    ∃ (m f1 f2 : Std.U64) (r : Std.U32),
      x % AspisV2Pin8.aspis_core.field.quintic.P_U64 = Result.ok m ∧
      AspisV2Pin8.aspis_core.field.quintic.red1
        (Std.U64.wrapping_add
          (Std.U64.wrapping_add
            (Std.U64.wrapping_add m (Std.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3)))
            (Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 b4)))
          (UScalar.cast .U64 d)) = Result.ok r ∧
      AspisV2.aspis_core.field.quintic.fold_m31 x = Result.ok f1 ∧
      AspisV2.aspis_core.field.quintic.fold_m31
        (Std.U64.wrapping_add
          (Std.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3))
          (Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 b4))) = Result.ok f2 ∧
      AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add (Std.U64.wrapping_add f1 f2) (UScalar.cast .U64 d)) = Result.ok r ∧
      r.val < 2147483647 := by
  obtain ⟨m, hm, mv⟩ := rem_p_u64_ok x
  obtain ⟨f1, hf1, f1v, f1le⟩ := fold_m31_ok x
  have hp3 := u64_mul_cast_le_p a3 b3 (Nat.le_of_lt ha3) (Nat.le_of_lt hb3)
  have hp4 := u64_mul_cast_le_p a4 b4 (Nat.le_of_lt ha4) (Nat.le_of_lt hb4)
  set p3 := Std.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 b3)
  set p4 := Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 b4)
  have bp3 : p3.val ≤ 4611686014132420609 := by rw [hp3.1]; exact hp3.2
  have bp4 : p4.val ≤ 4611686014132420609 := by rw [hp4.1]; exact hp4.2
  obtain ⟨f2, hf2, f2v, f2le⟩ := fold_m31_ok (Std.U64.wrapping_add p3 p4)
  have h34 : (Std.U64.wrapping_add p3 p4).val = p3.val + p4.val := u64_add_val_of_lt p3 p4 (by omega)
  have ht1 : (Std.U64.wrapping_add m p3).val = m.val + p3.val := u64_add_val_of_lt m p3 (by omega)
  have ht2 : (Std.U64.wrapping_add (Std.U64.wrapping_add m p3) p4).val = m.val + p3.val + p4.val := by
    rw [u64_add_val_of_lt, ht1]; omega
  have ht3 : (Std.U64.wrapping_add (Std.U64.wrapping_add (Std.U64.wrapping_add m p3) p4) (UScalar.cast .U64 d)).val =
      m.val + p3.val + p4.val + d.val := by
    rw [u64_add_val_of_lt, ht2, U32.cast_U64_val_eq]; rw [ht2, U32.cast_U64_val_eq]; omega
  have ho1 : (Std.U64.wrapping_add f1 f2).val = f1.val + f2.val := u64_add_val_of_lt f1 f2 (by omega)
  have ho2 : (Std.U64.wrapping_add (Std.U64.wrapping_add f1 f2) (UScalar.cast .U64 d)).val = f1.val + f2.val + d.val := by
    rw [u64_add_val_of_lt, ho1, U32.cast_U64_val_eq]; rw [ho1, U32.cast_U64_val_eq]; omega
  obtain ⟨r, hr, _, cr⟩ := red1_pin9_ok (Std.U64.wrapping_add (Std.U64.wrapping_add (Std.U64.wrapping_add m p3) p4) (UScalar.cast .U64 d))
  have hmod : (Std.U64.wrapping_add (Std.U64.wrapping_add (Std.U64.wrapping_add m p3) p4) (UScalar.cast .U64 d)).val % 2147483647 =
      (Std.U64.wrapping_add (Std.U64.wrapping_add f1 f2) (UScalar.cast .U64 d)).val % 2147483647 := by
    rw [ht3, ho2]
    have hm12 : (m.val + p3.val + p4.val) % 2147483647 = (f1.val + f2.val) % 2147483647 := by
      rw [Nat.add_assoc]
      exact add_mod_congr (by rw [mv, f1v, mod_fold_eq, Nat.mod_mod]) (by rw [f2v, mod_fold_eq, h34])
    exact add_mod_congr hm12 rfl
  have hro : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add (Std.U64.wrapping_add f1 f2) (UScalar.cast .U64 d)) = Result.ok r := by
    rw [← red1_eq_of_mod_lt _ _ (by omega) hmod]; exact hr
  exact ⟨m, f1, f2, r, hm, hr, hf1, hf2, hro, cr⟩

/-- Component B: explicit no-overflow (`< 2^63`) and exact equality for `Prepared.mul` on canonical inputs. -/
theorem Prepared_mul_eq_of_canon (self : AspisV2.aspis_core.field.quintic.Prepared)
    (x : AspisV2.aspis_core.field.quintic.Quintic)
    (hself : CanonPrep self) (hx : CanonF x) :
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Prepared.mul self x = Result.ok q ∧
      AspisV2.aspis_core.field.quintic.Prepared.mul self x = Result.ok q ∧
      CanonF q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.mul
    AspisV2.aspis_core.field.quintic.Prepared.mul
  obtain ⟨a0, ha0, ga0⟩ := arr5_idx_ok x 0#usize (by decide)
  obtain ⟨a1, ha1, ga1⟩ := arr5_idx_ok x 1#usize (by decide)
  obtain ⟨a2, ha2, ga2⟩ := arr5_idx_ok x 2#usize (by decide)
  obtain ⟨a3, ha3, ga3⟩ := arr5_idx_ok x 3#usize (by decide)
  obtain ⟨a4, ha4, ga4⟩ := arr5_idx_ok x 4#usize (by decide)
  obtain ⟨b0, hb0, gb0⟩ := arr5_idx_ok self.value 0#usize (by decide)
  obtain ⟨b1, hb1, gb1⟩ := arr5_idx_ok self.value 1#usize (by decide)
  obtain ⟨b2, hb2, gb2⟩ := arr5_idx_ok self.value 2#usize (by decide)
  obtain ⟨b3, hb3, gb3⟩ := arr5_idx_ok self.value 3#usize (by decide)
  obtain ⟨b4, hb4, gb4⟩ := arr5_idx_ok self.value 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at ga0 ga1 ga2 ga3 ga4 gb0 gb1 gb2 gb3 gb4
  have ca3 : a3.val < 2147483647 := by have := hx 3 (by decide); rw [ga3] at this; exact this
  have ca4 : a4.val < 2147483647 := by have := hx 4 (by decide); rw [ga4] at this; exact this
  have cb1 : b1.val < 2147483647 := by have := hself.1 1 (by decide); rw [gb1] at this; exact this
  rcases hself with ⟨_, cm1, cm2, cm3, cm4, cs0, cs1, cs2, cs3⟩
  simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  let mul64 (u v : Std.U32) : Std.U64 := Std.U64.wrapping_mul (UScalar.cast .U64 u) (UScalar.cast .U64 v)
  let s0x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b0) (mul64 a1 self.m4)) (mul64 a2 self.m3)
  let s1x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b1) (mul64 a1 self.s0)) (mul64 a2 self.s3)
  let s2x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b2) (mul64 a1 b1)) (mul64 a2 self.s0)
  let s3x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b3) (mul64 a1 b2)) (mul64 a2 b1)
  let s4x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b4) (mul64 a1 b3)) (mul64 a2 b2)
  obtain ⟨m0, f01, f02, r0, hm0, hr0n, hf01, hf02, hr0o, cr0⟩ := prepared_limb_eq s0x a3 self.m2 a4 self.m1 ca3 cm2 ca4 cm1
  obtain ⟨m1, f11, f12, r1, hm1, hr1n, hf11, hf12, hr1o, cr1⟩ := prepared_limb_eq s1x a3 self.s2 a4 self.s1 ca3 cs2 ca4 cs1
  obtain ⟨m2, f21, f22, r2, hm2, hr2n, hf21, hf22, hr2o, cr2⟩ := prepared_limb_eq s2x a3 self.s3 a4 self.s2 ca3 cs3 ca4 cs2
  obtain ⟨m3, f31, f32, r3, hm3, hr3n, hf31, hf32, hr3o, cr3⟩ := prepared_limb_eq s3x a3 self.s0 a4 self.s3 ca3 cs0 ca4 cs3
  obtain ⟨m4, f41, f42, r4, hm4, hr4n, hf41, hf42, hr4o, cr4⟩ := prepared_limb_eq s4x a3 b1 a4 self.s0 ca3 cb1 ca4 cs0
  dsimp only [s0x, s1x, s2x, s3x, s4x, mul64] at hm0 hm1 hm2 hm3 hm4 hf01 hf11 hf21 hf31 hf41
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], ?_, ?_, fun i hi => ?_⟩
  · rw [hm0]; simp only [Aeneas.Std.bind_ok]; rw [hr0n]; simp only [Aeneas.Std.bind_ok]
    rw [hm1]; simp only [Aeneas.Std.bind_ok]; rw [hr1n]; simp only [Aeneas.Std.bind_ok]
    rw [hm2]; simp only [Aeneas.Std.bind_ok]; rw [hr2n]; simp only [Aeneas.Std.bind_ok]
    rw [hm3]; simp only [Aeneas.Std.bind_ok]; rw [hr3n]; simp only [Aeneas.Std.bind_ok]
    rw [hm4]; simp only [Aeneas.Std.bind_ok]; rw [hr4n]; simp only [Aeneas.Std.bind_ok]
  · rw [hf01, hf02]; simp only [Aeneas.Std.bind_ok]; rw [hr0o]; simp only [Aeneas.Std.bind_ok]
    rw [hf11, hf12]; simp only [Aeneas.Std.bind_ok]; rw [hr1o]; simp only [Aeneas.Std.bind_ok]
    rw [hf21, hf22]; simp only [Aeneas.Std.bind_ok]; rw [hr2o]; simp only [Aeneas.Std.bind_ok]
    rw [hf31, hf32]; simp only [Aeneas.Std.bind_ok]; rw [hr3o]; simp only [Aeneas.Std.bind_ok]
    rw [hf41, hf42]; simp only [Aeneas.Std.bind_ok]; rw [hr4o]; simp only [Aeneas.Std.bind_ok]
  · match i, hi with
    | 0, _ => exact cr0 | 1, _ => exact cr1 | 2, _ => exact cr2 | 3, _ => exact cr3 | 4, _ => exact cr4

/-- Component B: explicit no-overflow (`< 2^63`) and exact equality for `Prepared.mul_add` on canonical inputs. -/
theorem Prepared_mul_add_eq_of_canon (self : AspisV2.aspis_core.field.quintic.Prepared)
    (x add : AspisV2.aspis_core.field.quintic.Quintic)
    (hself : CanonPrep self) (hx : CanonF x) (hadd : CanonF add) :
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add self x add = Result.ok q ∧
      AspisV2.aspis_core.field.quintic.Prepared.mul_add self x add = Result.ok q ∧
      CanonF q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add
    AspisV2.aspis_core.field.quintic.Prepared.mul_add
  obtain ⟨a0, ha0, ga0⟩ := arr5_idx_ok x 0#usize (by decide)
  obtain ⟨a1, ha1, ga1⟩ := arr5_idx_ok x 1#usize (by decide)
  obtain ⟨a2, ha2, ga2⟩ := arr5_idx_ok x 2#usize (by decide)
  obtain ⟨a3, ha3, ga3⟩ := arr5_idx_ok x 3#usize (by decide)
  obtain ⟨a4, ha4, ga4⟩ := arr5_idx_ok x 4#usize (by decide)
  obtain ⟨b0, hb0, gb0⟩ := arr5_idx_ok self.value 0#usize (by decide)
  obtain ⟨b1, hb1, gb1⟩ := arr5_idx_ok self.value 1#usize (by decide)
  obtain ⟨b2, hb2, gb2⟩ := arr5_idx_ok self.value 2#usize (by decide)
  obtain ⟨b3, hb3, gb3⟩ := arr5_idx_ok self.value 3#usize (by decide)
  obtain ⟨b4, hb4, gb4⟩ := arr5_idx_ok self.value 4#usize (by decide)
  obtain ⟨d0, hd0, gd0⟩ := arr5_idx_ok add 0#usize (by decide)
  obtain ⟨d1, hd1, gd1⟩ := arr5_idx_ok add 1#usize (by decide)
  obtain ⟨d2, hd2, gd2⟩ := arr5_idx_ok add 2#usize (by decide)
  obtain ⟨d3, hd3, gd3⟩ := arr5_idx_ok add 3#usize (by decide)
  obtain ⟨d4, hd4, gd4⟩ := arr5_idx_ok add 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at ga0 ga1 ga2 ga3 ga4 gb0 gb1 gb2 gb3 gb4 gd0 gd1 gd2 gd3 gd4
  have ca3 : a3.val < 2147483647 := by have := hx 3 (by decide); rw [ga3] at this; exact this
  have ca4 : a4.val < 2147483647 := by have := hx 4 (by decide); rw [ga4] at this; exact this
  have cb1 : b1.val < 2147483647 := by have := hself.1 1 (by decide); rw [gb1] at this; exact this
  have cd0 : d0.val < 2147483647 := by have := hadd 0 (by decide); rw [gd0] at this; exact this
  have cd1 : d1.val < 2147483647 := by have := hadd 1 (by decide); rw [gd1] at this; exact this
  have cd2 : d2.val < 2147483647 := by have := hadd 2 (by decide); rw [gd2] at this; exact this
  have cd3 : d3.val < 2147483647 := by have := hadd 3 (by decide); rw [gd3] at this; exact this
  have cd4 : d4.val < 2147483647 := by have := hadd 4 (by decide); rw [gd4] at this; exact this
  rcases hself with ⟨_, cm1, cm2, cm3, cm4, cs0, cs1, cs2, cs3⟩
  simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, hd0, hd1, hd2, hd3, hd4,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  let mul64 (u v : Std.U32) : Std.U64 := Std.U64.wrapping_mul (UScalar.cast .U64 u) (UScalar.cast .U64 v)
  let s0x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b0) (mul64 a1 self.m4)) (mul64 a2 self.m3)
  let s1x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b1) (mul64 a1 self.s0)) (mul64 a2 self.s3)
  let s2x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b2) (mul64 a1 b1)) (mul64 a2 self.s0)
  let s3x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b3) (mul64 a1 b2)) (mul64 a2 b1)
  let s4x := Std.U64.wrapping_add (Std.U64.wrapping_add (mul64 a0 b4) (mul64 a1 b3)) (mul64 a2 b2)
  obtain ⟨m0, f01, f02, r0, hm0, hr0n, hf01, hf02, hr0o, cr0⟩ := prepared_limb_add_eq s0x a3 self.m2 a4 self.m1 d0 ca3 cm2 ca4 cm1 cd0
  obtain ⟨m1, f11, f12, r1, hm1, hr1n, hf11, hf12, hr1o, cr1⟩ := prepared_limb_add_eq s1x a3 self.s2 a4 self.s1 d1 ca3 cs2 ca4 cs1 cd1
  obtain ⟨m2, f21, f22, r2, hm2, hr2n, hf21, hf22, hr2o, cr2⟩ := prepared_limb_add_eq s2x a3 self.s3 a4 self.s2 d2 ca3 cs3 ca4 cs2 cd2
  obtain ⟨m3, f31, f32, r3, hm3, hr3n, hf31, hf32, hr3o, cr3⟩ := prepared_limb_add_eq s3x a3 self.s0 a4 self.s3 d3 ca3 cs0 ca4 cs3 cd3
  obtain ⟨m4, f41, f42, r4, hm4, hr4n, hf41, hf42, hr4o, cr4⟩ := prepared_limb_add_eq s4x a3 b1 a4 self.s0 d4 ca3 cb1 ca4 cs0 cd4
  dsimp only [s0x, s1x, s2x, s3x, s4x, mul64] at hm0 hm1 hm2 hm3 hm4 hf01 hf11 hf21 hf31 hf41
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], ?_, ?_, fun i hi => ?_⟩
  · rw [hm0]; simp only [Aeneas.Std.bind_ok]; rw [hr0n]; simp only [Aeneas.Std.bind_ok]
    rw [hm1]; simp only [Aeneas.Std.bind_ok]; rw [hr1n]; simp only [Aeneas.Std.bind_ok]
    rw [hm2]; simp only [Aeneas.Std.bind_ok]; rw [hr2n]; simp only [Aeneas.Std.bind_ok]
    rw [hm3]; simp only [Aeneas.Std.bind_ok]; rw [hr3n]; simp only [Aeneas.Std.bind_ok]
    rw [hm4]; simp only [Aeneas.Std.bind_ok]; rw [hr4n]; simp only [Aeneas.Std.bind_ok]
  · rw [hf01, hf02]; simp only [Aeneas.Std.bind_ok]; rw [hr0o]; simp only [Aeneas.Std.bind_ok]
    rw [hf11, hf12]; simp only [Aeneas.Std.bind_ok]; rw [hr1o]; simp only [Aeneas.Std.bind_ok]
    rw [hf21, hf22]; simp only [Aeneas.Std.bind_ok]; rw [hr2o]; simp only [Aeneas.Std.bind_ok]
    rw [hf31, hf32]; simp only [Aeneas.Std.bind_ok]; rw [hr3o]; simp only [Aeneas.Std.bind_ok]
    rw [hf41, hf42]; simp only [Aeneas.Std.bind_ok]; rw [hr4o]; simp only [Aeneas.Std.bind_ok]
  · match i, hi with
    | 0, _ => exact cr0 | 1, _ => exact cr1 | 2, _ => exact cr2 | 3, _ => exact cr3 | 4, _ => exact cr4

/-! ### `Quintic.add` canonicality and `Decic` canonical-input equalities -/


#print axioms eq_foldpin_field_reduce_u64
#print axioms eq_foldpin_M31_mul
#print axioms eq_foldpin_M31_reduce_u64
#print axioms eq_foldpin_CM31_mul
#print axioms fold_m31_foldpin_ok
#print axioms fold_m31_foldpin_le_old
#print axioms fold_m31_eq_of_lt
#print axioms eq_pin9_red_u64
#print axioms red1_eq_of_lt
#print axioms mul_lazy_add_tight_margin
#print axioms mul_lazy_spec_of_le_p
#print axioms Quintic_mul_eq_of_le_p
#print axioms Quintic_mul_add_eq_of_le_p
#print axioms Quintic_square_eq_of_le_p
#print axioms eq_pin9_Prepared_new
#print axioms Prepared_new_canon
#print axioms Prepared_mul_eq_of_canon
#print axioms Prepared_mul_add_eq_of_canon
#print axioms mul_raw_rel_of_le_p

end V2.NKRefine.Pin9VerifierArith
