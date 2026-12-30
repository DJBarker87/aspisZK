import AspisV2Prover.Funs
import AspisV2ProverPin8.Funs

/-!
# V2-PIN-9 Verifier Modular-Reduction Refinement (`Pin9VerifierArith`)

Bridges V2-PIN-9 `AspisV2Pin8` (`red_u64` and `red1` implemented as `(x % P_U64) as u32`)
back to the PIN-7/PIN-8 folded implementations in `AspisV2`:

1. `eq_pin9_red_u64`: unconditional bare function equality via modular arithmetic (`funext x`).
2. `red1_eq_of_lt`: exact equality of `red1` for every `x : U64` with `x.val < P * 2^31`.
3. Unconditional bare function equalities for `Quintic.{mul, mul_add, square}`,
   `Prepared.{new, mul, mul_add}`, `pack_base4`, `frob_apply`, `inv_f`, and `Decic.{mul, mul_add}`,
   whose internal `fold_m31` sums lie strictly below `P * 2^31` for all `U32` inputs.
4. Canonical-input refinement lemmas for `Quintic.mul_m31`, `Decic.mul_m31`, and
   `m31_{mul_fast, sqn, inv}`.
-/

namespace V2.NKWallet.Arith.Pin9ProverArith
open Aeneas Aeneas.Std
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem p_u64_eq :
    AspisV2ProverPin8.aspis_core.field.quintic.P_U64 = AspisV2Prover.aspis_core.field.quintic.P_U64 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.P_U64 AspisV2Prover.aspis_core.field.quintic.P_U64; rfl

private theorem p_u64_val : AspisV2Prover.aspis_core.field.quintic.P_U64.val = 2147483647 := by
  unfold AspisV2Prover.aspis_core.field.quintic.P_U64; rfl

private theorem fold_eq :
    AspisV2ProverPin8.aspis_core.field.quintic.fold_m31 = AspisV2Prover.aspis_core.field.quintic.fold_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.fold_m31 AspisV2Prover.aspis_core.field.quintic.fold_m31
  rw [p_u64_eq]

private theorem mul_raw_eq :
    AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_raw =
      AspisV2Prover.aspis_core.field.quintic.Quintic.mul_raw := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_raw
    AspisV2Prover.aspis_core.field.quintic.Quintic.mul_raw
  rw [fold_eq]

private theorem quintic_add_eq :
    AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add =
      AspisV2Prover.aspis_core.field.quintic.Quintic.add := by
  have hp : AspisV2ProverPin8.aspis_core.field.quintic.P_U32 = AspisV2Prover.aspis_core.field.quintic.P_U32 := by
    unfold AspisV2ProverPin8.aspis_core.field.quintic.P_U32 AspisV2Prover.aspis_core.field.quintic.P_U32; rfl
  have hb : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_loop.body =
      AspisV2Prover.aspis_core.field.quintic.Quintic.add_loop.body := by
    unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_loop.body
      AspisV2Prover.aspis_core.field.quintic.Quintic.add_loop.body
    rw [hp]
  have hl : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_loop =
      AspisV2Prover.aspis_core.field.quintic.Quintic.add_loop := by
    unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_loop
      AspisV2Prover.aspis_core.field.quintic.Quintic.add_loop
    rw [hb]
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add
    AspisV2Prover.aspis_core.field.quintic.Quintic.add
  rw [hl]

theorem fold_m31_ok (x : Std.U64) :
    ∃ y : Std.U64, AspisV2Prover.aspis_core.field.quintic.fold_m31 x = Result.ok y ∧
      y.val = x.val % 2147483648 + x.val / 2147483648 ∧
      y.val ≤ 10737418238 := by
  unfold AspisV2Prover.aspis_core.field.quintic.fold_m31
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hx := x.hBounds
  change x.val < 18446744073709551616 at hx
  have hand : (x &&& AspisV2Prover.aspis_core.field.quintic.P_U64).val = x.val % 2147483648 := by
    rw [UScalar.val_and, p_u64_val]
    change x.val &&& (2 ^ 31 - 1) = x.val % 2 ^ 31
    exact Nat.and_two_pow_sub_one_eq_mod x.val 31
  have hshr : (Std.U64.wrapping_shr x 31#u32).val = x.val / 2147483648 := by
    change (x.bv.ushiftRight (31 % 64)).toNat = _
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hval : (Std.U64.wrapping_add (x &&& AspisV2Prover.aspis_core.field.quintic.P_U64)
      (Std.U64.wrapping_shr x 31#u32)).val = x.val % 2147483648 + x.val / 2147483648 := by
    rw [Std.U64.wrapping_add_val_eq, UScalar.size_def, hand, hshr]
    change (x.val % 2147483648 + x.val / 2147483648) % 18446744073709551616 = _
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨_, rfl, hval, by omega⟩

theorem rem_p_u64_ok (x : Std.U64) :
    ∃ r : Std.U64, (x % AspisV2ProverPin8.aspis_core.field.quintic.P_U64) = Result.ok r ∧
      r.val = x.val % 2147483647 := by
  have hp : AspisV2ProverPin8.aspis_core.field.quintic.P_U64.val = 2147483647 := by
    rw [p_u64_eq, p_u64_val]
  have hne : AspisV2ProverPin8.aspis_core.field.quintic.P_U64.val ≠ 0 := by rw [hp]; decide
  have hspec := @UScalar.rem_spec .U64 x AspisV2ProverPin8.aspis_core.field.quintic.P_U64 hne
  have hspec' : ∃ r, (x % AspisV2ProverPin8.aspis_core.field.quintic.P_U64) = Result.ok r ∧
      r.val = x.val % AspisV2ProverPin8.aspis_core.field.quintic.P_U64.val := by
    cases h : (x % AspisV2ProverPin8.aspis_core.field.quintic.P_U64) with
    | ret r => rw [h] at hspec; exact ⟨r, rfl, by simpa [Aeneas.Std.WP.spec_ok] using hspec⟩
    | vis e k => rw [h] at hspec; cases e; simp at hspec
    | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec
  obtain ⟨r, hr, hval⟩ := hspec'
  exact ⟨r, hr, by rw [hval, hp]⟩

private theorem bind_vis_eq {α β : Type} (e : RustEffect.Input)
    (k : RustEffect.Output e → Result α) (f g : α → Result β) :
    (Result.vis e k >>= f) = (Result.vis e k >>= g) := by
  cases e
  simp only [Bind.bind, Aeneas.Std.bind_vis]
  congr 1; funext r; exact PEmpty.elim r

private theorem bind_div_eq {α β : Type} (f g : α → Result β) :
    (Result.div >>= f) = (Result.div >>= g) := by
  simp only [Bind.bind, Aeneas.Std.bind_div]

private theorem add3_u64_lt (f1 f2 : Std.U64) (d : Std.U32)
    (h1 : f1.val ≤ 10737418238) (h2 : f2.val ≤ 10737418238) :
    (Std.U64.wrapping_add (Std.U64.wrapping_add f1 f2) (UScalar.cast .U64 d)).val < 2147483647 * 2147483648 := by
  have hd : (UScalar.cast .U64 d).val ≤ 4294967295 := by
    rw [U32.cast_U64_val_eq]; have := d.hBounds; change d.val < 4294967296 at this; omega
  have h12 : (Std.U64.wrapping_add f1 f2).val = f1.val + f2.val := by
    rw [Std.U64.wrapping_add_val_eq, UScalar.size_def]
    change (f1.val + f2.val) % 18446744073709551616 = _; exact Nat.mod_eq_of_lt (by omega)
  rw [Std.U64.wrapping_add_val_eq, UScalar.size_def, h12]
  change (f1.val + f2.val + (UScalar.cast .U64 d).val) % 18446744073709551616 < _
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem u64_sub_p_val (v : Std.U64) (h : v.val ≥ 2147483647) :
    (Std.U64.wrapping_sub v AspisV2Prover.aspis_core.field.quintic.P_U64).val = v.val - 2147483647 := by
  rw [Std.U64.wrapping_sub_val_eq, UScalar.size_def, p_u64_val]
  have hv := v.hBounds
  change (v.val + (18446744073709551616 - 2147483647)) % 18446744073709551616 = _
  change v.val < 18446744073709551616 at hv
  omega

private theorem mod_fold_eq (n : ℕ) : (n % 2147483648 + n / 2147483648) % 2147483647 = n % 2147483647 := by
  have h : n = (n / 2147483648) * 2147483647 + (n % 2147483648 + n / 2147483648) := by omega
  conv_rhs => rw [h, Nat.mul_add_mod_self_right]

/-- Unconditional bare function equality for `red_u64` in V2-PIN-9 (`(x % P_U64) as u32`). -/
theorem eq_pin9_red_u64 :
    AspisV2ProverPin8.aspis_core.field.quintic.red_u64 = AspisV2Prover.aspis_core.field.quintic.red_u64 := by
  funext x
  unfold AspisV2ProverPin8.aspis_core.field.quintic.red_u64 AspisV2Prover.aspis_core.field.quintic.red_u64
  obtain ⟨r, hr, hr_val⟩ := rem_p_u64_ok x
  obtain ⟨f1, hf1, hf1_val, hf1_le⟩ := fold_m31_ok x
  obtain ⟨f2, hf2, hf2_val, _⟩ := fold_m31_ok f1
  rw [hr, hf1]; simp only [Aeneas.Std.bind_ok]; rw [hf2]; simp only [Aeneas.Std.bind_ok]
  have hf2_le : f2.val < 2 * 2147483647 := by omega
  have hf2_mod : f2.val % 2147483647 = x.val % 2147483647 := by
    rw [hf2_val, mod_fold_eq, hf1_val, mod_fold_eq]
  split_ifs with hge
  · simp only [Aeneas.Std.bind_ok]; congr 1; apply UScalar.val_eq_imp
    have hge_val : f2.val ≥ 2147483647 := p_u64_val ▸ (show AspisV2Prover.aspis_core.field.quintic.P_U64.val ≤ f2.val from hge)
    have hsub := u64_sub_p_val f2 hge_val
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change _ < 4294967296; omega)]
    omega
  · simp only [Aeneas.Std.bind_ok]; congr 1; apply UScalar.val_eq_imp
    have hlt_val : f2.val < 2147483647 := by rw [← p_u64_val]; exact lt_of_not_ge hge
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change f2.val < 4294967296; omega)]
    omega

/-- V2-PIN-9 `red1` always succeeds and returns `x % P < P`. -/
theorem red1_pin9_ok (x : Std.U64) :
    ∃ z : Std.U32, AspisV2ProverPin8.aspis_core.field.quintic.red1 x = Result.ok z ∧
      z.val = x.val % 2147483647 ∧ z.val < 2147483647 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.red1
  obtain ⟨r, hr, hr_val⟩ := rem_p_u64_ok x
  rw [hr]; simp only [Aeneas.Std.bind_ok]
  refine ⟨UScalar.cast .U32 r, rfl, ?_, ?_⟩
  · rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]; exact hr_val
  · rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]; omega

/-- Exact equality of V2-PIN-9 `red1` and PIN-7 folded `red1` on every `x < P * 2^31`. -/
theorem red1_eq_of_lt (x : Std.U64) (hx : x.val < 2147483647 * 2147483648) :
    AspisV2ProverPin8.aspis_core.field.quintic.red1 x = AspisV2Prover.aspis_core.field.quintic.red1 x := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.red1 AspisV2Prover.aspis_core.field.quintic.red1
  obtain ⟨r, hr, hr_val⟩ := rem_p_u64_ok x
  obtain ⟨f1, hf1, hf1_val, _⟩ := fold_m31_ok x
  rw [hr, hf1]; simp only [Aeneas.Std.bind_ok]
  have hf1_lt : f1.val < 2 * 2147483647 := by omega
  have hf1_mod : f1.val % 2147483647 = x.val % 2147483647 := by rw [hf1_val, mod_fold_eq]
  split_ifs with hge
  · simp only [Aeneas.Std.bind_ok]; congr 1; apply UScalar.val_eq_imp
    have hge_val : f1.val ≥ 2147483647 := p_u64_val ▸ (show AspisV2Prover.aspis_core.field.quintic.P_U64.val ≤ f1.val from hge)
    have hsub := u64_sub_p_val f1 hge_val
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change _ < 4294967296; omega)]
    omega
  · simp only [Aeneas.Std.bind_ok]; congr 1; apply UScalar.val_eq_imp
    have hlt_val : f1.val < 2147483647 := by rw [← p_u64_val]; exact lt_of_not_ge hge
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change r.val < 4294967296; omega)]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change f1.val < 4294967296; omega)]
    omega

/-! ### Arithmetic helpers for `U64` bounds -/

private theorem u64_add_val_of_lt (a b : Std.U64) (h : a.val + b.val < 18446744073709551616) :
    (Std.U64.wrapping_add a b).val = a.val + b.val := by
  rw [Std.U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u64_mul_val_of_lt (a b : Std.U64) (h : a.val * b.val < 18446744073709551616) :
    (Std.U64.wrapping_mul a b).val = a.val * b.val := by
  rw [Std.U64.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u64_sub_val_of_le (a b : Std.U64) (h : b.val ≤ a.val) :
    (Std.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [Std.U64.wrapping_sub_val_eq, UScalar.size_def]
  have ha := a.hBounds; have hb := b.hBounds
  change a.val < 18446744073709551616 at ha; change b.val < 18446744073709551616 at hb
  change (a.val + (18446744073709551616 - b.val)) % 18446744073709551616 = _
  omega

private theorem cast_u32_u64_le (x : Std.U32) : (UScalar.cast .U64 x).val ≤ 4294967295 := by
  rw [U32.cast_U64_val_eq]; have := x.hBounds; change x.val < 4294967296 at this; omega

private theorem arr5_idx_ok {α : Type} (a : Array α 5#usize) (i : Usize) (hi : i.val < 5) :
    ∃ x, Array.index_usize a i = Result.ok x ∧ a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], by simp [Array.index_usize, List.getElem?_eq_getElem hlt], List.getElem?_eq_getElem hlt⟩

private theorem arr5_mk_idx (x0 x1 x2 x3 x4 : Std.U64) :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 0#usize = Result.ok x0 ∧
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 1#usize = Result.ok x1 ∧
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 2#usize = Result.ok x2 ∧
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 3#usize = Result.ok x3 ∧
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 4#usize = Result.ok x4 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every limb returned by `Quintic.mul_raw` is unconditionally at most `8 * 10737418238`. -/
theorem mul_raw_bound (self rhs : AspisV2Prover.aspis_core.field.quintic.Quintic) :
    ∃ r0 r1 r2 r3 r4 : Std.U64,
      AspisV2Prover.aspis_core.field.quintic.Quintic.mul_raw self rhs =
        Result.ok (Array.make 5#usize [r0, r1, r2, r3, r4]) ∧
      r0.val ≤ 85899345904 ∧ r1.val ≤ 85899345904 ∧ r2.val ≤ 85899345904 ∧
      r3.val ≤ 85899345904 ∧ r4.val ≤ 85899345904 := by
  unfold AspisV2Prover.aspis_core.field.quintic.Quintic.mul_raw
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
  · rw [u64_add_val_of_lt]; omega; omega

/-- Unconditional bare function equality for `Quintic.mul`. -/
theorem eq_pin9_Quintic_mul :
    AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul =
      AspisV2Prover.aspis_core.field.quintic.Quintic.mul := by
  funext self rhs
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul
    AspisV2Prover.aspis_core.field.quintic.Quintic.mul
  rw [mul_raw_eq]
  obtain ⟨r0, r1, r2, r3, r4, hr, h0, h1, h2, h3, h4⟩ := mul_raw_bound self rhs
  rw [hr]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨i0, i1, i2, i3, i4⟩ := arr5_mk_idx r0 r1 r2 r3 r4
  rw [i0, i1, i2, i3, i4]; simp only [Aeneas.Std.bind_ok]
  rw [red1_eq_of_lt r0 (by omega), red1_eq_of_lt r1 (by omega), red1_eq_of_lt r2 (by omega),
      red1_eq_of_lt r3 (by omega), red1_eq_of_lt r4 (by omega)]

/-- Unconditional bare function equality for `Quintic.mul_add`. -/
theorem eq_pin9_Quintic_mul_add :
    AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_add =
      AspisV2Prover.aspis_core.field.quintic.Quintic.mul_add := by
  funext self rhs add
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_add
    AspisV2Prover.aspis_core.field.quintic.Quintic.mul_add
  rw [mul_raw_eq]
  obtain ⟨r0, r1, r2, r3, r4, hr, h0, h1, h2, h3, h4⟩ := mul_raw_bound self rhs
  obtain ⟨a0, ha0, _⟩ := arr5_idx_ok add 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr5_idx_ok add 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr5_idx_ok add 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr5_idx_ok add 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr5_idx_ok add 4#usize (by decide)
  rw [hr]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨i0, i1, i2, i3, i4⟩ := arr5_mk_idx r0 r1 r2 r3 r4
  simp only [i0, i1, i2, i3, i4, ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have c0 := cast_u32_u64_le a0; have c1 := cast_u32_u64_le a1
  have c2 := cast_u32_u64_le a2; have c3 := cast_u32_u64_le a3; have c4 := cast_u32_u64_le a4
  rw [red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
      red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
      red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
      red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
      red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega)]

/-- Unconditional bare function equality for `Quintic.square`. -/
theorem eq_pin9_Quintic_square :
    AspisV2ProverPin8.aspis_core.field.quintic.Quintic.square =
      AspisV2Prover.aspis_core.field.quintic.Quintic.square := by
  funext self
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.square
    AspisV2Prover.aspis_core.field.quintic.Quintic.square
  rw [fold_eq]
  obtain ⟨a0, ha0, _⟩ := arr5_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr5_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr5_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr5_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr5_idx_ok self 4#usize (by decide)
  simp only [ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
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
  rw [red1_eq_of_lt _ (by
    rw [u64_add_val_of_lt, u64_mul_val_of_lt]
    · change f0.val + 6 * c5.val < _; omega
    · change 6 * c5.val < _; omega
    · rw [u64_mul_val_of_lt]; change f0.val + 6 * c5.val < _; omega; change 6 * c5.val < _; omega)]
  obtain ⟨r0, hr0, _, _⟩ := red1_pin9_ok _
  rw [← red1_eq_of_lt _ (by
    rw [u64_add_val_of_lt, u64_mul_val_of_lt]
    · change f0.val + 6 * c5.val < _; omega
    · change 6 * c5.val < _; omega
    · rw [u64_mul_val_of_lt]; change f0.val + 6 * c5.val < _; omega; change 6 * c5.val < _; omega), hr0]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨f1, hf1, _, hf1_le⟩ := fold_m31_ok _
  rw [hf1]; simp only [Aeneas.Std.bind_ok]
  have hb1 : (Std.U64.wrapping_add (Std.U64.wrapping_add f1 c5) (Std.U64.wrapping_mul 6#u64 c6)).val < 2147483647 * 2147483648 := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, u64_mul_val_of_lt]
    · change f1.val + c5.val + 6 * c6.val < _; omega
    · change 6 * c6.val < _; omega
    · omega
    · rw [u64_add_val_of_lt, u64_mul_val_of_lt]
      · change f1.val + c5.val + 6 * c6.val < _; omega
      · change 6 * c6.val < _; omega
      · omega
  obtain ⟨r1, hr1, _, _⟩ := red1_pin9_ok _
  rw [← red1_eq_of_lt _ hb1, hr1]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f2, hf2, _, hf2_le⟩ := fold_m31_ok _
  rw [hf2]; simp only [Aeneas.Std.bind_ok]
  have hb2 : (Std.U64.wrapping_add (Std.U64.wrapping_add f2 c6) (Std.U64.wrapping_mul 6#u64 c7)).val < 2147483647 * 2147483648 := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, u64_mul_val_of_lt]
    · change f2.val + c6.val + 6 * c7.val < _; omega
    · change 6 * c7.val < _; omega
    · omega
    · rw [u64_add_val_of_lt, u64_mul_val_of_lt]
      · change f2.val + c6.val + 6 * c7.val < _; omega
      · change 6 * c7.val < _; omega
      · omega
  obtain ⟨r2, hr2, _, _⟩ := red1_pin9_ok _
  rw [← red1_eq_of_lt _ hb2, hr2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f3, hf3, _, hf3_le⟩ := fold_m31_ok _
  rw [hf3]; simp only [Aeneas.Std.bind_ok]
  have hb3 : (Std.U64.wrapping_add (Std.U64.wrapping_add f3 c7) (Std.U64.wrapping_mul 6#u64 c8)).val < 2147483647 * 2147483648 := by
    rw [u64_add_val_of_lt, u64_add_val_of_lt, u64_mul_val_of_lt]
    · change f3.val + c7.val + 6 * c8.val < _; omega
    · change 6 * c8.val < _; omega
    · omega
    · rw [u64_add_val_of_lt, u64_mul_val_of_lt]
      · change f3.val + c7.val + 6 * c8.val < _; omega
      · change 6 * c8.val < _; omega
      · omega
  obtain ⟨r3, hr3, _, _⟩ := red1_pin9_ok _
  rw [← red1_eq_of_lt _ hb3, hr3]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f4a, hf4a, _, _⟩ := fold_m31_ok _
  rw [hf4a]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨f4, hf4, _, hf4_le⟩ := fold_m31_ok _
  rw [hf4]; simp only [Aeneas.Std.bind_ok]
  rw [red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega)]

/-- Unconditional bare function equality for `Prepared.new`. -/
theorem eq_pin9_Prepared_new :
    AspisV2ProverPin8.aspis_core.field.quintic.Prepared.new =
      AspisV2Prover.aspis_core.field.quintic.Prepared.new := by
  funext value
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Prepared.new
    AspisV2Prover.aspis_core.field.quintic.Prepared.new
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

/-- Unconditional bare function equality for `Prepared.mul`. -/
theorem eq_pin9_Prepared_mul :
    AspisV2ProverPin8.aspis_core.field.quintic.Prepared.mul =
      AspisV2Prover.aspis_core.field.quintic.Prepared.mul := by
  funext self x
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Prepared.mul
    AspisV2Prover.aspis_core.field.quintic.Prepared.mul
  rw [fold_eq]
  obtain ⟨a0, ha0, _⟩ := arr5_idx_ok x 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr5_idx_ok x 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr5_idx_ok x 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr5_idx_ok x 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr5_idx_ok x 4#usize (by decide)
  obtain ⟨b0, hb0, _⟩ := arr5_idx_ok self.value 0#usize (by decide)
  obtain ⟨b1, hb1, _⟩ := arr5_idx_ok self.value 1#usize (by decide)
  obtain ⟨b2, hb2, _⟩ := arr5_idx_ok self.value 2#usize (by decide)
  obtain ⟨b3, hb3, _⟩ := arr5_idx_ok self.value 3#usize (by decide)
  obtain ⟨b4, hb4, _⟩ := arr5_idx_ok self.value 4#usize (by decide)
  simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  iterate 5
    obtain ⟨f1, hf1, _, hf1_le⟩ := fold_m31_ok _
    rw [hf1]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨f2, hf2, _, hf2_le⟩ := fold_m31_ok _
    rw [hf2]; simp only [Aeneas.Std.bind_ok]
    have hb : (Std.U64.wrapping_add f1 f2).val < 2147483647 * 2147483648 := by
      rw [u64_add_val_of_lt] <;> omega
    obtain ⟨r, hr, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_add f1 f2)
    rw [← red1_eq_of_lt _ hb, hr]; try simp only [Aeneas.Std.bind_ok]

/-- Unconditional bare function equality for `Prepared.mul_add`. -/
theorem eq_pin9_Prepared_mul_add :
    AspisV2ProverPin8.aspis_core.field.quintic.Prepared.mul_add =
      AspisV2Prover.aspis_core.field.quintic.Prepared.mul_add := by
  funext self x add
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Prepared.mul_add
    AspisV2Prover.aspis_core.field.quintic.Prepared.mul_add
  rw [fold_eq]
  obtain ⟨a0, ha0, _⟩ := arr5_idx_ok x 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr5_idx_ok x 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr5_idx_ok x 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr5_idx_ok x 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr5_idx_ok x 4#usize (by decide)
  obtain ⟨b0, hb0, _⟩ := arr5_idx_ok self.value 0#usize (by decide)
  obtain ⟨b1, hb1, _⟩ := arr5_idx_ok self.value 1#usize (by decide)
  obtain ⟨b2, hb2, _⟩ := arr5_idx_ok self.value 2#usize (by decide)
  obtain ⟨b3, hb3, _⟩ := arr5_idx_ok self.value 3#usize (by decide)
  obtain ⟨b4, hb4, _⟩ := arr5_idx_ok self.value 4#usize (by decide)
  obtain ⟨d0, hd0, _⟩ := arr5_idx_ok add 0#usize (by decide)
  obtain ⟨d1, hd1, _⟩ := arr5_idx_ok add 1#usize (by decide)
  obtain ⟨d2, hd2, _⟩ := arr5_idx_ok add 2#usize (by decide)
  obtain ⟨d3, hd3, _⟩ := arr5_idx_ok add 3#usize (by decide)
  obtain ⟨d4, hd4, _⟩ := arr5_idx_ok add 4#usize (by decide)
  simp only [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4, hd0, hd1, hd2, hd3, hd4,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  iterate 5
    obtain ⟨f1, hf1, _, hf1_le⟩ := fold_m31_ok _
    rw [hf1]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨f2, hf2, _, hf2_le⟩ := fold_m31_ok _
    rw [hf2]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨r, hr, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_add (Std.U64.wrapping_add f1 f2) _)
    rw [← red1_eq_of_lt _ (add3_u64_lt f1 f2 _ hf1_le hf2_le), hr]; try simp only [Aeneas.Std.bind_ok]

/-- Unconditional bare function equality for `Decic.mul`. -/
theorem eq_pin9_Decic_mul :
    AspisV2ProverPin8.aspis_core.field.decic.Decic.mul =
      AspisV2Prover.aspis_core.field.decic.Decic.mul := by
  funext self rhs
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul
    AspisV2Prover.aspis_core.field.decic.Decic.mul
  have ho64 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul.OFF64 =
      AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF64 := by
    unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul.OFF64
      AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF64
    rw [p_u64_eq]
  have ho128 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul.OFF128 =
      AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF128 := by
    unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul.OFF128
      AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF128
    rw [p_u64_eq]
  have ho64_v : AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF64 = Result.ok 137438953408#u64 := by
    unfold AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF64 AspisV2Prover.aspis_core.field.quintic.P_U64; rfl
  have ho128_v : AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF128 = Result.ok 274877906816#u64 := by
    unfold AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF128 AspisV2Prover.aspis_core.field.quintic.P_U64; rfl
  rw [mul_raw_eq, quintic_add_eq, ho64, ho128, ho64_v, ho128_v]
  obtain ⟨p00, p01, p02, p03, p04, hp0, h00, h01, h02, h03, h04⟩ := mul_raw_bound self.lo rhs.lo
  obtain ⟨p10, p11, p12, p13, p14, hp1, h10, h11, h12, h13, h14⟩ := mul_raw_bound self.hi rhs.hi
  rw [hp0, hp1]; simp only [Aeneas.Std.bind_ok]
  cases hsa : AspisV2Prover.aspis_core.field.quintic.Quintic.add self.lo self.hi with
  | ret sa =>
    simp only [Aeneas.Std.bind_ok]
    cases hsb : AspisV2Prover.aspis_core.field.quintic.Quintic.add rhs.lo rhs.hi with
    | ret sb =>
      simp only [Aeneas.Std.bind_ok]
      obtain ⟨p20, p21, p22, p23, p24, hp2, h20, h21, h22, h23, h24⟩ := mul_raw_bound sa sb
      rw [hp2]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨a0, a1, a2, a3, a4⟩ := arr5_mk_idx p00 p01 p02 p03 p04
      obtain ⟨b0, b1, b2, b3, b4⟩ := arr5_mk_idx p10 p11 p12 p13 p14
      obtain ⟨c0, c1, c2, c3, c4⟩ := arr5_mk_idx p20 p21 p22 p23 p24
      simp only [a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, c0, c1, c2, c3, c4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hlo : ∀ (x y : Std.U64), x.val ≤ 85899345904 → y.val ≤ 85899345904 →
          (Std.U64.wrapping_sub (Std.U64.wrapping_add x 137438953408#u64) y).val < 2147483647 * 2147483648 := by
        intro x y hx hy
        have h1 : (Std.U64.wrapping_add x 137438953408#u64).val = x.val + 137438953408 := by
          rw [u64_add_val_of_lt]; rfl; change x.val + 137438953408 < _; omega
        rw [u64_sub_val_of_le, h1] <;> omega
      have hhi : ∀ (z x y : Std.U64), z.val ≤ 85899345904 → x.val ≤ 85899345904 → y.val ≤ 85899345904 →
          (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add z 274877906816#u64) x) y).val < 2147483647 * 2147483648 := by
        intro z x y hz hx hy
        have h1 : (Std.U64.wrapping_add z 274877906816#u64).val = z.val + 274877906816 := by
          rw [u64_add_val_of_lt]; rfl; change z.val + 274877906816 < _; omega
        have h2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add z 274877906816#u64) x).val = z.val + 274877906816 - x.val := by
          rw [u64_sub_val_of_le, h1]; omega
        rw [u64_sub_val_of_le, h2] <;> omega
      rw [red1_eq_of_lt _ (hlo _ _ h00 h10), red1_eq_of_lt _ (hlo _ _ h01 h11),
          red1_eq_of_lt _ (hlo _ _ h02 h12), red1_eq_of_lt _ (hlo _ _ h03 h13),
          red1_eq_of_lt _ (hlo _ _ h04 h14),
          red1_eq_of_lt _ (hhi _ _ _ h20 h00 h10), red1_eq_of_lt _ (hhi _ _ _ h21 h01 h11),
          red1_eq_of_lt _ (hhi _ _ _ h22 h02 h12), red1_eq_of_lt _ (hhi _ _ _ h23 h03 h13),
          red1_eq_of_lt _ (hhi _ _ _ h24 h04 h14)]
    | vis _ _ => exact bind_vis_eq _ _ _ _
    | div => exact bind_div_eq _ _
  | vis _ _ => exact bind_vis_eq _ _ _ _
  | div => exact bind_div_eq _ _

/-- Unconditional bare function equality for `Decic.mul_add`. -/
theorem eq_pin9_Decic_mul_add :
    AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add =
      AspisV2Prover.aspis_core.field.decic.Decic.mul_add := by
  funext self rhs add
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add
    AspisV2Prover.aspis_core.field.decic.Decic.mul_add
  have ho64 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add.OFF64 =
      AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF64 := by
    unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add.OFF64
      AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF64
    rw [p_u64_eq]
  have ho128 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add.OFF128 =
      AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF128 := by
    unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add.OFF128
      AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF128
    rw [p_u64_eq]
  have ho64_v : AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF64 = Result.ok 137438953408#u64 := by
    unfold AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF64 AspisV2Prover.aspis_core.field.quintic.P_U64; rfl
  have ho128_v : AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF128 = Result.ok 274877906816#u64 := by
    unfold AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF128 AspisV2Prover.aspis_core.field.quintic.P_U64; rfl
  rw [mul_raw_eq, quintic_add_eq, ho64, ho128, ho64_v, ho128_v]
  obtain ⟨p00, p01, p02, p03, p04, hp0, h00, h01, h02, h03, h04⟩ := mul_raw_bound self.lo rhs.lo
  obtain ⟨p10, p11, p12, p13, p14, hp1, h10, h11, h12, h13, h14⟩ := mul_raw_bound self.hi rhs.hi
  rw [hp0, hp1]; simp only [Aeneas.Std.bind_ok]
  cases hsa : AspisV2Prover.aspis_core.field.quintic.Quintic.add self.lo self.hi with
  | ret sa =>
    simp only [Aeneas.Std.bind_ok]
    cases hsb : AspisV2Prover.aspis_core.field.quintic.Quintic.add rhs.lo rhs.hi with
    | ret sb =>
      simp only [Aeneas.Std.bind_ok]
      obtain ⟨p20, p21, p22, p23, p24, hp2, h20, h21, h22, h23, h24⟩ := mul_raw_bound sa sb
      obtain ⟨dl0, hdl0, _⟩ := arr5_idx_ok add.lo 0#usize (by decide)
      obtain ⟨dl1, hdl1, _⟩ := arr5_idx_ok add.lo 1#usize (by decide)
      obtain ⟨dl2, hdl2, _⟩ := arr5_idx_ok add.lo 2#usize (by decide)
      obtain ⟨dl3, hdl3, _⟩ := arr5_idx_ok add.lo 3#usize (by decide)
      obtain ⟨dl4, hdl4, _⟩ := arr5_idx_ok add.lo 4#usize (by decide)
      obtain ⟨dh0, hdh0, _⟩ := arr5_idx_ok add.hi 0#usize (by decide)
      obtain ⟨dh1, hdh1, _⟩ := arr5_idx_ok add.hi 1#usize (by decide)
      obtain ⟨dh2, hdh2, _⟩ := arr5_idx_ok add.hi 2#usize (by decide)
      obtain ⟨dh3, hdh3, _⟩ := arr5_idx_ok add.hi 3#usize (by decide)
      obtain ⟨dh4, hdh4, _⟩ := arr5_idx_ok add.hi 4#usize (by decide)
      rw [hp2]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨a0, a1, a2, a3, a4⟩ := arr5_mk_idx p00 p01 p02 p03 p04
      obtain ⟨b0, b1, b2, b3, b4⟩ := arr5_mk_idx p10 p11 p12 p13 p14
      obtain ⟨c0, c1, c2, c3, c4⟩ := arr5_mk_idx p20 p21 p22 p23 p24
      simp only [a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, c0, c1, c2, c3, c4,
        hdl0, hdl1, hdl2, hdl3, hdl4, hdh0, hdh1, hdh2, hdh3, hdh4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hlo : ∀ (x y : Std.U64) (d : Std.U32), x.val ≤ 85899345904 → y.val ≤ 85899345904 →
          (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_add x 137438953408#u64) y) (UScalar.cast .U64 d)).val < 2147483647 * 2147483648 := by
        intro x y d hx hy
        have hd := cast_u32_u64_le d
        have h1 : (Std.U64.wrapping_add x 137438953408#u64).val = x.val + 137438953408 := by
          rw [u64_add_val_of_lt]; rfl; change x.val + 137438953408 < _; omega
        have h2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add x 137438953408#u64) y).val = x.val + 137438953408 - y.val := by
          rw [u64_sub_val_of_le, h1]; omega
        rw [u64_add_val_of_lt, h2] <;> omega
      have hhi : ∀ (z x y : Std.U64) (d : Std.U32), z.val ≤ 85899345904 → x.val ≤ 85899345904 → y.val ≤ 85899345904 →
          (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add z 274877906816#u64) x) y) (UScalar.cast .U64 d)).val < 2147483647 * 2147483648 := by
        intro z x y d hz hx hy
        have hd := cast_u32_u64_le d
        have h1 : (Std.U64.wrapping_add z 274877906816#u64).val = z.val + 274877906816 := by
          rw [u64_add_val_of_lt]; rfl; change z.val + 274877906816 < _; omega
        have h2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add z 274877906816#u64) x).val = z.val + 274877906816 - x.val := by
          rw [u64_sub_val_of_le, h1]; omega
        have h3 : (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add z 274877906816#u64) x) y).val = z.val + 274877906816 - x.val - y.val := by
          rw [u64_sub_val_of_le, h2]; omega
        rw [u64_add_val_of_lt, h3] <;> omega
      rw [red1_eq_of_lt _ (hlo _ _ dl0 h00 h10), red1_eq_of_lt _ (hlo _ _ dl1 h01 h11),
          red1_eq_of_lt _ (hlo _ _ dl2 h02 h12), red1_eq_of_lt _ (hlo _ _ dl3 h03 h13),
          red1_eq_of_lt _ (hlo _ _ dl4 h04 h14),
          red1_eq_of_lt _ (hhi _ _ _ dh0 h20 h00 h10), red1_eq_of_lt _ (hhi _ _ _ dh1 h21 h01 h11),
          red1_eq_of_lt _ (hhi _ _ _ dh2 h22 h02 h12), red1_eq_of_lt _ (hhi _ _ _ dh3 h23 h03 h13),
          red1_eq_of_lt _ (hhi _ _ _ dh4 h24 h04 h14)]
    | vis _ _ => exact bind_vis_eq _ _ _ _
    | div => exact bind_div_eq _ _
  | vis _ _ => exact bind_vis_eq _ _ _ _
  | div => exact bind_div_eq _ _

/-- Canonical-input refinement for `Quintic.mul_m31`. -/
theorem Quintic_mul_m31_eq_of_lt
    (self : AspisV2Prover.aspis_core.field.quintic.Quintic) (rhs : AspisV2Prover.aspis_core.field.M31)
    (h : ∀ i (hi : i < 5), (self.val[i]?.getD 0#u32).val * rhs.val < 2147483647 * 2147483648) :
    AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31 self rhs =
      AspisV2Prover.aspis_core.field.quintic.Quintic.mul_m31 self rhs := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31
    AspisV2Prover.aspis_core.field.quintic.Quintic.mul_m31
  obtain ⟨a0, ha0, ga0⟩ := arr5_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, ga1⟩ := arr5_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, ga2⟩ := arr5_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, ga3⟩ := arr5_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, ga4⟩ := arr5_idx_ok self 4#usize (by decide)
  simp only [ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hb : ∀ (a : Std.U32), a.val * rhs.val < 2147483647 * 2147483648 →
      (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 rhs)).val < 2147483647 * 2147483648 := by
    intro a ha
    rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    · exact ha
    · rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega
  simp only [UScalar.ofNatCore_val_eq] at ga0 ga1 ga2 ga3 ga4
  have h0 := h 0 (by decide); rw [ga0] at h0
  have h1 := h 1 (by decide); rw [ga1] at h1
  have h2 := h 2 (by decide); rw [ga2] at h2
  have h3 := h 3 (by decide); rw [ga3] at h3
  have h4 := h 4 (by decide); rw [ga4] at h4
  rw [red1_eq_of_lt _ (hb a0 h0), red1_eq_of_lt _ (hb a1 h1), red1_eq_of_lt _ (hb a2 h2),
      red1_eq_of_lt _ (hb a3 h3), red1_eq_of_lt _ (hb a4 h4)]

/-- Unconditional `Quintic.mul_m31` equality whenever `rhs < 2^30`. -/
theorem Quintic_mul_m31_eq_of_rhs_lt
    (self : AspisV2Prover.aspis_core.field.quintic.Quintic) (rhs : AspisV2Prover.aspis_core.field.M31)
    (hrhs : rhs.val ≤ 1073741823) :
    AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31 self rhs =
      AspisV2Prover.aspis_core.field.quintic.Quintic.mul_m31 self rhs := by
  apply Quintic_mul_m31_eq_of_lt
  intro i _
  have hlt := (self.val[i]?.getD 0#u32).hBounds
  change (self.val[i]?.getD 0#u32).val < 4294967296 at hlt
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hlt) hrhs) (by decide)

/-- Canonical-input refinement for `Decic.mul_m31`. -/
theorem Decic_mul_m31_eq_of_lt
    (self : AspisV2Prover.aspis_core.field.decic.Decic) (rhs : AspisV2Prover.aspis_core.field.M31)
    (hlo : ∀ i (hi : i < 5), (self.lo.val[i]?.getD 0#u32).val * rhs.val < 2147483647 * 2147483648)
    (hhi : ∀ i (hi : i < 5), (self.hi.val[i]?.getD 0#u32).val * rhs.val < 2147483647 * 2147483648) :
    AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_m31 self rhs =
      AspisV2Prover.aspis_core.field.decic.Decic.mul_m31 self rhs := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_m31
    AspisV2Prover.aspis_core.field.decic.Decic.mul_m31
  rw [Quintic_mul_m31_eq_of_lt self.lo rhs hlo, Quintic_mul_m31_eq_of_lt self.hi rhs hhi]

/-- Unconditional `Decic.mul_m31` equality whenever `rhs < 2^30`. -/
theorem Decic_mul_m31_eq_of_rhs_lt
    (self : AspisV2Prover.aspis_core.field.decic.Decic) (rhs : AspisV2Prover.aspis_core.field.M31)
    (hrhs : rhs.val ≤ 1073741823) :
    AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_m31 self rhs =
      AspisV2Prover.aspis_core.field.decic.Decic.mul_m31 self rhs := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_m31
    AspisV2Prover.aspis_core.field.decic.Decic.mul_m31
  rw [Quintic_mul_m31_eq_of_rhs_lt self.lo rhs hrhs, Quintic_mul_m31_eq_of_rhs_lt self.hi rhs hrhs]

/-- Unconditional bare function equality for `pack_base4`. -/
theorem eq_pin9_pack_base4 :
    AspisV2ProverPin8.aspis_core.field.quintic.pack_base4 =
      AspisV2Prover.aspis_core.field.quintic.pack_base4 := by
  funext x
  unfold AspisV2ProverPin8.aspis_core.field.quintic.pack_base4
    AspisV2Prover.aspis_core.field.quintic.pack_base4
  cases hx0 : Slice.index_usize x 0#usize with
  | vis _ _ => exact bind_vis_eq _ _ _ _
  | div => exact bind_div_eq _ _
  | ret x0 =>
    simp only [Aeneas.Std.bind_ok]
    cases hx1 : Slice.index_usize x 1#usize with
    | vis _ _ => exact bind_vis_eq _ _ _ _
    | div => exact bind_div_eq _ _
    | ret x1 =>
      simp only [Aeneas.Std.bind_ok]
      cases hx2 : Slice.index_usize x 2#usize with
      | vis _ _ => exact bind_vis_eq _ _ _ _
      | div => exact bind_div_eq _ _
      | ret x2 =>
        simp only [Aeneas.Std.bind_ok]
        cases hx3 : Slice.index_usize x 3#usize with
        | vis _ _ => exact bind_vis_eq _ _ _ _
        | div => exact bind_div_eq _ _
        | ret x3 =>
          simp only [Aeneas.Std.bind_ok]
          obtain ⟨a00, ha00, _⟩ := arr5_idx_ok x0 0#usize (by decide)
          obtain ⟨a01, ha01, _⟩ := arr5_idx_ok x0 1#usize (by decide)
          obtain ⟨a02, ha02, _⟩ := arr5_idx_ok x0 2#usize (by decide)
          obtain ⟨a03, ha03, _⟩ := arr5_idx_ok x0 3#usize (by decide)
          obtain ⟨a04, ha04, _⟩ := arr5_idx_ok x0 4#usize (by decide)
          obtain ⟨a10, ha10, _⟩ := arr5_idx_ok x1 0#usize (by decide)
          obtain ⟨a11, ha11, _⟩ := arr5_idx_ok x1 1#usize (by decide)
          obtain ⟨a12, ha12, _⟩ := arr5_idx_ok x1 2#usize (by decide)
          obtain ⟨a13, ha13, _⟩ := arr5_idx_ok x1 3#usize (by decide)
          obtain ⟨a14, ha14, _⟩ := arr5_idx_ok x1 4#usize (by decide)
          obtain ⟨a20, ha20, _⟩ := arr5_idx_ok x2 0#usize (by decide)
          obtain ⟨a21, ha21, _⟩ := arr5_idx_ok x2 1#usize (by decide)
          obtain ⟨a22, ha22, _⟩ := arr5_idx_ok x2 2#usize (by decide)
          obtain ⟨a23, ha23, _⟩ := arr5_idx_ok x2 3#usize (by decide)
          obtain ⟨a24, ha24, _⟩ := arr5_idx_ok x2 4#usize (by decide)
          obtain ⟨a30, ha30, _⟩ := arr5_idx_ok x3 0#usize (by decide)
          obtain ⟨a31, ha31, _⟩ := arr5_idx_ok x3 1#usize (by decide)
          obtain ⟨a32, ha32, _⟩ := arr5_idx_ok x3 2#usize (by decide)
          obtain ⟨a33, ha33, _⟩ := arr5_idx_ok x3 3#usize (by decide)
          obtain ⟨a34, ha34, _⟩ := arr5_idx_ok x3 4#usize (by decide)
          simp only [ha00, ha01, ha02, ha03, ha04, ha10, ha11, ha12, ha13, ha14,
            ha20, ha21, ha22, ha23, ha24, ha30, ha31, ha32, ha33, ha34,
            Aeneas.Std.lift, Aeneas.Std.bind_ok]
          have c00 := cast_u32_u64_le a00; have c01 := cast_u32_u64_le a01
          have c02 := cast_u32_u64_le a02; have c03 := cast_u32_u64_le a03; have c04 := cast_u32_u64_le a04
          have c10 := cast_u32_u64_le a10; have c11 := cast_u32_u64_le a11
          have c12 := cast_u32_u64_le a12; have c13 := cast_u32_u64_le a13; have c14 := cast_u32_u64_le a14
          have c20 := cast_u32_u64_le a20; have c21 := cast_u32_u64_le a21
          have c22 := cast_u32_u64_le a22; have c23 := cast_u32_u64_le a23; have c24 := cast_u32_u64_le a24
          have c30 := cast_u32_u64_le a30; have c31 := cast_u32_u64_le a31
          have c32 := cast_u32_u64_le a32; have c33 := cast_u32_u64_le a33; have c34 := cast_u32_u64_le a34
          set t0 := Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a14) (UScalar.cast .U64 a23)) (UScalar.cast .U64 a32)
          set t1 := Std.U64.wrapping_add (UScalar.cast .U64 a24) (UScalar.cast .U64 a33)
          have ht0 : t0.val ≤ 3 * 4294967295 := by
            dsimp only [t0]
            rw [u64_add_val_of_lt, u64_add_val_of_lt] <;> try omega
            rw [u64_add_val_of_lt] <;> omega
          have ht1 : t1.val ≤ 2 * 4294967295 := by
            dsimp only [t1]
            rw [u64_add_val_of_lt] <;> omega
          rw [red1_eq_of_lt _ (by
                have hm : (Std.U64.wrapping_mul 6#u64 t0).val ≤ 18 * 4294967295 := by
                  rw [u64_mul_val_of_lt]; change 6 * t0.val ≤ _; omega; change 6 * t0.val < _; omega
                rw [u64_add_val_of_lt] <;> omega),
              red1_eq_of_lt _ (by
                have h1 : (Std.U64.wrapping_add (UScalar.cast .U64 a01) (UScalar.cast .U64 a10)).val ≤ 2 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h2 : (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a01) (UScalar.cast .U64 a10)) t0).val ≤ 5 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h3 : (Std.U64.wrapping_mul 6#u64 t1).val ≤ 12 * 4294967295 := by rw [u64_mul_val_of_lt]; change 6 * t1.val ≤ _; omega; change 6 * t1.val < _; omega
                rw [u64_add_val_of_lt] <;> omega),
              red1_eq_of_lt _ (by
                have h1 : (Std.U64.wrapping_add (UScalar.cast .U64 a02) (UScalar.cast .U64 a11)).val ≤ 2 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h2 : (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a02) (UScalar.cast .U64 a11)) (UScalar.cast .U64 a20)).val ≤ 3 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h3 : (Std.U64.wrapping_add (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a02) (UScalar.cast .U64 a11)) (UScalar.cast .U64 a20)) t1).val ≤ 5 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h4 : (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 a34)).val ≤ 6 * 4294967295 := by rw [u64_mul_val_of_lt]; change 6 * _ ≤ _; omega; change 6 * _ < _; omega
                rw [u64_add_val_of_lt] <;> omega),
              red1_eq_of_lt _ (by
                have h1 : (Std.U64.wrapping_add (UScalar.cast .U64 a03) (UScalar.cast .U64 a12)).val ≤ 2 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h2 : (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a03) (UScalar.cast .U64 a12)) (UScalar.cast .U64 a21)).val ≤ 3 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h3 : (Std.U64.wrapping_add (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a03) (UScalar.cast .U64 a12)) (UScalar.cast .U64 a21)) (UScalar.cast .U64 a30)).val ≤ 4 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                rw [u64_add_val_of_lt] <;> omega),
              red1_eq_of_lt _ (by
                have h1 : (Std.U64.wrapping_add (UScalar.cast .U64 a04) (UScalar.cast .U64 a13)).val ≤ 2 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h2 : (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a04) (UScalar.cast .U64 a13)) (UScalar.cast .U64 a22)).val ≤ 3 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                rw [u64_add_val_of_lt] <;> omega)]

/-- Unconditional bare function equality for `frob_apply`, plus canonical output guarantee. -/
theorem eq_pin9_frob_apply :
    AspisV2ProverPin8.aspis_core.field.quintic.frob_apply =
      AspisV2Prover.aspis_core.field.quintic.frob_apply := by
  funext a mat
  unfold AspisV2ProverPin8.aspis_core.field.quintic.frob_apply
    AspisV2Prover.aspis_core.field.quintic.frob_apply
  rw [fold_eq]
  obtain ⟨a0, ha0, _⟩ := arr5_idx_ok a 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr5_idx_ok a 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr5_idx_ok a 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr5_idx_ok a 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr5_idx_ok a 4#usize (by decide)
  have m_ok : ∀ (k : Usize), k.val < 4 → ∃ row, Array.index_usize mat k = Result.ok row := by
    intro k hk; have hlt : k.val < mat.val.length := by rw [mat.property]; exact hk
    exact ⟨mat.val[k.val], by simp [Array.index_usize, List.getElem?_eq_getElem hlt]⟩
  obtain ⟨m0, hm0⟩ := m_ok 0#usize (by decide)
  obtain ⟨m1, hm1⟩ := m_ok 1#usize (by decide)
  obtain ⟨m2, hm2⟩ := m_ok 2#usize (by decide)
  obtain ⟨m3, hm3⟩ := m_ok 3#usize (by decide)
  obtain ⟨m00, hm00, _⟩ := arr5_idx_ok m0 0#usize (by decide); obtain ⟨m01, hm01, _⟩ := arr5_idx_ok m0 1#usize (by decide)
  obtain ⟨m02, hm02, _⟩ := arr5_idx_ok m0 2#usize (by decide); obtain ⟨m03, hm03, _⟩ := arr5_idx_ok m0 3#usize (by decide)
  obtain ⟨m04, hm04, _⟩ := arr5_idx_ok m0 4#usize (by decide)
  obtain ⟨m10, hm10, _⟩ := arr5_idx_ok m1 0#usize (by decide); obtain ⟨m11, hm11, _⟩ := arr5_idx_ok m1 1#usize (by decide)
  obtain ⟨m12, hm12, _⟩ := arr5_idx_ok m1 2#usize (by decide); obtain ⟨m13, hm13, _⟩ := arr5_idx_ok m1 3#usize (by decide)
  obtain ⟨m14, hm14, _⟩ := arr5_idx_ok m1 4#usize (by decide)
  obtain ⟨m20, hm20, _⟩ := arr5_idx_ok m2 0#usize (by decide); obtain ⟨m21, hm21, _⟩ := arr5_idx_ok m2 1#usize (by decide)
  obtain ⟨m22, hm22, _⟩ := arr5_idx_ok m2 2#usize (by decide); obtain ⟨m23, hm23, _⟩ := arr5_idx_ok m2 3#usize (by decide)
  obtain ⟨m24, hm24, _⟩ := arr5_idx_ok m2 4#usize (by decide)
  obtain ⟨m30, hm30, _⟩ := arr5_idx_ok m3 0#usize (by decide); obtain ⟨m31, hm31, _⟩ := arr5_idx_ok m3 1#usize (by decide)
  obtain ⟨m32, hm32, _⟩ := arr5_idx_ok m3 2#usize (by decide); obtain ⟨m33, hm33, _⟩ := arr5_idx_ok m3 3#usize (by decide)
  obtain ⟨m34, hm34, _⟩ := arr5_idx_ok m3 4#usize (by decide)
  have c0 := cast_u32_u64_le a0
  simp only [ha0, ha1, ha2, ha3, ha4, hm0, hm1, hm2, hm3,
    hm00, hm01, hm02, hm03, hm04, hm10, hm11, hm12, hm13, hm14,
    hm20, hm21, hm22, hm23, hm24, hm30, hm31, hm32, hm33, hm34,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨s0, hs0, _, hs0_le⟩ := fold_m31_ok _; rw [hs0]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s1, hs1, _, hs1_le⟩ := fold_m31_ok _; rw [hs1]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s2, hs2, _, hs2_le⟩ := fold_m31_ok _; rw [hs2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s3, hs3, _, hs3_le⟩ := fold_m31_ok _; rw [hs3]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s4, hs4, _, hs4_le⟩ := fold_m31_ok _; rw [hs4]; simp only [Aeneas.Std.bind_ok]
  rw [red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
      red1_eq_of_lt s1 (by omega), red1_eq_of_lt s2 (by omega),
      red1_eq_of_lt s3 (by omega), red1_eq_of_lt s4 (by omega)]

/-- Canonical-input refinement for `m31_mul_fast` (preserving `< P`). -/
theorem m31_mul_fast_eq_and_canon (a b : AspisV2Prover.aspis_core.field.M31)
    (ha : a.val < 2147483647) (hb : b.val < 2147483647) :
    ∃ z : AspisV2Prover.aspis_core.field.M31,
      AspisV2ProverPin8.aspis_core.field.quintic.m31_mul_fast a b = Result.ok z ∧
      AspisV2Prover.aspis_core.field.quintic.m31_mul_fast a b = Result.ok z ∧
      z.val < 2147483647 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_mul_fast
    AspisV2Prover.aspis_core.field.quintic.m31_mul_fast
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hm : (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val < 2147483647 * 2147483648 := by
    rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (by decide)
    · rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (by decide)
  obtain ⟨z, hz, _, hzc⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  refine ⟨z, by simp only [hz, Aeneas.Std.bind_ok], by simp only [← red1_eq_of_lt _ hm, hz, Aeneas.Std.bind_ok], hzc⟩

theorem m31_sqn_eq_and_canon (a : AspisV2Prover.aspis_core.field.M31) (n : Usize)
    (ha : a.val < 2147483647) :
    ∃ z : AspisV2Prover.aspis_core.field.M31,
      AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn a n = Result.ok z ∧
      AspisV2Prover.aspis_core.field.quintic.m31_sqn a n = Result.ok z ∧
      z.val < 2147483647 := by
  have hloop : ∀ (k : ℕ) (x : AspisV2Prover.aspis_core.field.M31) (i : Usize),
      n.val - i.val = k → x.val < 2147483647 →
      ∃ z, AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop x n i = Result.ok z ∧
        AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop x n i = Result.ok z ∧
        z.val < 2147483647 := by
    intro k
    induction k with
    | zero =>
      intro x i hni hx
      have hge : ¬ i < n := Nat.not_lt.mpr (by omega)
      refine ⟨x, ?_, ?_, hx⟩
      · unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop; rw [loop]
        simp only [AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
      · unfold AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop; rw [loop]
        simp only [AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    | succ k ih =>
      intro x i hni hx
      have hlt : i < n := by change i.val < n.val; omega
      obtain ⟨y, hy9, hy7, hyc⟩ := m31_mul_fast_eq_and_canon x x hx hx
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, UScalar.ofNatCore_val_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) n.hBounds)
      obtain ⟨z, hz9, hz7, hzc⟩ := ih y (Usize.wrapping_add i 1#usize) (by omega) hyc
      refine ⟨z, ?_, ?_, hzc⟩
      · have hstep : AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop.body n x i =
            Result.ok (ControlFlow.cont (y, Usize.wrapping_add i 1#usize)) := by
          unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop.body
          simp only [hlt, ↓reduceIte, hy9, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop; rw [loop]
        simp only [hstep, Aeneas.Std.bind_ok]; exact hz9
      · have hstep : AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop.body n x i =
            Result.ok (ControlFlow.cont (y, Usize.wrapping_add i 1#usize)) := by
          unfold AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop.body
          simp only [hlt, ↓reduceIte, hy7, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        unfold AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop; rw [loop]
        simp only [hstep, Aeneas.Std.bind_ok]; exact hz7
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn AspisV2Prover.aspis_core.field.quintic.m31_sqn
  exact hloop n.val a 0#usize (by simp) ha

theorem m31_inv_eq_and_canon (x : AspisV2Prover.aspis_core.field.M31) (hx : x.val < 2147483647) :
    ∃ z : AspisV2Prover.aspis_core.field.M31,
      AspisV2ProverPin8.aspis_core.field.quintic.m31_inv x = Result.ok z ∧
      AspisV2Prover.aspis_core.field.quintic.m31_inv x = Result.ok z ∧
      z.val < 2147483647 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_inv AspisV2Prover.aspis_core.field.quintic.m31_inv
  obtain ⟨a1, ha19, ha17, ca1⟩ := m31_mul_fast_eq_and_canon x x hx hx
  obtain ⟨x2, hx29, hx27, cx2⟩ := m31_mul_fast_eq_and_canon a1 x ca1 hx
  obtain ⟨a2, ha29, ha27, ca2⟩ := m31_mul_fast_eq_and_canon x2 x2 cx2 cx2
  obtain ⟨x3, hx39, hx37, cx3⟩ := m31_mul_fast_eq_and_canon a2 x ca2 hx
  obtain ⟨s3, hs39, hs37, cs3⟩ := m31_sqn_eq_and_canon x3 3#usize cx3
  obtain ⟨x6, hx69, hx67, cx6⟩ := m31_mul_fast_eq_and_canon s3 x3 cs3 cx3
  obtain ⟨s6, hs69, hs67, cs6⟩ := m31_sqn_eq_and_canon x6 6#usize cx6
  obtain ⟨x12, hx129, hx127, cx12⟩ := m31_mul_fast_eq_and_canon s6 x6 cs6 cx6
  obtain ⟨s12, hs129, hs127, cs12⟩ := m31_sqn_eq_and_canon x12 3#usize cx12
  obtain ⟨x15, hx159, hx157, cx15⟩ := m31_mul_fast_eq_and_canon s12 x3 cs12 cx3
  obtain ⟨s15, hs159, hs157, cs15⟩ := m31_sqn_eq_and_canon x15 14#usize cx15
  obtain ⟨s12_2, hs12_29, hs12_27, cs12_2⟩ := m31_sqn_eq_and_canon x12 2#usize cx12
  obtain ⟨x14, hx149, hx147, cx14⟩ := m31_mul_fast_eq_and_canon s12_2 x2 cs12_2 cx2
  obtain ⟨x29, hx299, hx297, cx29⟩ := m31_mul_fast_eq_and_canon s15 x14 cs15 cx14
  obtain ⟨s29, hs299, hs297, cs29⟩ := m31_sqn_eq_and_canon x29 2#usize cx29
  obtain ⟨res, hr9, hr7, cres⟩ := m31_mul_fast_eq_and_canon s29 x cs29 hx
  refine ⟨res, ?_, ?_, cres⟩
  · simp only [ha19, hx29, ha29, hx39, hs39, hx69, hs69, hx129, hs129, hx159,
      hs159, hs12_29, hx149, hx299, hs299, hr9, Aeneas.Std.bind_ok]
  · simp only [ha17, hx27, ha27, hx37, hs37, hx67, hs67, hx127, hs127, hx157,
      hs157, hs12_27, hx147, hx297, hs297, hr7, Aeneas.Std.bind_ok]

/-- `Quintic.mul` always returns a canonical `Quintic` (every limb `< P`). -/
theorem Quintic_mul_canon (a b : AspisV2Prover.aspis_core.field.quintic.Quintic) :
    ∃ q, AspisV2Prover.aspis_core.field.quintic.Quintic.mul a b = Result.ok q ∧
      ∀ i (hi : i < 5), (q.val[i]?.getD 0#u32).val < 2147483647 := by
  rw [← eq_pin9_Quintic_mul]
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul
  rw [mul_raw_eq]
  obtain ⟨r0, r1, r2, r3, r4, hr, _⟩ := mul_raw_bound a b
  rw [hr]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨i0, i1, i2, i3, i4⟩ := arr5_mk_idx r0 r1 r2 r3 r4
  rw [i0, i1, i2, i3, i4]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨z0, hz0, _, cz0⟩ := red1_pin9_ok r0
  obtain ⟨z1, hz1, _, cz1⟩ := red1_pin9_ok r1
  obtain ⟨z2, hz2, _, cz2⟩ := red1_pin9_ok r2
  obtain ⟨z3, hz3, _, cz3⟩ := red1_pin9_ok r3
  obtain ⟨z4, hz4, _, cz4⟩ := red1_pin9_ok r4
  rw [hz0, hz1, hz2, hz3, hz4]; simp only [Aeneas.Std.bind_ok]
  refine ⟨Array.make 5#usize [z0, z1, z2, z3, z4], rfl, ?_⟩
  intro i hi
  match i with
  | 0 => exact cz0
  | 1 => exact cz1
  | 2 => exact cz2
  | 3 => exact cz3
  | 4 => exact cz4

/-- Unconditional bare function equality for `inv_f`. -/
theorem eq_pin9_inv_f :
    AspisV2ProverPin8.aspis_core.field.quintic.inv_f =
      AspisV2Prover.aspis_core.field.quintic.inv_f := by
  funext x
  unfold AspisV2ProverPin8.aspis_core.field.quintic.inv_f AspisV2Prover.aspis_core.field.quintic.inv_f
  have hzero : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ZERO = AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO := by
    unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO; rfl
  have heq : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq =
      AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq := by
    unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq
      AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq; rfl
  have hf1 : AspisV2ProverPin8.aspis_core.field.quintic.FROB1 = AspisV2Prover.aspis_core.field.quintic.FROB1 := by
    unfold AspisV2ProverPin8.aspis_core.field.quintic.FROB1 AspisV2Prover.aspis_core.field.quintic.FROB1; rfl
  have hf2 : AspisV2ProverPin8.aspis_core.field.quintic.FROB2 = AspisV2Prover.aspis_core.field.quintic.FROB2 := by
    unfold AspisV2ProverPin8.aspis_core.field.quintic.FROB2 AspisV2Prover.aspis_core.field.quintic.FROB2; rfl
  rw [hzero, heq, hf1, hf2, eq_pin9_frob_apply, eq_pin9_Quintic_mul, fold_eq]
  cases hc : AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq x
      AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO with
  | vis _ _ => exact bind_vis_eq _ _ _ _
  | div => exact bind_div_eq _ _
  | ret b =>
    simp only [Aeneas.Std.bind_ok]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ht1 : AspisV2Prover.aspis_core.field.quintic.frob_apply x AspisV2Prover.aspis_core.field.quintic.FROB1 with
      | vis _ _ => exact bind_vis_eq _ _ _ _
      | div => exact bind_div_eq _ _
      | ret t1 =>
        simp only [Aeneas.Std.bind_ok]
        cases ht2 : AspisV2Prover.aspis_core.field.quintic.frob_apply x AspisV2Prover.aspis_core.field.quintic.FROB2 with
        | vis _ _ => exact bind_vis_eq _ _ _ _
        | div => exact bind_div_eq _ _
        | ret t2 =>
          simp only [Aeneas.Std.bind_ok]
          obtain ⟨a, ha, _⟩ := Quintic_mul_canon t1 t2
          rw [ha]; simp only [Aeneas.Std.bind_ok]
          cases hb : AspisV2Prover.aspis_core.field.quintic.frob_apply a AspisV2Prover.aspis_core.field.quintic.FROB2 with
          | vis _ _ => exact bind_vis_eq _ _ _ _
          | div => exact bind_div_eq _ _
          | ret b =>
            simp only [Aeneas.Std.bind_ok]
            obtain ⟨adj, hadj, cadj⟩ := Quintic_mul_canon a b
            rw [hadj]; simp only [Aeneas.Std.bind_ok]
            obtain ⟨x0, hx0, _⟩ := arr5_idx_ok x 0#usize (by decide)
            obtain ⟨x1, hx1, _⟩ := arr5_idx_ok x 1#usize (by decide)
            obtain ⟨x2, hx2, _⟩ := arr5_idx_ok x 2#usize (by decide)
            obtain ⟨x3, hx3, _⟩ := arr5_idx_ok x 3#usize (by decide)
            obtain ⟨x4, hx4, _⟩ := arr5_idx_ok x 4#usize (by decide)
            obtain ⟨d0, hd0, _⟩ := arr5_idx_ok adj 0#usize (by decide)
            obtain ⟨d1, hd1, _⟩ := arr5_idx_ok adj 1#usize (by decide)
            obtain ⟨d2, hd2, _⟩ := arr5_idx_ok adj 2#usize (by decide)
            obtain ⟨d3, hd3, _⟩ := arr5_idx_ok adj 3#usize (by decide)
            obtain ⟨d4, hd4, _⟩ := arr5_idx_ok adj 4#usize (by decide)
            simp only [hx0, hx1, hx2, hx3, hx4, hd0, hd1, hd2, hd3, hd4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
            obtain ⟨fc0, hfc0, _, hfc0_le⟩ := fold_m31_ok _
            rw [hfc0]; simp only [Aeneas.Std.bind_ok]
            obtain ⟨fc5, hfc5, _, hfc5_le⟩ := fold_m31_ok _
            rw [hfc5]; simp only [Aeneas.Std.bind_ok]
            have hnb : (Std.U64.wrapping_add fc0 (Std.U64.wrapping_mul 6#u64 fc5)).val < 2147483647 * 2147483648 := by
              rw [u64_add_val_of_lt, u64_mul_val_of_lt]
              · change fc0.val + 6 * fc5.val < _; omega
              · change 6 * fc5.val < _; omega
              · rw [u64_mul_val_of_lt]; change fc0.val + 6 * fc5.val < _; omega; change 6 * fc5.val < _; omega
            obtain ⟨norm, hnorm9, _, cnorm⟩ := red1_pin9_ok (Std.U64.wrapping_add fc0 (Std.U64.wrapping_mul 6#u64 fc5))
            rw [← red1_eq_of_lt _ hnb, hnorm9]; simp only [Aeneas.Std.bind_ok]
            obtain ⟨ninv, hninv9, hninv7, cninv⟩ := m31_inv_eq_and_canon norm cnorm
            rw [hninv9, hninv7]; simp only [Aeneas.Std.bind_ok]
            rw [Quintic_mul_m31_eq_of_lt adj ninv (fun i hi => by
              have h1 := cadj i hi
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt cninv)) (by decide))]
    · simp only [↓reduceIte]

/-- `Quintic.pow5` always returns a canonical `Quintic` (every limb `< P`). -/
theorem Quintic_pow5_canon (a : AspisV2Prover.aspis_core.field.quintic.Quintic) :
    ∃ q, AspisV2Prover.aspis_core.field.quintic.Quintic.pow5 a = Result.ok q ∧
      ∀ i (hi : i < 5), (q.val[i]?.getD 0#u32).val < 2147483647 := by
  unfold AspisV2Prover.aspis_core.field.quintic.Quintic.pow5
  have hsq : ∀ x, ∃ y, AspisV2Prover.aspis_core.field.quintic.Quintic.square x = Result.ok y := by
    intro x
    rw [← eq_pin9_Quintic_square]
    unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.square
    rw [fold_eq]
    obtain ⟨a0, ha0, _⟩ := arr5_idx_ok x 0#usize (by decide)
    obtain ⟨a1, ha1, _⟩ := arr5_idx_ok x 1#usize (by decide)
    obtain ⟨a2, ha2, _⟩ := arr5_idx_ok x 2#usize (by decide)
    obtain ⟨a3, ha3, _⟩ := arr5_idx_ok x 3#usize (by decide)
    obtain ⟨a4, ha4, _⟩ := arr5_idx_ok x 4#usize (by decide)
    simp only [ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    obtain ⟨_, hc5, _, _⟩ := fold_m31_ok _; rw [hc5]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hc6, _, _⟩ := fold_m31_ok _; rw [hc6]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hc7, _, _⟩ := fold_m31_ok _; rw [hc7]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hc8, _, _⟩ := fold_m31_ok _; rw [hc8]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hf0, _, _⟩ := fold_m31_ok _; rw [hf0]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hr0, _, _⟩ := red1_pin9_ok _; rw [hr0]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hf1, _, _⟩ := fold_m31_ok _; rw [hf1]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hr1, _, _⟩ := red1_pin9_ok _; rw [hr1]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hf2, _, _⟩ := fold_m31_ok _; rw [hf2]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hr2, _, _⟩ := red1_pin9_ok _; rw [hr2]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hf3, _, _⟩ := fold_m31_ok _; rw [hf3]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hr3, _, _⟩ := red1_pin9_ok _; rw [hr3]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hf4a, _, _⟩ := fold_m31_ok _; rw [hf4a]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hf4, _, _⟩ := fold_m31_ok _; rw [hf4]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨_, hr4, _, _⟩ := red1_pin9_ok _; rw [hr4]; simp only [Aeneas.Std.bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hsq a
  obtain ⟨q, hq⟩ := hsq s
  rw [hs, Aeneas.Std.bind_ok, hq, Aeneas.Std.bind_ok]
  exact Quintic_mul_canon q a

#print axioms eq_pin9_red_u64
#print axioms red1_eq_of_lt
#print axioms eq_pin9_Quintic_mul
#print axioms eq_pin9_Quintic_mul_add
#print axioms eq_pin9_Quintic_square
#print axioms eq_pin9_Prepared_new
#print axioms eq_pin9_Prepared_mul
#print axioms eq_pin9_Prepared_mul_add
#print axioms eq_pin9_Decic_mul
#print axioms eq_pin9_Decic_mul_add
#print axioms eq_pin9_pack_base4
#print axioms eq_pin9_frob_apply
#print axioms eq_pin9_inv_f
#print axioms Quintic_mul_m31_eq_of_lt
#print axioms Quintic_mul_m31_eq_of_rhs_lt
#print axioms Decic_mul_m31_eq_of_lt
#print axioms Decic_mul_m31_eq_of_rhs_lt
#print axioms Quintic_pow5_canon

end V2.NKWallet.Arith.Pin9ProverArith
