import nkrefine.FoldpinVerifyCanon

/-!
# V2-FOLDPIN Verifier Row/OOD Helper Equalities (`FoldpinVerifyRows`)

Proves canonical-input equalities (between `AspisV2Pin8` with FOLDPIN A+B+C and
V2-PIN-7 `AspisV2`) and canonical-output preservation for:
- `Quintic.mul_m31`, `Decic.mul_m31`, `PointWeightsF5W24.at_table_g`, `inv_f`;
- `wide_round_f5`, `read_row`, `read_rows`;
- `circle_point_from_param_f`, `sample_ood_f_simul`.
-/

namespace V2.NKRefine.FoldpinVerifyRows

open Aeneas Aeneas.Std
open V2.NKRefine.Pin9VerifierArith
open V2.NKRefine.FoldpinWeights
open V2.NKRefine.FoldpinStatement
open V2.NKRefine.VerifierLeaf
open V2.NKRefine.FoldpinVerifyCanon hiding Q D M31 Prep QCP DD

set_option maxHeartbeats 150000
set_option maxRecDepth 4096

private theorem result_bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (hxy : (x >>= f) = Result.ok y) : ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases hx : x with
  | vis _ _ => rw [hx, Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
  | div => rw [hx, Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
  | ret a => rw [hx, Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩

private theorem lift_step_inv {α β : Type} (e : α) (f : α → Result β) (y : β)
    (h : (Aeneas.Std.lift e >>= f) = Result.ok y) :
    ∃ x, x = e ∧ f x = Result.ok y :=
  ⟨e, rfl, by simpa only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok] using h⟩

theorem bind_eq_and_post {α β : Type} (m : Result α) {k1 k2 : α → Result β} {Q : β → Prop}
    (h : ∀ x, m = Result.ok x → k1 x = k2 x ∧ (∀ y, k2 x = Result.ok y → Q y)) :
    (m >>= k1) = (m >>= k2) ∧ (∀ y, (m >>= k2) = Result.ok y → Q y) := by
  cases hm : m with
  | vis e k =>
    refine ⟨by simp only [Bind.bind, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r,
      fun y hy => by rw [Aeneas.Std.bind_tc_vis] at hy; exact absurd hy (Ne.symm Aeneas.Std.ok_not_vis)⟩
  | div =>
    refine ⟨by simp only [Bind.bind, Aeneas.Std.bind_div],
      fun y hy => by rw [Aeneas.Std.bind_tc_div] at hy; exact absurd hy (Ne.symm Aeneas.Std.ok_not_div)⟩
  | ret x =>
    simp only [Aeneas.Std.bind_tc_ok]
    exact h x hm

theorem bind_assoc_tc {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x with
  | vis e k => simp only [Bind.bind, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r
  | div => simp only [Aeneas.Std.bind_tc_div]
  | ret a => simp only [Aeneas.Std.bind_tc_ok]

theorem bind_assoc_local {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    (Aeneas.Std.bind x f >>= g) = (x >>= fun a => f a >>= g) := by
  cases x with
  | vis e k => simp only [Bind.bind, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r
  | div => simp only [Bind.bind, Aeneas.Std.bind_div]
  | ret a => simp only [Bind.bind, Aeneas.Std.bind_ok]

theorem bind_lift_eq_post {α β : Type} (e : α) {k1 k2 : α → Result β} {Q : β → Prop}
    (h : ∀ x, x = e → k1 x = k2 x ∧ (∀ y, k2 x = Result.ok y → Q y)) :
    (lift e >>= k1) = (lift e >>= k2) ∧ (∀ y, (lift e >>= k2) = Result.ok y → Q y) := by
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok]
  exact h e rfl

private theorem usize_numBits_ge32 : 32 ≤ UScalarTy.Usize.numBits := by
  change 32 ≤ System.Platform.numBits
  have h := System.Platform.numBits_eq; rcases h with h | h <;> omega

private theorem usize_add_val (a b : Usize) (h : a.val + b.val < 4294967296) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Std.Usize.wrapping_add_val_eq, UScalar.size_def]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) usize_numBits_ge32)
  exact Nat.mod_eq_of_lt (by omega)

private theorem arr_idx_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x, Array.index_usize a i = Result.ok x ∧ a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], by simp [Array.index_usize, List.getElem?_eq_getElem hlt], List.getElem?_eq_getElem hlt⟩

private theorem arr_update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = Result.ok a' ∧
      a'.val[i.val]? = some v ∧
      (∀ k, k ≠ i.val → a'.val[k]? = a.val[k]?) := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Array.from (a.val.set i.val v) (by rw [List.length_set, a.property]), ?_, ?_, ?_⟩
  · simp [Array.update, List.getElem?_eq_getElem hlt]
  · simp [List.getElem?_set_self hlt]
  · intro k hk; simp [List.getElem?_set_ne (Ne.symm hk)]

private theorem arr_repeat_getElem? {α : Type} (n : Usize) (v : α) (i : ℕ) (hi : i < n.val) :
    (Array.repeat n v).val[i]? = some v := by
  simp [Array.repeat, List.getElem?_replicate, hi]

private theorem u32_or_add1_high_zero (x : Std.U32)
    (h : ((x ||| core.num.U32.wrapping_add x 1#u32) &&& 2147483648#u32) = 0#u32) :
    x.val < 2147483647 := by
  have hbv : (((x.bv ||| (x.bv + 1#32)) &&& 2147483648#32) = 0#32) := by
    have := congrArg UScalar.bv h; exact this
  have hbit : (((x.bv ||| (x.bv + 1#32)) &&& 2147483648#32).getLsbD 31) = false := by
    rw [hbv]; decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hbit
  have h31 : (2147483648#32 : BitVec 32).getLsbD 31 = true := by decide
  rw [h31, Bool.and_true, Bool.or_eq_false_iff] at hbit
  have hlt1 : x.bv.toNat < 2147483648 := by
    have hb := BitVec.getLsbD_eq_getElem (x := x.bv) (i := 31) (by decide)
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq] at hb
    have hlt32 : x.bv.toNat < 4294967296 := x.bv.isLt
    have h0 := hbit.1; rw [hb] at h0; simp only [decide_eq_false_iff_not] at h0; omega
  have hlt2 : (x.bv + 1#32).toNat < 2147483648 := by
    have hb := BitVec.getLsbD_eq_getElem (x := x.bv + 1#32) (i := 31) (by decide)
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq] at hb
    have hlt32 : (x.bv + 1#32).toNat < 4294967296 := (x.bv + 1#32).isLt
    have h0 := hbit.2; rw [hb] at h0; simp only [decide_eq_false_iff_not] at h0; omega
  have hadd : (x.bv + 1#32).toNat = x.bv.toNat + 1 := by
    rw [BitVec.toNat_add]; change (x.bv.toNat + 1) % 4294967296 = x.bv.toNat + 1; omega
  change x.bv.toNat < 2147483647; omega

private theorem u32_or_high_zero {a b : Std.U32}
    (h : ((a ||| b) &&& 2147483648#u32) = 0#u32) :
    (a &&& 2147483648#u32) = 0#u32 ∧ (b &&& 2147483648#u32) = 0#u32 := by
  have hbv : ((a.bv ||| b.bv) &&& 2147483648#32) = 0#32 := congrArg UScalar.bv h
  have h31 : ∀ (u : BitVec 32), (u &&& 2147483648#32) = 0#32 ↔ u.getLsbD 31 = false := by
    intro u; constructor
    · intro hu; have := congrArg (fun v => v.getLsbD 31) hu; simpa [BitVec.getLsbD_and] using this
    · intro hu; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi31 : i = 31
      · subst hi31; rw [BitVec.getLsbD_eq_getElem hi] at hu; simp [hu]
      · have hz : (2147483648#32 : BitVec 32).getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
          change Nat.testBit (2 ^ 31) i = false
          rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hi31)
        simp [hz]
  have hor := (h31 (a.bv ||| b.bv)).mp hbv
  rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hor
  exact ⟨UScalar.val_eq_imp _ _ (by change (a.bv &&& 2147483648#32).toNat = (0#32 : BitVec 32).toNat; rw [(h31 a.bv).mpr hor.1]),
         UScalar.val_eq_imp _ _ (by change (b.bv &&& 2147483648#32).toNat = (0#32 : BitVec 32).toNat; rw [(h31 b.bv).mpr hor.2])⟩

/-! ## Section 1: `mul_m31`, `at_table_g`, and `inv_f` canonical outputs -/

def CanonQCP (pt : QCP) : Prop := CanonF pt.x ∧ CanonF pt.y

def CanonArrQCP {n : Usize} (a : Array QCP n) : Prop :=
  ∀ i < n.val, ∀ pt, a.val[i]? = some pt → CanonQCP pt

theorem Quintic_mul_m31_pin8_ok_canon (self : Q) (s : M31) :
    ∀ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 self s = Result.ok q → CanonF q := by
  intro q hq
  obtain ⟨q', hq', hcan⟩ := V2.NKRefine.Pin9VerifierScan.Quintic_mul_m31_canon self s
  rw [hq'] at hq; simp only [Result.ok.injEq] at hq; subst hq; exact hcan

theorem Decic_mul_m31_pin8_ok_canon (self : D) (s : M31) :
    ∀ d, AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 self s = Result.ok d → CanonG d := by
  intro d hd
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 at hd
  rcases result_bind_ok_inv hd with ⟨lo, hlo, hd⟩
  rcases result_bind_ok_inv hd with ⟨hi, hhi, hd⟩
  simp only [Result.ok.injEq] at hd; subst hd
  exact ⟨Quintic_mul_m31_pin8_ok_canon _ _ lo hlo, Quintic_mul_m31_pin8_ok_canon _ _ hi hhi⟩

theorem PointWeightsF5W24_at_table_g_pin8_ok_canon
    (self : AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24)
    (fold : Array D 2#usize) (kappa : Q) (r : Array Q 6#usize)
    (eq : Array Q 64#usize) (digits : Array (Array Q 4#usize) 3#usize) :
    ∀ d, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g
      self fold kappa r eq digits = Result.ok d → CanonG d := by
  intro d hd
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g at hd
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  rcases result_bind_ok_inv hd with ⟨_, _, hd⟩; rcases result_bind_ok_inv hd with ⟨_, _, hd⟩
  exact Decic_mul_m31_pin8_ok_canon _ _ d hd

theorem inv_f_ok_canon (x : Q) :
    ∀ v, AspisV2.aspis_core.field.quintic.inv_f x = Result.ok (some v) → CanonF v := by
  intro v hv
  rw [← eq_pin9_inv_f] at hv
  unfold AspisV2Pin8.aspis_core.field.quintic.inv_f at hv
  rcases result_bind_ok_inv hv with ⟨b, _, hv⟩
  split_ifs at hv
  · simp only [Result.ok.injEq] at hv; cases hv
  · rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩; rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨_, _, hv⟩
    rcases result_bind_ok_inv hv with ⟨q, hq, hv⟩
    simp only [Result.ok.injEq, Option.some.injEq] at hv; subst hv
    exact Quintic_mul_m31_pin8_ok_canon _ _ q hq

/-! ## Section 2: `wide_round_f5`, `read_row`, `read_rows` -/

private theorem wide_round_f5_loop0_mono (bytes : Slice U8) :
    ∀ (steps : ℕ) (coeffs : Array Q 27#usize) (bad : Std.U32) (s0 s1 s2 s3 s4 : Std.U64) (idx : Usize),
      idx.val ≤ 27 → 27 - idx.val = steps →
      ∀ coeffs1 bad1 s01 s11 s21 s31 s41,
        AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0 bytes coeffs bad s0 s1 s2 s3 s4 idx =
          Result.ok (coeffs1, bad1, s01, s11, s21, s31, s41) →
        (bad1 &&& 2147483648#u32) = 0#u32 → (bad &&& 2147483648#u32) = 0#u32 := by
  intro steps; induction steps with
  | zero =>
    intro coeffs bad s0 s1 s2 s3 s4 idx hle hst coeffs1 bad1 s01 s11 s21 s31 s41 hr hb1
    have hge : ¬ idx < 27#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0 at hr
    rw [loop] at hr
    simp only [AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0.body,
      hge, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨_, rfl, _⟩; exact hb1
  | succ steps ih =>
    intro coeffs bad s0 s1 s2 s3 s4 idx hle hst coeffs1 bad1 s01 s11 s21 s31 s41 hr hb1
    have hlt : idx < 27#usize := by change idx.val < 27; omega
    unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0 at hr
    rw [loop] at hr; dsimp only at hr
    rcases result_bind_ok_inv hr with ⟨cf, hcf, hr_next⟩
    unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0.body at hcf
    simp only [hlt, ↓reduceIte] at hcf
    rcases result_bind_ok_inv hcf with ⟨v, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨a, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l0, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l1, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l2, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l3, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l4, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨bad_next, hbn, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨idx1, hidx1_eq, hcf⟩
    simp only [Result.ok.injEq] at hcf; subst hcf; dsimp only at hr_next
    have hidx1 : idx1.val = idx.val + 1 := by
      rw [hidx1_eq]; exact usize_add_val idx 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hbn0 := ih a bad_next _ _ _ _ _ idx1 (by omega) (by omega) coeffs1 bad1 s01 s11 s21 s31 s41 hr_next hb1
    rw [hbn] at hbn0
    exact (u32_or_high_zero hbn0).1

private theorem wide_round_f5_loop0_canon (bytes : Slice U8) :
    ∀ (steps : ℕ) (coeffs : Array Q 27#usize) (bad : Std.U32) (s0 s1 s2 s3 s4 : Std.U64) (idx : Usize),
      idx.val ≤ 27 → 27 - idx.val = steps →
      (∀ k < idx.val, ∀ q, coeffs.val[k]? = some q → CanonF q) →
      ∀ coeffs1 bad1 s01 s11 s21 s31 s41,
        AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0 bytes coeffs bad s0 s1 s2 s3 s4 idx =
          Result.ok (coeffs1, bad1, s01, s11, s21, s31, s41) →
        (bad1 &&& 2147483648#u32) = 0#u32 →
        CanonArrF coeffs1 := by
  intro steps; induction steps with
  | zero =>
    intro coeffs bad s0 s1 s2 s3 s4 idx hle hst hprev coeffs1 bad1 s01 s11 s21 s31 s41 hr hb1
    have hge : ¬ idx < 27#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0 at hr
    rw [loop] at hr
    simp only [AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0.body,
      hge, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl, _⟩
    rw [CanonArrF, allP_iff_getElem?]; intro k q hq
    have hk : k < coeffs.val.length := (List.getElem?_eq_some_iff.mp hq).1
    rw [coeffs.property] at hk; exact hprev k (by change k < 27 at hk; omega) q hq
  | succ steps ih =>
    intro coeffs bad s0 s1 s2 s3 s4 idx hle hst hprev coeffs1 bad1 s01 s11 s21 s31 s41 hr hb1
    have hlt : idx < 27#usize := by change idx.val < 27; omega
    unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0 at hr
    rw [loop] at hr; dsimp only at hr
    rcases result_bind_ok_inv hr with ⟨cf, hcf, hr_next⟩
    unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0.body at hcf
    simp only [hlt, ↓reduceIte] at hcf
    rcases result_bind_ok_inv hcf with ⟨v, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨a, ha, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l0, hl0, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l1, hl1, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l2, hl2, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l3, hl3, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨l4, hl4, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨a0, ha0, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨o0, ho0, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨a1, ha1, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨o1, ho1, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨o01, ho01, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨a2, ha2, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨o2, ho2, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨o012, ho012, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨a3, ha3, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨o3, ho3, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨o0123, ho0123, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨a4, ha4, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨o4, ho4, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨o01234, ho01234, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨bad_next, hbn, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩; rcases lift_step_inv _ _ _ hcf with ⟨_, _, hcf⟩
    rcases lift_step_inv _ _ _ hcf with ⟨idx1, hidx1_eq, hcf⟩
    simp only [Result.ok.injEq] at hcf; subst hcf; dsimp only at hr_next
    have hidx1 : idx1.val = idx.val + 1 := by
      rw [hidx1_eq]; exact usize_add_val idx 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hbad1 := wide_round_f5_loop0_mono bytes steps a bad_next _ _ _ _ _ idx1
      (by omega) (by omega) coeffs1 bad1 s01 s11 s21 s31 s41 hr_next hb1
    rw [hbn] at hbad1
    have hall5 := (u32_or_high_zero hbad1).2
    rw [ho01234] at hall5
    have h4 := (u32_or_high_zero hall5).2
    have h0123 := (u32_or_high_zero hall5).1
    rw [ho0123] at h0123
    have h3 := (u32_or_high_zero h0123).2
    have h012 := (u32_or_high_zero h0123).1
    rw [ho012] at h012
    have h2 := (u32_or_high_zero h012).2
    have h01 := (u32_or_high_zero h012).1
    rw [ho01] at h01
    have h1 := (u32_or_high_zero h01).2
    have h0 := (u32_or_high_zero h01).1
    rw [ho0, ha0] at h0; rw [ho1, ha1] at h1; rw [ho2, ha2] at h2; rw [ho3, ha3] at h3; rw [ho4, ha4] at h4
    have hv_can : CanonF v := by
      intro k hk
      obtain ⟨x0, hx0, gx0⟩ := arr_idx_ok v 0#usize (by decide)
      obtain ⟨x1, hx1, gx1⟩ := arr_idx_ok v 1#usize (by decide)
      obtain ⟨x2, hx2, gx2⟩ := arr_idx_ok v 2#usize (by decide)
      obtain ⟨x3, hx3, gx3⟩ := arr_idx_ok v 3#usize (by decide)
      obtain ⟨x4, hx4, gx4⟩ := arr_idx_ok v 4#usize (by decide)
      rw [hx0] at hl0; simp only [Result.ok.injEq] at hl0; subst hl0
      rw [hx1] at hl1; simp only [Result.ok.injEq] at hl1; subst hl1
      rw [hx2] at hl2; simp only [Result.ok.injEq] at hl2; subst hl2
      rw [hx3] at hl3; simp only [Result.ok.injEq] at hl3; subst hl3
      rw [hx4] at hl4; simp only [Result.ok.injEq] at hl4; subst hl4
      simp only [UScalar.ofNatCore_val_eq] at gx0 gx1 gx2 gx3 gx4
      rcases k with _ | _ | _ | _ | _ | k
      · rw [gx0]; exact u32_or_add1_high_zero _ h0
      · rw [gx1]; exact u32_or_add1_high_zero _ h1
      · rw [gx2]; exact u32_or_add1_high_zero _ h2
      · rw [gx3]; exact u32_or_add1_high_zero _ h3
      · rw [gx4]; exact u32_or_add1_high_zero _ h4
      · omega
    obtain ⟨a', ha', ha_self, ha_other⟩ := arr_update_ok coeffs idx v hlt
    rw [ha'] at ha; simp only [Result.ok.injEq] at ha; subst ha
    have hprev1 : ∀ k < idx1.val, ∀ q, a'.val[k]? = some q → CanonF q := by
      intro k hk q hq
      by_cases hkeq : k = idx.val
      · subst hkeq; rw [ha_self] at hq; cases hq; exact hv_can
      · rw [ha_other k hkeq] at hq; exact hprev k (by omega) q hq
    exact ih a' bad_next _ _ _ _ _ idx1 (by omega) (by omega) hprev1 coeffs1 bad1 s01 s11 s21 s31 s41 hr_next hb1

private theorem wide_round_f5_loop1_canon (running sums : Q) (hr : CanonF running) (hs : CanonF sums) :
    ∀ (steps : ℕ) (c1 : Array Std.U32 5#usize) (k : Usize),
      k.val ≤ 5 → 5 - k.val = steps →
      (∀ j < k.val, (c1.val[j]?.getD 0#u32).val < 2147483647) →
      ∀ out, AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1 running sums c1 k = Result.ok out →
        CanonF out := by
  have hunfold_l1 : ∀ c1 k,
      AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1 running sums c1 k =
      (AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1.body sums running c1 k >>= fun r =>
        match r with
        | ControlFlow.cont (r', c1', k') => AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1 r' sums c1' k'
        | ControlFlow.done x => Result.ok x) := by
    intro c1 k; conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro c1 k hle hst hprev out hout
    have hge : ¬ k < 5#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    rw [hunfold_l1] at hout
    simp only [AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1.body,
      hge, ↓reduceIte, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok, Result.ok.injEq] at hout
    subst hout; intro j hj; exact hprev j (by omega)
  | succ steps ih =>
    intro c1 k hle hst hprev out hout
    have hlt : k < 5#usize := by change k.val < 5; omega
    rw [hunfold_l1] at hout
    unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1.body at hout
    obtain ⟨ri, hri, gri⟩ := arr_idx_ok running k hlt
    obtain ⟨si, hsi, gsi⟩ := arr_idx_ok sums k hlt
    simp only [hlt, ↓reduceIte, hri, hsi, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hout
    have hri_lt : ri.val < 2147483647 := by have := hr k.val hlt; rw [gri] at this; exact this
    have hsi_lt : si.val < 2147483647 := by have := hs k.val hlt; rw [gsi] at this; exact this
    have hk1 : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      usize_add_val k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    split_ifs at hout with hge
    · have hsub_lt : (Std.U32.wrapping_sub ri si).val < 2147483647 := by
        rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def]; change si.val ≤ ri.val at hge
        change (ri.val + (4294967296 - si.val)) % 4294967296 < 2147483647
        rw [show ri.val + (4294967296 - si.val) = (ri.val - si.val) + 4294967296 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨a', ha', ha_self, ha_other⟩ := arr_update_ok c1 k (Std.U32.wrapping_sub ri si) hlt
      simp only [ha', Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hout
      refine ih a' (Std.Usize.wrapping_add k 1#usize) (by omega) (by omega) (fun j hj => ?_) out hout
      by_cases hjeq : j = k.val
      · subst hjeq; rw [ha_self]; exact hsub_lt
      · rw [ha_other j hjeq]; exact hprev j (by omega)
    · have hp_val : AspisV2.aspis_core.field.quintic.P_U32.val = 2147483647 := by
        unfold AspisV2.aspis_core.field.quintic.P_U32; rfl
      have hadd_v : (Std.U32.wrapping_add ri AspisV2.aspis_core.field.quintic.P_U32).val = ri.val + 2147483647 := by
        rw [Std.U32.wrapping_add_val_eq, UScalar.size_def, hp_val]
        change (ri.val + 2147483647) % 4294967296 = _; exact Nat.mod_eq_of_lt (by omega)
      have hsub_lt : (Std.U32.wrapping_sub (Std.U32.wrapping_add ri AspisV2.aspis_core.field.quintic.P_U32) si).val < 2147483647 := by
        rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, hadd_v]
        have hlt_rs : ri.val < si.val := Nat.lt_of_not_ge hge
        change (ri.val + 2147483647 + (4294967296 - si.val)) % 4294967296 < 2147483647
        rw [show ri.val + 2147483647 + (4294967296 - si.val) = (ri.val + 2147483647 - si.val) + 4294967296 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨a', ha', ha_self, ha_other⟩ := arr_update_ok c1 k
        (Std.U32.wrapping_sub (Std.U32.wrapping_add ri AspisV2.aspis_core.field.quintic.P_U32) si) hlt
      simp only [Aeneas.Std.lift, ha', Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok] at hout
      refine ih a' (Std.Usize.wrapping_add k 1#usize) (by omega) (by omega) (fun j hj => ?_) out hout
      by_cases hjeq : j = k.val
      · subst hjeq; rw [ha_self]; exact hsub_lt
      · rw [ha_other j hjeq]; exact hprev j (by omega)

private theorem wide_round_f5_loop2_eq_canon (coeffs : Array Q 27#usize) (p_alpha : Prep)
    (hcoeffs : CanonArrF coeffs) (hp : CanonPrep p_alpha) :
    ∀ (j : Usize) (acc : Q), j.val ≤ 26 → CanonF acc →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha acc j =
        AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha acc j ∧
      (∀ r, AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha acc j = Result.ok r → CanonF r) := by
  have hunfold_p : ∀ acc j,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha acc j =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body coeffs p_alpha acc j >>= fun r =>
        match r with
        | ControlFlow.cont (a, k) => AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha a k
        | ControlFlow.done x => Result.ok x) := by
    intro acc j; conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have hunfold_o : ∀ acc j,
      AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha acc j =
      (AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body coeffs p_alpha acc j >>= fun r =>
        match r with
        | ControlFlow.cont (a, k) => AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha a k
        | ControlFlow.done x => Result.ok x) := by
    intro acc j; conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have haux : ∀ (steps : ℕ) (j : Usize) (acc : Q), j.val ≤ 26 → j.val = steps → CanonF acc →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha acc j =
        AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha acc j ∧
      (∀ r, AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 coeffs p_alpha acc j = Result.ok r → CanonF r) := by
    intro steps; induction steps with
    | zero =>
      intro j acc _ hst hacc
      have hle : ¬ j > 1#usize := by change ¬ 1 < j.val; omega
      rw [hunfold_p, hunfold_o]
      simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body,
        AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body,
        hle, ↓reduceIte, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
      exact ⟨trivial, fun r hr => by simp only [Result.ok.injEq] at hr; subst hr; exact hacc⟩
    | succ steps ih =>
      intro j acc hjle hst hacc
      rw [hunfold_p, hunfold_o]
      by_cases hgt : j > 1#usize
      · simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body,
          AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body,
          hgt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, bind_assoc_local]
        have hjgt : 1 < j.val := hgt
        have hj1_v : (Std.Usize.wrapping_sub j 1#usize).val = j.val - 1 := by
          rw [Std.Usize.wrapping_sub_val_eq, UScalar.size_def]; simp only [UScalar.ofNatCore_val_eq]
          have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
            le_trans (by decide) (Nat.pow_le_pow_right (by decide) usize_numBits_ge32)
          rw [show j.val + (2 ^ UScalarTy.Usize.numBits - 1) = (j.val - 1) + 2 ^ UScalarTy.Usize.numBits by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨q, hq, _⟩ := arr_idx_ok coeffs (Std.Usize.wrapping_sub j 1#usize) (by rw [hj1_v]; change _ < 27; omega)
        have hqc : CanonF q := array_index_allP hcoeffs _ q hq
        rw [hq]; simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok, bind_assoc_local]
        have hma := Prepared_mul_add_eq_canon p_alpha acc q hp hacc hqc
        rw [hma.1]
        refine bind_eq_and_post _ (fun acc1 hacc1 => ?_)
        exact ih (Std.Usize.wrapping_sub j 1#usize) acc1 (by omega) (by omega) (hma.2 acc1 (by rw [hma.1]; exact hacc1))
      · simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body,
          AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body,
          hgt, ↓reduceIte, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
        exact ⟨trivial, fun r hr => by simp only [Result.ok.injEq] at hr; subst hr; exact hacc⟩
  intro j acc hj hacc; exact haux j.val j acc hj rfl hacc

theorem wide_round_f5_eq_canon (bytes : Slice U8) (running alpha : Q)
    (hr : CanonF running) (ha : CanonF alpha) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 bytes running alpha =
      AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 bytes running alpha ∧
    (∀ v, AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 bytes running alpha =
      Result.ok (core.result.Result.Ok v) → CanonF v) := by
  suffices h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 bytes running alpha =
      AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 bytes running alpha ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 bytes running alpha = Result.ok res →
        match res with | core.result.Result.Ok v => CanonF v | core.result.Result.Err _ => True) by
    exact ⟨h.1, fun v hv => h.2 _ hv⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5
    AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5
  rw [eq_aspis_r1_cost_probe_f5w24_format_F_BYTES, eq_aspis_core_field_quintic_Quintic_ZERO,
    eq_aspis_r1_cost_probe_f5w24_weights_field_f, eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop0,
    eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop1, eq_pin9_Prepared_new, eq_pin9_red_u64]
  apply bind_lift_eq_post; intro _ _
  split_ifs with hlen
  · exact ⟨rfl, fun _ h => by simp only [Result.ok.injEq] at h; subst h; trivial⟩
  · apply bind_eq_and_post; intro c0 _
    apply bind_eq_and_post; intro a ha0
    apply bind_eq_and_post; intro i2 hi2
    apply bind_lift_eq_post; intro i3 hi3
    apply bind_lift_eq_post; intro i4 hi4
    apply bind_eq_and_post; intro i5 hi5
    apply bind_lift_eq_post; intro i6 hi6
    apply bind_lift_eq_post; intro i7 hi7
    apply bind_lift_eq_post; intro i8 hi8
    apply bind_eq_and_post; intro i9 hi9
    apply bind_lift_eq_post; intro i10 hi10
    apply bind_lift_eq_post; intro i11 hi11
    apply bind_lift_eq_post; intro i12 hi12
    apply bind_eq_and_post; intro i13 hi13
    apply bind_lift_eq_post; intro i14 hi14
    apply bind_lift_eq_post; intro i15 hi15
    apply bind_lift_eq_post; intro i16 hi16
    apply bind_eq_and_post; intro i17 hi17
    apply bind_lift_eq_post; intro i18 hi18
    apply bind_lift_eq_post; intro i19 hi19
    apply bind_lift_eq_post; intro bad hbad_eq
    apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro tup htup
    rcases tup with ⟨coeffs1, bad1, s01, s11, s21, s31, s41⟩
    dsimp only
    apply bind_lift_eq_post; intro i25 hi25
    split_ifs with hbad
    · exact ⟨rfl, fun _ h => by simp only [Result.ok.injEq] at h; subst h; trivial⟩
    · have hbad0 : (bad1 &&& 2147483648#u32) = 0#u32 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hbad; rw [← hi25]; exact hbad
      have hbad_c0 : (bad &&& 2147483648#u32) = 0#u32 :=
        wide_round_f5_loop0_mono bytes 26 a bad _ _ _ _ _ 1#usize (by decide) (by decide)
          coeffs1 bad1 s01 s11 s21 s31 s41 htup hbad0
      have hc0_can : CanonF c0 := by
        rw [hbad_eq] at hbad_c0
        have h4 := (u32_or_high_zero hbad_c0).2
        have h0123 := (u32_or_high_zero hbad_c0).1
        rw [hi16] at h0123
        have h3 := (u32_or_high_zero h0123).2
        have h012 := (u32_or_high_zero h0123).1
        rw [hi12] at h012
        have h2 := (u32_or_high_zero h012).2
        have h01 := (u32_or_high_zero h012).1
        rw [hi8] at h01
        have h1 := (u32_or_high_zero h01).2
        have h0 := (u32_or_high_zero h01).1
        rw [hi4, hi3] at h0; rw [hi7, hi6] at h1; rw [hi11, hi10] at h2; rw [hi15, hi14] at h3; rw [hi19, hi18] at h4
        obtain ⟨x0, hx0, gx0⟩ := arr_idx_ok c0 0#usize (by decide)
        obtain ⟨x1, hx1, gx1⟩ := arr_idx_ok c0 1#usize (by decide)
        obtain ⟨x2, hx2, gx2⟩ := arr_idx_ok c0 2#usize (by decide)
        obtain ⟨x3, hx3, gx3⟩ := arr_idx_ok c0 3#usize (by decide)
        obtain ⟨x4, hx4, gx4⟩ := arr_idx_ok c0 4#usize (by decide)
        rw [hx0] at hi2; simp only [Result.ok.injEq] at hi2; subst hi2
        rw [hx1] at hi5; simp only [Result.ok.injEq] at hi5; subst hi5
        rw [hx2] at hi9; simp only [Result.ok.injEq] at hi9; subst hi9
        rw [hx3] at hi13; simp only [Result.ok.injEq] at hi13; subst hi13
        rw [hx4] at hi17; simp only [Result.ok.injEq] at hi17; subst hi17
        simp only [UScalar.ofNatCore_val_eq] at gx0 gx1 gx2 gx3 gx4
        intro k hk
        rcases k with _ | _ | _ | _ | _ | k
        · rw [gx0]; exact u32_or_add1_high_zero _ h0
        · rw [gx1]; exact u32_or_add1_high_zero _ h1
        · rw [gx2]; exact u32_or_add1_high_zero _ h2
        · rw [gx3]; exact u32_or_add1_high_zero _ h3
        · rw [gx4]; exact u32_or_add1_high_zero _ h4
        · omega
      have hcoeffs1_can : CanonArrF coeffs1 := by
        obtain ⟨a', ha', ha_self, _⟩ := arr_update_ok (Array.repeat 27#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) 0#usize c0 (by decide)
        rw [ha'] at ha0; simp only [Result.ok.injEq] at ha0; subst ha0
        simp only [UScalar.ofNatCore_val_eq] at ha_self
        exact wide_round_f5_loop0_canon bytes 26 a' bad _ _ _ _ _ 1#usize (by decide) (by decide)
          (fun k hk q hq => by
            have hk0 : k = 0 := by change k < 1 at hk; omega
            subst hk0; rw [ha_self] at hq; cases hq; exact hc0_can)
          coeffs1 bad1 s01 s11 s21 s31 s41 htup hbad0
      apply bind_eq_and_post; intro i26 hi26
      apply bind_eq_and_post; intro i27 hi27
      apply bind_eq_and_post; intro i28 hi28
      apply bind_eq_and_post; intro i29 hi29
      apply bind_eq_and_post; intro i30 hi30
      have hsums_can : CanonF (Array.make 5#usize [i26, i27, i28, i29, i30]) := by
        intro k hk
        rcases k with _ | _ | _ | _ | _ | k
        · exact red_u64_pin9_canon _ i26 (by rwa [eq_pin9_red_u64])
        · exact red_u64_pin9_canon _ i27 (by rwa [eq_pin9_red_u64])
        · exact red_u64_pin9_canon _ i28 (by rwa [eq_pin9_red_u64])
        · exact red_u64_pin9_canon _ i29 (by rwa [eq_pin9_red_u64])
        · exact red_u64_pin9_canon _ i30 (by rwa [eq_pin9_red_u64])
        · omega
      apply bind_eq_and_post; intro c1_limbs1 hc1
      have hc1_can : CanonF c1_limbs1 :=
        wide_round_f5_loop1_canon running _ hr hsums_can 5 _ 0#usize (by decide) (by decide)
          (fun _ hj => by simp at hj) c1_limbs1 hc1
      apply bind_eq_and_post; intro p_alpha hp_alpha
      apply bind_eq_and_post; intro acc hacc
      have hacc_can : CanonF acc := array_index_allP hcoeffs1_can 26#usize acc hacc
      have hp_can : CanonPrep p_alpha :=
        (Prepared_new_eq_canon alpha ha).2 p_alpha (by rw [(Prepared_new_eq_canon alpha ha).1]; exact hp_alpha)
      have hl2 := wide_round_f5_loop2_eq_canon coeffs1 p_alpha hcoeffs1_can hp_can 26#usize acc (by decide) hacc_can
      rw [hl2.1]
      apply bind_eq_and_post; intro acc1 hacc1
      have hma1 := Prepared_mul_add_eq_canon p_alpha acc1 c1_limbs1 hp_can (hl2.2 acc1 hacc1) hc1_can
      rw [hma1.1]
      apply bind_eq_and_post; intro acc2 hacc2
      have hma2 := Prepared_mul_add_eq_canon p_alpha acc2 c0 hp_can (hma1.2 acc2 (by rw [hma1.1]; exact hacc2)) hc0_can
      rw [hma2.1]
      apply bind_eq_and_post; intro acc3 hacc3
      exact ⟨rfl, fun res hres => by simp only [Result.ok.injEq] at hres; subst hres; exact hma2.2 acc3 (by rw [hma2.1]; exact hacc3)⟩

theorem read_row_eq_canon {H : Type _} (inst : AspisV2.aspis_core.digest.Digest32 H)
    (row : Std.U8) (sem_prefix : Slice U8) (at_pos : Usize) (hash : H)
    (state : Array U8 32#usize) (running : Q) (hr : CanonF running) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_row inst row sem_prefix at_pos hash state running =
      AspisV2.aspis_r1_cost_probe.f5w24_verify.read_row inst row sem_prefix at_pos hash state running ∧
    (∀ e st samp sum,
      AspisV2.aspis_r1_cost_probe.f5w24_verify.read_row inst row sem_prefix at_pos hash state running =
        Result.ok (core.result.Result.Ok (e, st, samp, sum)) →
      CanonF samp ∧ CanonF sum) := by
  let Post : core.result.Result (Usize × Array U8 32#usize × Q × Q) AspisV2.aspis_r1_cost_probe.verifier.Error → Prop :=
    fun res => match res with | core.result.Result.Ok (_, _, samp, sum) => CanonF samp ∧ CanonF sum | core.result.Result.Err _ => True
  suffices h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_row inst row sem_prefix at_pos hash state running =
      AspisV2.aspis_r1_cost_probe.f5w24_verify.read_row inst row sem_prefix at_pos hash state running ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_verify.read_row inst row sem_prefix at_pos hash state running = Result.ok res → Post res) by
    exact ⟨h.1, fun e st samp sum hok => h.2 _ hok⟩
  have htail : ∀ (end_p : Usize) (state1 : Array U8 32#usize) (sample : Q) (val : Slice U8),
      CanonF sample →
      (if row < 16#u8
       then Result.ok (core.result.Result.Ok (end_p, state1, sample, running))
       else if row = 16#u8
       then do
         let o2 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.from_le_bytes val
         match o2 with
         | none => Result.ok (core.result.Result.Err AspisV2.aspis_r1_cost_probe.verifier.Error.Semantic)
         | some v2 => Result.ok (core.result.Result.Ok (end_p, state1, sample, v2))
       else do
         let r3 ← AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 val running sample
         let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
         match cf1 with
         | core.ops.control_flow.ControlFlow.Continue val1 =>
           Result.ok (core.result.Result.Ok (end_p, state1, sample, val1))
         | core.ops.control_flow.ControlFlow.Break residual =>
           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
             (Usize × Array U8 32#usize × Q × Q)
             (core.convert.FromSame AspisV2.aspis_r1_cost_probe.verifier.Error) residual) =
      (if row < 16#u8
       then Result.ok (core.result.Result.Ok (end_p, state1, sample, running))
       else if row = 16#u8
       then do
         let o2 ← AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes val
         match o2 with
         | none => Result.ok (core.result.Result.Err AspisV2.aspis_r1_cost_probe.verifier.Error.Semantic)
         | some v2 => Result.ok (core.result.Result.Ok (end_p, state1, sample, v2))
       else do
         let r3 ← AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 val running sample
         let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
         match cf1 with
         | core.ops.control_flow.ControlFlow.Continue val1 =>
           Result.ok (core.result.Result.Ok (end_p, state1, sample, val1))
         | core.ops.control_flow.ControlFlow.Break residual =>
           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
             (Usize × Array U8 32#usize × Q × Q)
             (core.convert.FromSame AspisV2.aspis_r1_cost_probe.verifier.Error) residual) ∧
      (∀ res,
        (if row < 16#u8
         then Result.ok (core.result.Result.Ok (end_p, state1, sample, running))
         else if row = 16#u8
         then do
           let o2 ← AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes val
           match o2 with
           | none => Result.ok (core.result.Result.Err AspisV2.aspis_r1_cost_probe.verifier.Error.Semantic)
           | some v2 => Result.ok (core.result.Result.Ok (end_p, state1, sample, v2))
         else do
           let r3 ← AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 val running sample
           let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
           match cf1 with
           | core.ops.control_flow.ControlFlow.Continue val1 =>
             Result.ok (core.result.Result.Ok (end_p, state1, sample, val1))
           | core.ops.control_flow.ControlFlow.Break residual =>
             core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
               (Usize × Array U8 32#usize × Q × Q)
               (core.convert.FromSame AspisV2.aspis_r1_cost_probe.verifier.Error) residual) =
          Result.ok res → Post res) := by
    intro end_p state1 sample val hsamp
    split_ifs with h16 heq16
    · exact ⟨rfl, fun res h => by simp only [Result.ok.injEq] at h; subst h; exact ⟨hsamp, hr⟩⟩
    · rw [eq_aspis_core_field_quintic_Quintic_from_le_bytes]
      apply bind_eq_and_post; intro o2 ho2
      cases o2 with
      | none => exact ⟨rfl, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
      | some v2 => exact ⟨rfl, fun res h => by simp only [Result.ok.injEq] at h; subst h; exact ⟨hsamp, Quintic_from_le_bytes_canon val v2 ho2⟩⟩
    · have hwr := wide_round_f5_eq_canon val running sample hr hsamp
      rw [hwr.1]
      apply bind_eq_and_post; intro r3 hr3
      cases r3 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
        exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
      | Ok val1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
        exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; exact ⟨hsamp, hwr.2 val1 hr3⟩⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_row
    AspisV2.aspis_r1_cost_probe.f5w24_verify.read_row
  rw [eq_aspis_r1_cost_probe_f5w24_format_row_shape_f5,
    eq_aspis_r1_cost_probe_f5w24_format_parse_record_f5,
    eq_aspis_r1_cost_probe_f5w24_format_F_BYTES,
    eq_aspis_core_field_quintic_ordinary_sample_f]
  by_cases hrow : row < 17#u8
  · simp only [hrow, ↓reduceIte]
    apply bind_eq_and_post; intro o _
    cases o with
    | none => exact ⟨rfl, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
    | some v =>
      rcases v with ⟨_, size⟩; dsimp only
      apply bind_lift_eq_post; intro _ _
      apply bind_lift_eq_post; intro end_p _
      apply bind_eq_and_post; intro o1 _
      cases o1 with
      | none => exact ⟨rfl, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
      | some v1 =>
        apply bind_eq_and_post; intro r _
        apply bind_eq_and_post; intro cf _
        cases cf with
        | Break res =>
          cases res with
          | Ok n => cases n
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
            exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
        | Continue val =>
          apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
          apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
          apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
          apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
          apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
          apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
          apply bind_lift_eq_post; intro _ _; apply bind_eq_and_post; intro _ _
          apply bind_eq_and_post; intro sample hsamp
          apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
          apply bind_lift_eq_post; intro _ _
          apply bind_eq_and_post; intro state1 _
          exact htail end_p state1 sample val (ordinary_sample_f_canon _ sample hsamp)
  · simp only [hrow, ↓reduceIte]
    apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro end_p _
    apply bind_eq_and_post; intro o _
    cases o with
    | none => exact ⟨rfl, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
    | some v =>
      apply bind_eq_and_post; intro r _
      apply bind_eq_and_post; intro cf _
      cases cf with
      | Break res =>
        cases res with
        | Ok n => cases n
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
          exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
      | Continue val =>
        apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
        apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
        apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
        apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
        apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
        apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
        apply bind_lift_eq_post; intro _ _; apply bind_eq_and_post; intro _ _
        apply bind_eq_and_post; intro sample hsamp
        apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
        apply bind_lift_eq_post; intro _ _
        apply bind_eq_and_post; intro state1 _
        exact htail end_p state1 sample val (ordinary_sample_f_canon _ sample hsamp)

private theorem read_rows_loop_eq_canon {H : Type _} (inst : AspisV2.aspis_core.digest.Digest32 H)
    (sem_prefix : Slice U8) (hash : H) :
    ∀ (steps : ℕ) (iter : core.ops.range.Range Std.U8) (state : Array U8 32#usize)
      (wide : Array Q 17#usize) (alpha : Array Q 10#usize) (running : Q) (at_pos : Usize),
      iter.start.val ≤ iter.«end».val → iter.«end».val - iter.start.val = steps →
      CanonArrF wide → CanonArrF alpha → CanonF running →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst iter sem_prefix hash state wide alpha running at_pos =
        AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst iter sem_prefix hash state wide alpha running at_pos ∧
      (∀ res,
        AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst iter sem_prefix hash state wide alpha running at_pos =
          Result.ok res →
        CanonArrF res.2.1 ∧ CanonArrF res.2.2.1 ∧ CanonF res.2.2.2.1) := by
  have hunfold_p : ∀ iter state wide alpha running at_pos,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst iter sem_prefix hash state wide alpha running at_pos =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body inst sem_prefix hash iter state wide alpha running at_pos >>= fun r =>
        match r with
        | ControlFlow.cont (it, st, w, a, run, pos) =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst it sem_prefix hash st w a run pos
        | ControlFlow.done x => Result.ok x) := by
    intro iter state wide alpha running at_pos
    conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have hunfold_o : ∀ iter state wide alpha running at_pos,
      AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst iter sem_prefix hash state wide alpha running at_pos =
      (AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body inst sem_prefix hash iter state wide alpha running at_pos >>= fun r =>
        match r with
        | ControlFlow.cont (it, st, w, a, run, pos) =>
          AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst it sem_prefix hash st w a run pos
        | ControlFlow.done x => Result.ok x) := by
    intro iter state wide alpha running at_pos
    conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro iter state wide alpha running at_pos hle hst hw ha hr
    have hlt_eq : core.cmp.impls.PartialOrdU8.lt iter.start iter.«end» = false := by
      simp [core.cmp.impls.PartialOrdU8.lt]; omega
    have hstep0 : core.iter.range.IteratorRange.next core.iter.range.StepU8 iter =
        Result.ok (none, iter) := by
      simp only [core.iter.range.IteratorRange.next, core.iter.range.StepU8,
        core.iter.range.UScalarStep, core.cmp.PartialOrdU8, hlt_eq, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok]
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body
      AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body
    simp only [bind_assoc_tc, bind_assoc_local]; rw [hstep0]; simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
    change (Result.ok (ControlFlow.done (state, wide, alpha, running, at_pos, none)) >>= _) =
      (Result.ok (ControlFlow.done (state, wide, alpha, running, at_pos, none)) >>= _) ∧
      (∀ res, (Result.ok (ControlFlow.done (state, wide, alpha, running, at_pos, none)) >>= _) = Result.ok res → _)
    simp only [Aeneas.Std.bind_tc_ok]
    exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; exact ⟨hw, ha, hr⟩⟩
  | succ steps ih =>
    intro iter state wide alpha running at_pos hle hst hw ha hr
    have hlt_v : iter.start.val < iter.«end».val := by omega
    have hlt_eq : core.cmp.impls.PartialOrdU8.lt iter.start iter.«end» = true := by
      simp [core.cmp.impls.PartialOrdU8.lt, hlt_v]
    have hstep : core.iter.range.IteratorRange.next core.iter.range.StepU8 iter =
        Result.ok (some iter.start, { start := UScalar.ofNatCore (iter.start.val + 1) (by
          have h2 : iter.«end».val < 256 := iter.«end».hBounds; change _ < 2^8; omega), «end» := iter.«end» }) := by
      have h2 : iter.«end».val < 256 := iter.«end».hBounds
      have hle_max : iter.start.val + (1#usize).val ≤ UScalar.max .U8 := by
        rw [UScalar.max_def]; change iter.start.val + 1 ≤ 255; omega
      have hcl : core.clone.impls.CloneU8.clone iter.start = iter.start := rfl
      simp only [core.iter.range.IteratorRange.next, core.iter.range.StepU8,
        core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
        core.cmp.PartialOrdU8, core.clone.CloneU8, hlt_eq, hcl, ↓reduceIte, hle_max, ↓reduceDIte,
        Aeneas.Std.bind_ok, Result.ok.injEq, Prod.mk.injEq, true_and]
      rfl
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body
      AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body
    simp only [bind_assoc_tc, bind_assoc_local]; rw [hstep]; simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
    let nextIt : core.ops.range.Range Std.U8 := { start := UScalar.ofNatCore (iter.start.val + 1) (by
      have h2 : iter.«end».val < 256 := iter.«end».hBounds; change _ < 2^8; omega), «end» := iter.«end» }
    have hrr := read_row_eq_canon inst iter.start sem_prefix at_pos hash state running hr
    change ((AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_row inst iter.start sem_prefix at_pos hash state running >>= _) >>= _) =
      ((AspisV2.aspis_r1_cost_probe.f5w24_verify.read_row inst iter.start sem_prefix at_pos hash state running >>= _) >>= _) ∧
      (∀ res, ((AspisV2.aspis_r1_cost_probe.f5w24_verify.read_row inst iter.start sem_prefix at_pos hash state running >>= _) >>= _) = Result.ok res → _)
    simp only [bind_assoc_tc, bind_assoc_local]
    rw [hrr.1]
    apply bind_eq_and_post; intro r hr_res
    cases r with
    | Err e =>
      simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
      exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; exact ⟨hw, ha, hr⟩⟩
    | Ok t =>
      rcases t with ⟨end_p, next, sample, sum⟩
      obtain ⟨hsamp, hsum⟩ := hrr.2 end_p next sample sum hr_res
      have hupd_w : ∀ (idx : Usize),
          (do let a ← Array.update wide idx sample
              AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst nextIt
                sem_prefix hash next a alpha sum end_p) =
          (do let a ← Array.update wide idx sample
              AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst nextIt
                sem_prefix hash next a alpha sum end_p) ∧
          (∀ res,
            (do let a ← Array.update wide idx sample
                AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst nextIt
                  sem_prefix hash next a alpha sum end_p) = Result.ok res →
            CanonArrF res.2.1 ∧ CanonArrF res.2.2.1 ∧ CanonF res.2.2.2.1) := by
        intro idx
        apply bind_eq_and_post; intro a ha_u
        have hwa : CanonArrF a := array_update_allP hw idx hsamp a ha_u
        exact ih nextIt next a alpha sum end_p (by simp [nextIt]; omega) (by simp [nextIt]; omega) hwa ha hsum
      have hupd_a : ∀ (idx : Usize),
          (do let a ← Array.update alpha idx sample
              AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst nextIt
                sem_prefix hash next wide a sum end_p) =
          (do let a ← Array.update alpha idx sample
              AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst nextIt
                sem_prefix hash next wide a sum end_p) ∧
          (∀ res,
            (do let a ← Array.update alpha idx sample
                AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst nextIt
                  sem_prefix hash next wide a sum end_p) = Result.ok res →
            CanonArrF res.2.1 ∧ CanonArrF res.2.2.1 ∧ CanonF res.2.2.2.1) := by
        intro idx
        apply bind_eq_and_post; intro a ha_u
        have haa : CanonArrF a := array_update_allP ha idx hsamp a ha_u
        exact ih nextIt next wide a sum end_p (by simp [nextIt]; omega) (by simp [nextIt]; omega) hw haa hsum
      have h0le : 0#u8 <= iter.start := Nat.zero_le _
      have hwrap_w : ∀ (idx : Usize),
          ((Aeneas.Std.bind (Array.update wide idx sample)
              (fun a => Result.ok (ControlFlow.cont (nextIt, next, a, alpha, sum, end_p))) >>= fun r =>
              match r with
              | ControlFlow.cont (it, st, w, a, run, pos) =>
                AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst it sem_prefix hash st w a run pos
              | ControlFlow.done x => Result.ok x) =
           (Aeneas.Std.bind (Array.update wide idx sample)
              (fun a => Result.ok (ControlFlow.cont (nextIt, next, a, alpha, sum, end_p))) >>= fun r =>
              match r with
              | ControlFlow.cont (it, st, w, a, run, pos) =>
                AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst it sem_prefix hash st w a run pos
              | ControlFlow.done x => Result.ok x)) ∧
          (∀ res,
            (Aeneas.Std.bind (Array.update wide idx sample)
              (fun a => Result.ok (ControlFlow.cont (nextIt, next, a, alpha, sum, end_p))) >>= fun r =>
              match r with
              | ControlFlow.cont (it, st, w, a, run, pos) =>
                AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst it sem_prefix hash st w a run pos
              | ControlFlow.done x => Result.ok x) = Result.ok res →
            CanonArrF res.2.1 ∧ CanonArrF res.2.2.1 ∧ CanonF res.2.2.2.1) := by
        intro idx; simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; exact hupd_w idx
      have hwrap_a : ∀ (idx : Usize),
          ((Aeneas.Std.bind (Array.update alpha idx sample)
              (fun a => Result.ok (ControlFlow.cont (nextIt, next, wide, a, sum, end_p))) >>= fun r =>
              match r with
              | ControlFlow.cont (it, st, w, a, run, pos) =>
                AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst it sem_prefix hash st w a run pos
              | ControlFlow.done x => Result.ok x) =
           (Aeneas.Std.bind (Array.update alpha idx sample)
              (fun a => Result.ok (ControlFlow.cont (nextIt, next, wide, a, sum, end_p))) >>= fun r =>
              match r with
              | ControlFlow.cont (it, st, w, a, run, pos) =>
                AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst it sem_prefix hash st w a run pos
              | ControlFlow.done x => Result.ok x)) ∧
          (∀ res,
            (Aeneas.Std.bind (Array.update alpha idx sample)
              (fun a => Result.ok (ControlFlow.cont (nextIt, next, wide, a, sum, end_p))) >>= fun r =>
              match r with
              | ControlFlow.cont (it, st, w, a, run, pos) =>
                AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop inst it sem_prefix hash st w a run pos
              | ControlFlow.done x => Result.ok x) = Result.ok res →
            CanonArrF res.2.1 ∧ CanonArrF res.2.2.1 ∧ CanonF res.2.2.2.1) := by
        intro idx; simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; exact hupd_a idx
      by_cases hle3 : iter.start <= 3#u8
      · simp only [h0le, hle3, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        exact hwrap_w _
      · by_cases h4 : iter.start = 4#u8
        · simp only [h0le, hle3, ↓reduceIte]
          constructor
          · split
            · split
              · exact (hwrap_w 12#usize).1
              · rename_i _ hne; exact absurd h4 hne
            · rename_i _ hne; exact absurd h4 hne
          · split
            · exact (hwrap_w 12#usize).2
            · rename_i _ hne; exact absurd h4 hne
        · have h5le : 5#u8 <= iter.start := by
            change 5 ≤ iter.start.val
            have hgt3 : 3 < iter.start.val := Nat.lt_of_not_le hle3
            have hne4 : iter.start.val ≠ 4 := fun he => h4 (UScalar.val_eq_imp iter.start 4#u8 he)
            omega
          by_cases hle16 : iter.start <= 16#u8
          · simp only [h0le, hle3, ↓reduceIte]
            constructor
            · split
              · rename_i heq; exact absurd heq h4
              · simp only [h5le, hle16, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
                exact (hwrap_w _).1
            · split
              · rename_i heq; exact absurd heq h4
              · simp only [h5le, hle16, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
                exact (hwrap_w _).2
          · simp only [h0le, hle3, ↓reduceIte]
            constructor
            · split
              · rename_i heq; exact absurd heq h4
              · simp only [h5le, hle16, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
                exact (hwrap_a _).1
            · split
              · rename_i heq; exact absurd heq h4
              · simp only [h5le, hle16, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
                exact (hwrap_a _).2

theorem read_rows_eq_canon {H : Type _} (inst : AspisV2.aspis_core.digest.Digest32 H)
    (sem_prefix : Slice U8) (hash : H) (state : Array U8 32#usize)
    (wide : Array Q 17#usize) (alpha : Array Q 10#usize)
    (hw : CanonArrF wide) (ha : CanonArrF alpha) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows inst sem_prefix hash state wide alpha =
      AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows inst sem_prefix hash state wide alpha ∧
    (∀ r wide1 alpha1,
      AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows inst sem_prefix hash state wide alpha =
        Result.ok (r, wide1, alpha1) →
      CanonArrF wide1 ∧ CanonArrF alpha1 ∧ (∀ atp st1 run, r = core.result.Result.Ok (atp, st1, run) → CanonF run)) := by
  let Post : (core.result.Result (Usize × Array U8 32#usize × Q) AspisV2.aspis_r1_cost_probe.verifier.Error × Array Q 17#usize × Array Q 10#usize) → Prop :=
    fun res => CanonArrF res.2.1 ∧ CanonArrF res.2.2 ∧ (∀ atp st1 run, res.1 = core.result.Result.Ok (atp, st1, run) → CanonF run)
  suffices h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows inst sem_prefix hash state wide alpha =
      AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows inst sem_prefix hash state wide alpha ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows inst sem_prefix hash state wide alpha = Result.ok res → Post res) by
    exact ⟨h.1, fun r w1 a1 hok => h.2 _ hok⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows
    AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows
  rw [eq_aspis_core_field_quintic_Quintic_ZERO]
  have hloop := read_rows_loop_eq_canon inst sem_prefix hash 27 { start := 0#u8, «end» := 27#u8 }
    state wide alpha AspisV2.aspis_core.field.quintic.Quintic.ZERO 32#usize
    (by decide) (by decide) hw ha Quintic_ZERO_canon
  rw [hloop.1]
  apply bind_eq_and_post; intro tup htup
  rcases tup with ⟨state1, wide1, alpha1, running, atp, failure⟩
  obtain ⟨hw1, ha1, hr1⟩ := hloop.2 _ htup
  cases failure with
  | none =>
    exact ⟨rfl, fun res h => by
      change Result.ok (core.result.Result.Ok (atp, state1, running), wide1, alpha1) = Result.ok res at h
      rw [Result.ok.injEq] at h; subst h
      exact ⟨hw1, ha1, fun _ _ _ hok => by simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨_, _, rfl⟩; exact hr1⟩⟩
  | some e =>
    exact ⟨rfl, fun res h => by
      change Result.ok (core.result.Result.Err e, wide1, alpha1) = Result.ok res at h
      rw [Result.ok.injEq] at h; subst h
      exact ⟨hw1, ha1, fun _ _ _ hok => by cases hok⟩⟩

/-! ## Section 3: `circle_point_from_param_f` and `sample_ood_f_simul` -/

theorem circle_point_from_param_f_eq_canon (t : Q) (ht : CanonF t) :
    AspisV2Pin8.aspis_core.field.quintic.circle_point_from_param_f t =
      AspisV2.aspis_core.field.quintic.circle_point_from_param_f t ∧
    (∀ pt, AspisV2.aspis_core.field.quintic.circle_point_from_param_f t = Result.ok (some pt) → CanonQCP pt) := by
  let Post : Option QCP → Prop := fun o => match o with | some pt => CanonQCP pt | none => True
  suffices h : AspisV2Pin8.aspis_core.field.quintic.circle_point_from_param_f t =
      AspisV2.aspis_core.field.quintic.circle_point_from_param_f t ∧
      (∀ res, AspisV2.aspis_core.field.quintic.circle_point_from_param_f t = Result.ok res → Post res) by
    exact ⟨h.1, fun pt hpt => h.2 _ hpt⟩
  unfold AspisV2Pin8.aspis_core.field.quintic.circle_point_from_param_f
    AspisV2.aspis_core.field.quintic.circle_point_from_param_f
  rw [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add,
    eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_Quintic_double,
    eq_pin9_inv_f]
  apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
  apply bind_lift_eq_post; intro _ _; apply bind_eq_and_post; intro _ _
  apply bind_lift_eq_post; intro _ _; apply bind_eq_and_post; intro _ _
  apply bind_lift_eq_post; intro _ _
  split_ifs with hz
  · exact ⟨rfl, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
  · have hsq := Quintic_square_eq_canon t ht
    rw [hsq.1]
    apply bind_eq_and_post; intro t2 ht2
    have ht2c := hsq.2 t2 (by rw [hsq.1]; exact ht2)
    apply bind_eq_and_post; intro den hden
    have hdenc : CanonF den := by
      obtain ⟨d', hd', hc⟩ := Quintic_add_canon t2 _ ht2c Quintic_ONE_canon
      rw [hd'] at hden; simp only [Result.ok.injEq] at hden; subst hden; exact hc
    apply bind_eq_and_post; intro o ho
    cases o with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
      exact ⟨trivial, fun res h => by
        rcases result_bind_ok_inv h with ⟨w, hw, h⟩
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok, Result.ok.injEq] at hw
        subst hw; rw [Result.ok.injEq] at h; subst h; trivial⟩
    | some val =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
      have hvalc : CanonF val := inv_f_ok_canon den val ho
      apply bind_eq_and_post; intro num_x hnx
      have hnxc : CanonF num_x :=
        (Quintic_sub_eq_canon _ t2 Quintic_ONE_canon ht2c).2 num_x (by rw [(Quintic_sub_eq_canon _ t2 Quintic_ONE_canon ht2c).1]; exact hnx)
      apply bind_eq_and_post; intro num_y hny
      have hnyc : CanonF num_y :=
        (Quintic_double_eq_canon t ht).2 num_y (by rw [(Quintic_double_eq_canon t ht).1]; exact hny)
      have hmx := Quintic_mul_eq_canon num_x val hnxc hvalc
      have hmy := Quintic_mul_eq_canon num_y val hnyc hvalc
      rw [hmx.1]
      apply bind_eq_and_post; intro q hq
      rw [hmy.1]
      apply bind_eq_and_post; intro q1 hq1
      exact ⟨rfl, fun res hpt => by
        simp only [Result.ok.injEq] at hpt; subst hpt
        exact ⟨hmx.2 q (by rw [hmx.1]; exact hq), hmy.2 q1 (by rw [hmy.1]; exact hq1)⟩⟩

private theorem sample_ood_f_simul_loop0_loop0_eq_canon {H : Type _}
    (inst : AspisV2.aspis_core.digest.Digest32 H) (hash : H)
    (pts : Array QCP 3#usize) (counters : Array U8 3#usize) (draw : U8)
    (hpts : CanonArrQCP pts) :
    ∀ (steps : ℕ) (buf : Array U8 36#usize) (block : Array U8 32#usize) (c : U8),
      c.val ≤ 256 → 256 - c.val = steps →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 inst hash buf block pts counters draw c =
        AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 inst hash buf block pts counters draw c ∧
      (∀ res,
        AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 inst hash buf block pts counters draw c =
          Result.ok res →
        CanonArrQCP res.2.2.1) := by
  have homax : AspisV2.aspis_r1_cost_probe.f5w24_verify.OOD_MAX_ATTEMPTS.val = 16 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.OOD_MAX_ATTEMPTS; rfl
  have hunfold_p : ∀ buf block c,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 inst hash buf block pts counters draw c =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body inst hash pts counters draw buf block c >>= fun r =>
        match r with
        | ControlFlow.cont (b, bl, c') =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 inst hash b bl pts counters draw c'
        | ControlFlow.done x => Result.ok x) := by
    intro buf block c
    conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have hunfold_o : ∀ buf block c,
      AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 inst hash buf block pts counters draw c =
      (AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body inst hash pts counters draw buf block c >>= fun r =>
        match r with
        | ControlFlow.cont (b, bl, c') =>
          AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 inst hash b bl pts counters draw c'
        | ControlFlow.done x => Result.ok x) := by
    intro buf block c
    conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro buf block c _ hst
    have h256 : c.val < 256 := c.hBounds; omega
  | succ steps ih =>
    intro buf block c hle hst
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body
    rw [eq_aspis_r1_cost_probe_f5w24_verify_OOD_MAX_ATTEMPTS,
      eq_aspis_core_field_quintic_ordinary_sample_f]
    by_cases hlt : c < AspisV2.aspis_r1_cost_probe.f5w24_verify.OOD_MAX_ATTEMPTS
    · simp only [hlt, ↓reduceIte, bind_assoc_local]
      have hclt : c.val < 16 := by change c.val < AspisV2.aspis_r1_cost_probe.f5w24_verify.OOD_MAX_ATTEMPTS.val at hlt; omega
      apply bind_eq_and_post; intro buf1 _
      apply bind_eq_and_post; intro _ _
      apply bind_lift_eq_post; intro _ _
      apply bind_eq_and_post; intro block1 _
      apply bind_eq_and_post; intro t ht
      have hcp := circle_point_from_param_f_eq_canon t (ordinary_sample_f_canon block1 t ht)
      rw [hcp.1]
      apply bind_eq_and_post; intro o ho
      cases o with
      | none =>
        simp only [bind_assoc_tc, bind_assoc_local]
        apply bind_lift_eq_post; intro c1 hc1
        simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
        have hc1_v : c1.val = c.val + 1 := by
          rw [hc1, Std.U8.wrapping_add_val_eq, UScalar.size_def]; simp only [UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by change c.val + 1 < 256; omega)
        exact ih buf1 block1 c1 (by omega) (by omega)
      | some pt =>
        simp only [bind_assoc_tc, bind_assoc_local]
        have hptc := hcp.2 pt ho
        apply bind_lift_eq_post; intro idx hidx
        apply bind_eq_and_post; intro a ha_u
        apply bind_lift_eq_post; intro _ _
        apply bind_eq_and_post; intro a1 _
        simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
        exact ⟨trivial, fun res h => by
          rw [Result.ok.injEq] at h; subst h
          by_cases hd3 : idx.val < 3
          · obtain ⟨a', ha', hself, hoth⟩ := arr_update_ok pts idx pt hd3
            rw [ha'] at ha_u; simp only [Result.ok.injEq] at ha_u; subst ha_u
            intro k hk q hq; by_cases hkeq : k = idx.val
            · subst hkeq; rw [hself] at hq; cases hq; exact hptc
            · rw [hoth k hkeq] at hq; exact hpts k hk q hq
          · have hge3 : pts.val.length ≤ idx.val := by rw [pts.property]; change 3 ≤ idx.val; omega
            simp [Array.update, List.getElem?_eq_none hge3] at ha_u⟩
    · simp only [hlt, ↓reduceIte, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
      exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; exact hpts⟩

private theorem sample_ood_f_simul_loop0_eq_canon {H : Type _}
    (inst : AspisV2.aspis_core.digest.Digest32 H) (hash : H) :
    ∀ (steps : ℕ) (buf : Array U8 36#usize) (block : Array U8 32#usize)
      (pts : Array QCP 3#usize) (counters : Array U8 3#usize) (draw : U8),
      draw.val ≤ 3 → 3 - draw.val = steps → CanonArrQCP pts →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 inst hash buf block pts counters draw =
        AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 inst hash buf block pts counters draw ∧
      (∀ res,
        AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 inst hash buf block pts counters draw =
          Result.ok res →
        match res with | some (pts1, _) => CanonArrQCP pts1 | none => True) := by
  have hunfold_p : ∀ buf block pts counters draw,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 inst hash buf block pts counters draw =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body inst hash buf block pts counters draw >>= fun r =>
        match r with
        | ControlFlow.cont (b, bl, p, ct, dr) =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 inst hash b bl p ct dr
        | ControlFlow.done x => Result.ok x) := by
    intro buf block pts counters draw
    conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have hunfold_o : ∀ buf block pts counters draw,
      AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 inst hash buf block pts counters draw =
      (AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body inst hash buf block pts counters draw >>= fun r =>
        match r with
        | ControlFlow.cont (b, bl, p, ct, dr) =>
          AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 inst hash b bl p ct dr
        | ControlFlow.done x => Result.ok x) := by
    intro buf block pts counters draw
    conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro buf block pts counters draw hle hst hpts
    have hge : ¬ draw < 3#u8 := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body
    simp only [hge, ↓reduceIte,
      eq_aspis_core_field_quintic_QuinticCirclePoint_Insts_CoreCmpPartialEqQuinticCirclePoint_eq,
      bind_assoc_local]
    apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
    apply bind_eq_and_post; intro b _
    split_ifs
    · simp only [Aeneas.Std.bind_tc_ok]; exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
    · simp only [bind_assoc_tc, bind_assoc_local]
      apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro b1 _
      split_ifs
      · simp only [Aeneas.Std.bind_tc_ok]; exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
      · simp only [bind_assoc_tc, bind_assoc_local]
        apply bind_eq_and_post; intro b2 _
        split_ifs
        · simp only [Aeneas.Std.bind_tc_ok]; exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
        · simp only [bind_assoc_tc, bind_assoc_local]
          apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
          apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
          apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
          apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
          apply bind_lift_eq_post; intro _ _; apply bind_eq_and_post; intro _ _
          simp only [Aeneas.Std.bind_tc_ok]
          exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; exact hpts⟩
  | succ steps ih =>
    intro buf block pts counters draw hle hst hpts
    have hlt : draw < 3#u8 := by change draw.val < 3; omega
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body
    simp only [hlt, ↓reduceIte, bind_assoc_local]
    apply bind_eq_and_post; intro a _
    have hinner := sample_ood_f_simul_loop0_loop0_eq_canon inst hash pts counters draw hpts 256 a block 0#u8 (by decide) (by decide)
    rw [hinner.1]
    apply bind_eq_and_post; intro tup htup
    rcases tup with ⟨buf1, block1, pts1, counters1, found⟩
    have hpts1 := hinner.2 _ htup
    cases found with
    | false =>
      change (Result.ok (ControlFlow.done none) >>= _) = (Result.ok (ControlFlow.done none) >>= _) ∧
        (∀ res, (Result.ok (ControlFlow.done none) >>= _) = Result.ok res → _)
      simp only [Aeneas.Std.bind_tc_ok]
      exact ⟨trivial, fun res h => by rw [Result.ok.injEq] at h; subst h; trivial⟩
    | true =>
      change ((lift (Std.U8.wrapping_add draw 1#u8) >>= fun draw1 => Result.ok (ControlFlow.cont (buf1, block1, pts1, counters1, draw1))) >>= _) =
        ((lift (Std.U8.wrapping_add draw 1#u8) >>= fun draw1 => Result.ok (ControlFlow.cont (buf1, block1, pts1, counters1, draw1))) >>= _) ∧
        (∀ res, ((lift (Std.U8.wrapping_add draw 1#u8) >>= fun draw1 => Result.ok (ControlFlow.cont (buf1, block1, pts1, counters1, draw1))) >>= _) = Result.ok res → _)
      simp only [bind_assoc_tc]
      apply bind_lift_eq_post; intro d1 hd1
      simp only [Aeneas.Std.bind_tc_ok]
      have hd1_v : d1.val = draw.val + 1 := by
        rw [hd1, Std.U8.wrapping_add_val_eq, UScalar.size_def]; simp only [UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by change draw.val + 1 < 256; omega)
      exact ih buf1 block1 pts1 counters1 d1 (by omega) (by omega) hpts1

theorem sample_ood_f_simul_eq_canon {H : Type _} (inst : AspisV2.aspis_core.digest.Digest32 H)
    (state : Array U8 32#usize) (r27 : Slice U8) (hash : H) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul inst state r27 hash =
      AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul inst state r27 hash ∧
    (∀ pts next,
      AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul inst state r27 hash =
        Result.ok (some (pts, next)) →
      CanonArrQCP pts) := by
  let Post : Option (Array QCP 3#usize × Array U8 32#usize) → Prop :=
    fun o => match o with | some (pts, _) => CanonArrQCP pts | none => True
  suffices h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul inst state r27 hash =
      AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul inst state r27 hash ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul inst state r27 hash = Result.ok res → Post res) by
    exact ⟨h.1, fun pts next hok => h.2 _ hok⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul
    AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul
  rw [eq_aspis_core_field_quintic_Quintic_ZERO]
  apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
  apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
  apply bind_lift_eq_post; intro _ _; apply bind_eq_and_post; intro _ _
  apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
  apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
  apply bind_lift_eq_post; intro _ _; apply bind_eq_and_post; intro _ _
  apply bind_eq_and_post; intro a _
  have hpts0 : CanonArrQCP (Array.repeat 3#usize ({ x := AspisV2.aspis_core.field.quintic.Quintic.ZERO,
                                                    y := AspisV2.aspis_core.field.quintic.Quintic.ZERO } : QCP)) := by
    intro i hi pt hpt
    rw [arr_repeat_getElem? 3#usize _ i hi] at hpt; cases hpt
    exact ⟨Quintic_ZERO_canon, Quintic_ZERO_canon⟩
  exact sample_ood_f_simul_loop0_eq_canon inst hash 3 a _ _ _ 0#u8 (by decide) (by decide) hpts0

end V2.NKRefine.FoldpinVerifyRows
