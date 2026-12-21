import JointBaseRefine
import CoinValues

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

/-! ### 1. Componentwise 4-lane inverse line transform on Quintics -/

theorem eval5_scale (s a b c d e : M) :
    eval5 (a * s) (b * s) (c * s) (d * s) (e * s) = eval5 a b c d e * algebraMap M F s := by
  simp only [eval5, map_mul]; ring

theorem line_limb_step (a0 a1 a2 a3 : U32) (lxu lyu : U64)
    (c0 : CanonM31 a0) (c1 : CanonM31 a1) (c2 : CanonM31 a2) (c3 : CanonM31 a3)
    (hlx : lxu.val < V2.Sound.p) (hly : lyu.val < V2.Sound.p) :
    let u0 := UScalar.cast .U64 a0
    let u1 := UScalar.cast .U64 a1
    let u2 := UScalar.cast .U64 a2
    let u3 := UScalar.cast .U64 a3
    let u := U64.wrapping_add u0 u1
    let t := U64.wrapping_add u2 u3
    let a := fold64 (U64.wrapping_mul (U64.wrapping_sub (U64.wrapping_add u0 P_U64) u1) lxu)
    let b := fold64 (U64.wrapping_mul (U64.wrapping_sub (U64.wrapping_add u3 P_U64) u2) lyu)
    ∃ z0 z1 z2 z3,
      red1 (U64.wrapping_add u t) = Result.ok z0 ∧
      red1 (U64.wrapping_add a b) = Result.ok z1 ∧
      red1 (U64.wrapping_sub (U64.wrapping_add u (U64.wrapping_mul 2#u64 P_U64)) t) = Result.ok z2 ∧
      red1 (U64.wrapping_sub (U64.wrapping_add a (U64.wrapping_mul 4#u64 P_U64)) b) = Result.ok z3 ∧
      CanonM31 z0 ∧ CanonM31 z1 ∧ CanonM31 z2 ∧ CanonM31 z3 ∧
      absM31 z0 = absM31 a0 + absM31 a1 + absM31 a2 + absM31 a3 ∧
      absM31 z1 = (absM31 a0 - absM31 a1) * (lxu.val : M) + (absM31 a3 - absM31 a2) * (lyu.val : M) ∧
      absM31 z2 = absM31 a0 + absM31 a1 - absM31 a2 - absM31 a3 ∧
      absM31 z3 = (absM31 a0 - absM31 a1) * (lxu.val : M) - (absM31 a3 - absM31 a2) * (lyu.val : M) := by
  have hp : P_U64.val = 2147483647 := by rw [P_U64]; rfl
  have h64 : UScalar.size .U64 = 18446744073709551616 := by rw [UScalar.size_def]; rfl
  have hc0 : a0.val < 2147483647 := c0
  have hc1 : a1.val < 2147483647 := c1
  have hc2 : a2.val < 2147483647 := c2
  have hc3 : a3.val < 2147483647 := c3
  have hlx' : lxu.val < 2147483647 := hlx
  have hly' : lyu.val < 2147483647 := hly
  have hu0 : (UScalar.cast .U64 a0).val = a0.val := U32.cast_U64_val_eq a0
  have hu1 : (UScalar.cast .U64 a1).val = a1.val := U32.cast_U64_val_eq a1
  have hu2 : (UScalar.cast .U64 a2).val = a2.val := U32.cast_U64_val_eq a2
  have hu3 : (UScalar.cast .U64 a3).val = a3.val := U32.cast_U64_val_eq a3
  let u0 := UScalar.cast .U64 a0
  let u1 := UScalar.cast .U64 a1
  let u2 := UScalar.cast .U64 a2
  let u3 := UScalar.cast .U64 a3
  let u := U64.wrapping_add u0 u1
  let t := U64.wrapping_add u2 u3
  have hu : u.val = a0.val + a1.val := by
    rw [show u = _ from rfl, U64.wrapping_add_val_eq, hu0, hu1, h64]
    exact Nat.mod_eq_of_lt (by omega)
  have ht : t.val = a2.val + a3.val := by
    rw [show t = _ from rfl, U64.wrapping_add_val_eq, hu2, hu3, h64]
    exact Nat.mod_eq_of_lt (by omega)
  let i4 := U64.wrapping_add u0 P_U64
  have hi4 : i4.val = a0.val + 2147483647 := by
    rw [show i4 = _ from rfl, U64.wrapping_add_val_eq, hu0, hp, h64]
    exact Nat.mod_eq_of_lt (by omega)
  let i5 := U64.wrapping_sub i4 u1
  have hi5 : i5.val = a0.val + 2147483647 - a1.val := by
    rw [show i5 = _ from rfl, u64_sub_no_wrap i4 u1 (by rw [hi4, hu1]; omega), hi4, hu1]
  let i6 := U64.wrapping_mul i5 lxu
  have hi6_lt : i5.val * lxu.val < 2 * 2147483647 * 2147483647 := by
    have h1 : i5.val ≤ 2 * 2147483647 := by omega
    calc i5.val * lxu.val ≤ (2 * 2147483647) * lxu.val := Nat.mul_le_mul_right _ h1
      _ < (2 * 2147483647) * 2147483647 := Nat.mul_lt_mul_of_pos_left hlx' (by decide)
  have hi6 : i6.val = i5.val * lxu.val := by
    rw [show i6 = _ from rfl, U64.wrapping_mul_val_eq, h64]
    exact Nat.mod_eq_of_lt (by omega)
  let a := fold64 i6
  have ha_lt : a.val < 4 * 2147483647 := by
    rw [show a = fold64 i6 from rfl, fold_val, mersenneFold, hi6]
    omega
  have ha_mod : (a.val : M) = (absM31 a0 - absM31 a1) * (lxu.val : M) := by
    rw [show a = fold64 i6 from rfl, fold_val, mersenneFold_residue, hi6, Nat.cast_mul, hi5]
    have hsub : ((a0.val + 2147483647 - a1.val : ℕ) : M) = absM31 a0 - absM31 a1 := by
      have hle : a1.val ≤ a0.val + 2147483647 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add]
      have hp0 : ((2147483647 : ℕ) : M) = 0 := by decide
      rw [hp0, add_zero]; rfl
    rw [hsub]
  let i7 := U64.wrapping_add u3 P_U64
  have hi7 : i7.val = a3.val + 2147483647 := by
    rw [show i7 = _ from rfl, U64.wrapping_add_val_eq, hu3, hp, h64]
    exact Nat.mod_eq_of_lt (by omega)
  let i8 := U64.wrapping_sub i7 u2
  have hi8 : i8.val = a3.val + 2147483647 - a2.val := by
    rw [show i8 = _ from rfl, u64_sub_no_wrap i7 u2 (by rw [hi7, hu2]; omega), hi7, hu2]
  let i9 := U64.wrapping_mul i8 lyu
  have hi9_lt : i8.val * lyu.val < 2 * 2147483647 * 2147483647 := by
    have h1 : i8.val ≤ 2 * 2147483647 := by omega
    calc i8.val * lyu.val ≤ (2 * 2147483647) * lyu.val := Nat.mul_le_mul_right _ h1
      _ < (2 * 2147483647) * 2147483647 := Nat.mul_lt_mul_of_pos_left hly' (by decide)
  have hi9 : i9.val = i8.val * lyu.val := by
    rw [show i9 = _ from rfl, U64.wrapping_mul_val_eq, h64]
    exact Nat.mod_eq_of_lt (by omega)
  let b := fold64 i9
  have hb_lt : b.val < 4 * 2147483647 := by
    rw [show b = fold64 i9 from rfl, fold_val, mersenneFold, hi9]
    omega
  have hb_mod : (b.val : M) = (absM31 a3 - absM31 a2) * (lyu.val : M) := by
    rw [show b = fold64 i9 from rfl, fold_val, mersenneFold_residue, hi9, Nat.cast_mul, hi8]
    have hsub : ((a3.val + 2147483647 - a2.val : ℕ) : M) = absM31 a3 - absM31 a2 := by
      have hle : a2.val ≤ a3.val + 2147483647 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add]
      have hp0 : ((2147483647 : ℕ) : M) = 0 := by decide
      rw [hp0, add_zero]; rfl
    rw [hsub]
  -- z0 = red1 (u + t)
  have hut : (U64.wrapping_add u t).val = u.val + t.val := by
    rw [U64.wrapping_add_val_eq, h64]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨z0, ez0, cz0, vz0⟩ := red1_refines (U64.wrapping_add u t) (by rw [hut]; omega)
  -- z1 = red1 (a + b)
  have hab : (U64.wrapping_add a b).val = a.val + b.val := by
    rw [U64.wrapping_add_val_eq, h64]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨z1, ez1, cz1, vz1⟩ := red1_refines (U64.wrapping_add a b) (by rw [hab]; omega)
  -- z2 = red1 (u + 2*P - t)
  have h2p : (U64.wrapping_mul 2#u64 P_U64).val = 2 * 2147483647 := by
    rw [U64.wrapping_mul_val_eq, hp, UScalar.ofNatCore_val_eq, h64]
  have hu2p : (U64.wrapping_add u (U64.wrapping_mul 2#u64 P_U64)).val = u.val + 2 * 2147483647 := by
    rw [U64.wrapping_add_val_eq, h2p, h64]; exact Nat.mod_eq_of_lt (by omega)
  have hu2pt : (U64.wrapping_sub (U64.wrapping_add u (U64.wrapping_mul 2#u64 P_U64)) t).val =
      u.val + 2 * 2147483647 - t.val := by
    rw [u64_sub_no_wrap _ t (by rw [hu2p]; omega), hu2p]
  obtain ⟨z2, ez2, cz2, vz2⟩ := red1_refines
    (U64.wrapping_sub (U64.wrapping_add u (U64.wrapping_mul 2#u64 P_U64)) t) (by rw [hu2pt]; omega)
  -- z3 = red1 (a + 4*P - b)
  have h4p : (U64.wrapping_mul 4#u64 P_U64).val = 4 * 2147483647 := by
    rw [U64.wrapping_mul_val_eq, hp, UScalar.ofNatCore_val_eq, h64]
  have ha4p : (U64.wrapping_add a (U64.wrapping_mul 4#u64 P_U64)).val = a.val + 4 * 2147483647 := by
    rw [U64.wrapping_add_val_eq, h4p, h64]; exact Nat.mod_eq_of_lt (by omega)
  have ha4pb : (U64.wrapping_sub (U64.wrapping_add a (U64.wrapping_mul 4#u64 P_U64)) b).val =
      a.val + 4 * 2147483647 - b.val := by
    rw [u64_sub_no_wrap _ b (by rw [ha4p]; omega), ha4p]
  obtain ⟨z3, ez3, cz3, vz3⟩ := red1_refines
    (U64.wrapping_sub (U64.wrapping_add a (U64.wrapping_mul 4#u64 P_U64)) b) (by rw [ha4pb]; omega)
  refine ⟨z0, z1, z2, z3, ez0, ez1, ez2, ez3, cz0, cz1, cz2, cz3, ?_, ?_, ?_, ?_⟩
  · rw [vz0, hut, hu, ht]; push_cast; simp only [absM31]; ring
  · rw [vz1, hab, Nat.cast_add, ha_mod, hb_mod]
  · rw [vz2, hu2pt, Nat.cast_sub (by omega), Nat.cast_add, hu, ht]
    have h2p0 : ((2 * 2147483647 : ℕ) : M) = 0 := by decide
    rw [h2p0, add_zero]; push_cast; simp only [absM31]; ring
  · rw [vz3, ha4pb, Nat.cast_sub (by omega), Nat.cast_add]
    have h4p0 : ((4 * 2147483647 : ℕ) : M) = 0 := by decide
    rw [h4p0, add_zero, ha_mod, hb_mod]

theorem line_sums_inner_refines (v0 v1 v2 v3 : Quintic) (lxu lyu : U64)
    (cv0 : CanonF v0) (cv1 : CanonF v1) (cv2 : CanonF v2) (cv3 : CanonF v3)
    (hlx : lxu.val < V2.Sound.p) (hly : lyu.val < V2.Sound.p) :
    ∀ rem (l : Usize) (o0 o1 o2 o3 : Array U32 5#usize),
      l.val + rem = 5 →
      (∀ j < l.val, ∃ x0 x1 x2 x3,
        o0.val[j]? = some x0 ∧ o1.val[j]? = some x1 ∧ o2.val[j]? = some x2 ∧ o3.val[j]? = some x3 ∧
        CanonM31 x0 ∧ CanonM31 x1 ∧ CanonM31 x2 ∧ CanonM31 x3 ∧
        absM31 x0 = absM31 (limb v0 j) + absM31 (limb v1 j) + absM31 (limb v2 j) + absM31 (limb v3 j) ∧
        absM31 x1 = (absM31 (limb v0 j) - absM31 (limb v1 j)) * (lxu.val : M) +
          (absM31 (limb v3 j) - absM31 (limb v2 j)) * (lyu.val : M) ∧
        absM31 x2 = absM31 (limb v0 j) + absM31 (limb v1 j) - absM31 (limb v2 j) - absM31 (limb v3 j) ∧
        absM31 x3 = (absM31 (limb v0 j) - absM31 (limb v1 j)) * (lxu.val : M) -
          (absM31 (limb v3 j) - absM31 (limb v2 j)) * (lyu.val : M)) →
      ∃ o0' o1' o2' o3',
        line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0 o1 o2 o3 l =
          Result.ok (v0, v1, v2, v3, o0', o1', o2', o3') ∧
        CanonF o0' ∧ CanonF o1' ∧ CanonF o2' ∧ CanonF o3' ∧
        absF o0' = absF v0 + absF v1 + absF v2 + absF v3 ∧
        absF o1' = (absF v0 - absF v1) * algebraMap M F (lxu.val : M) +
          (absF v3 - absF v2) * algebraMap M F (lyu.val : M) ∧
        absF o2' = absF v0 + absF v1 - absF v2 - absF v3 ∧
        absF o3' = (absF v0 - absF v1) * algebraMap M F (lxu.val : M) -
          (absF v3 - absF v2) * algebraMap M F (lyu.val : M) := by
  intro rem
  induction rem with
  | zero =>
    intro l o0 o1 o2 o3 hlr hinv
    have hge : ¬ l < 5#usize := by intro h; simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq] at h; omega
    have hbody : line_sums_half_g_loop0_loop0.body lxu lyu v0 v1 v2 v3 o0 o1 o2 o3 l =
        Result.ok (ControlFlow.done (v0, v1, v2, v3, o0, o1, o2, o3)) := by
      simp only [line_sums_half_g_loop0_loop0.body, hge, ↓reduceIte]
    have hlimb : ∀ j < 5,
        CanonM31 (limb o0 j) ∧ CanonM31 (limb o1 j) ∧ CanonM31 (limb o2 j) ∧ CanonM31 (limb o3 j) ∧
        absM31 (limb o0 j) = absM31 (limb v0 j) + absM31 (limb v1 j) + absM31 (limb v2 j) + absM31 (limb v3 j) ∧
        absM31 (limb o1 j) = (absM31 (limb v0 j) - absM31 (limb v1 j)) * (lxu.val : M) +
          (absM31 (limb v3 j) - absM31 (limb v2 j)) * (lyu.val : M) ∧
        absM31 (limb o2 j) = absM31 (limb v0 j) + absM31 (limb v1 j) - absM31 (limb v2 j) - absM31 (limb v3 j) ∧
        absM31 (limb o3 j) = (absM31 (limb v0 j) - absM31 (limb v1 j)) * (lxu.val : M) -
          (absM31 (limb v3 j) - absM31 (limb v2 j)) * (lyu.val : M) := by
      intro j hj
      obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, rest⟩ := hinv j (by omega)
      have hl0 : limb o0 j = x0 := by simp [limb, h0]
      have hl1 : limb o1 j = x1 := by simp [limb, h1]
      have hl2 : limb o2 j = x2 := by simp [limb, h2]
      have hl3 : limb o3 j = x3 := by simp [limb, h3]
      rw [hl0, hl1, hl2, hl3]; exact rest
    obtain ⟨c00, c10, c20, c30, e00, e10, e20, e30⟩ := hlimb 0 (by decide)
    obtain ⟨c01, c11, c21, c31, e01, e11, e21, e31⟩ := hlimb 1 (by decide)
    obtain ⟨c02, c12, c22, c32, e02, e12, e22, e32⟩ := hlimb 2 (by decide)
    obtain ⟨c03, c13, c23, c33, e03, e13, e23, e33⟩ := hlimb 3 (by decide)
    obtain ⟨c04, c14, c24, c34, e04, e14, e24, e34⟩ := hlimb 4 (by decide)
    refine ⟨o0, o1, o2, o3, ?_, ⟨c00, c01, c02, c03, c04⟩, ⟨c10, c11, c12, c13, c14⟩,
      ⟨c20, c21, c22, c23, c24⟩, ⟨c30, c31, c32, c33, c34⟩, ?_, ?_, ?_, ?_⟩
    · unfold line_sums_half_g_loop0_loop0; rw [loop]; simp only [hbody, bind_ok]
    · simp only [absF, e00, e01, e02, e03, e04, eval5_add]
    · simp only [absF, e10, e11, e12, e13, e14, eval5_add, eval5_scale, eval5_sub]
    · simp only [absF, e20, e21, e22, e23, e24, eval5_sub, eval5_add]
    · simp only [absF, e30, e31, e32, e33, e34, eval5_sub, eval5_scale]
  | succ rem ih =>
    intro l o0 o1 o2 o3 hlr hinv
    have hlt : l.val < 5 := by omega
    have hlt' : l < 5#usize := by simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨a0, ha0_idx, ha0_get⟩ := array_index_ok v0 l hlt
    obtain ⟨a1, ha1_idx, ha1_get⟩ := array_index_ok v1 l hlt
    obtain ⟨a2, ha2_idx, ha2_get⟩ := array_index_ok v2 l hlt
    obtain ⟨a3, ha3_idx, ha3_get⟩ := array_index_ok v3 l hlt
    have hl0 : limb v0 l.val = a0 := by simp [limb, ha0_get]
    have hl1 : limb v1 l.val = a1 := by simp [limb, ha1_get]
    have hl2 : limb v2 l.val = a2 := by simp [limb, ha2_get]
    have hl3 : limb v3 l.val = a3 := by simp [limb, ha3_get]
    have c_at : ∀ q : Quintic, CanonF q → ∀ j < 5, CanonM31 (limb q j) := by
      intro q cq j hj
      match j with
      | 0 => exact cq.1
      | 1 => exact cq.2.1
      | 2 => exact cq.2.2.1
      | 3 => exact cq.2.2.2.1
      | 4 => exact cq.2.2.2.2
    obtain ⟨z0, z1, z2, z3, ez0, ez1, ez2, ez3, cz0, cz1, cz2, cz3, vz0, vz1, vz2, vz3⟩ :=
      line_limb_step a0 a1 a2 a3 lxu lyu
        (hl0 ▸ c_at v0 cv0 l.val hlt) (hl1 ▸ c_at v1 cv1 l.val hlt)
        (hl2 ▸ c_at v2 cv2 l.val hlt) (hl3 ▸ c_at v3 cv3 l.val hlt) hlx hly
    obtain ⟨a4, ea4, ha4_at, ha4_ne⟩ := array_update_ok o0 l z0 hlt
    obtain ⟨a5, ea5, ha5_at, ha5_ne⟩ := array_update_ok o1 l z1 hlt
    obtain ⟨a6, ea6, ha6_at, ha6_ne⟩ := array_update_ok o2 l z2 hlt
    obtain ⟨a7, ea7, ha7_at, ha7_ne⟩ := array_update_ok o3 l z3 hlt
    have hsz : 5 < UScalar.size .Usize := UScalar.hSize 5#usize
    have hl1' : (Usize.wrapping_add l 1#usize).val = l.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbody : line_sums_half_g_loop0_loop0.body lxu lyu v0 v1 v2 v3 o0 o1 o2 o3 l =
        Result.ok (ControlFlow.cont (v0, v1, v2, v3, a4, a5, a6, a7, Usize.wrapping_add l 1#usize)) := by
      simp only [line_sums_half_g_loop0_loop0.body, hlt', ↓reduceIte,
        ha0_idx, ha1_idx, ha2_idx, ha3_idx, fold_eq, ez0, ez1, ez2, ez3,
        ea4, ea5, ea6, ea7, bind_ok, bind_lift]
    obtain ⟨o0', o1', o2', o3', hrec, rest⟩ :=
      ih (Usize.wrapping_add l 1#usize) a4 a5 a6 a7 (by omega) (by
        intro j hj
        by_cases hjeq : j = l.val
        · subst hjeq
          refine ⟨z0, z1, z2, z3, ha4_at, ha5_at, ha6_at, ha7_at, cz0, cz1, cz2, cz3, ?_⟩
          rw [hl0, hl1, hl2, hl3]
          exact ⟨vz0, vz1, vz2, vz3⟩
        · obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, hrest⟩ := hinv j (by omega)
          exact ⟨x0, x1, x2, x3, (ha4_ne j hjeq).trans h0, (ha5_ne j hjeq).trans h1,
            (ha6_ne j hjeq).trans h2, (ha7_ne j hjeq).trans h3, hrest⟩)
    refine ⟨o0', o1', o2', o3', ?_, rest⟩
    unfold line_sums_half_g_loop0_loop0; rw [loop]; simp only [hbody, Aeneas.Std.uncurry, bind_ok]
    exact hrec

/-! ### 2. Outer query loop `line_sums_half_g_loop0` -/

def foldedHalfF (x : Bytes) (i : Fin 21) (l : Lane) (half : ℕ) : F :=
  readF (slice x (928 * i.val + 736) 160) (2 * l.val + half)

def LineTermOK (x : Bytes) (lines : Fin 21 → Line₁) (half : ℕ)
    (terms : Array (Array Quintic 21#usize) 5#usize) (n : ℕ) : Prop :=
  ∀ i : Fin 21, i.val < n →
    let v0 := foldedHalfF x i 0 half
    let v1 := foldedHalfF x i 1 half
    let v2 := foldedHalfF x i 2 half
    let v3 := foldedHalfF x i 3 half
    let lx : F := algebraMap M F (divisor (lines i) 2)⁻¹
    let ly : F := algebraMap M F (divisor (lines i) 3)⁻¹
    ∃ r0 r1 r2 r3 r4 t0 t1 t2 t3 t4,
      terms.val[0]? = some r0 ∧ r0.val[i.val]? = some t0 ∧
      terms.val[1]? = some r1 ∧ r1.val[i.val]? = some t1 ∧
      terms.val[2]? = some r2 ∧ r2.val[i.val]? = some t2 ∧
      terms.val[3]? = some r3 ∧ r3.val[i.val]? = some t3 ∧
      terms.val[4]? = some r4 ∧ r4.val[i.val]? = some t4 ∧
      CanonF t0 ∧ CanonF t1 ∧ CanonF t2 ∧ CanonF t3 ∧ CanonF t4 ∧
      absF t0 = v0 + v1 + v2 + v3 ∧
      absF t1 = (v0 - v1) * lx + (v3 - v2) * ly ∧
      absF t2 = v0 + v1 - v2 - v3 ∧
      absF t3 = (v0 - v1) * lx - (v3 - v2) * ly ∧
      absF t4 = foldedHalfF x i (lines i).2 half

theorem line_sums_loop0_refines (openings : Slice U8) (queries : Array U32 21#usize)
    (geo : QueryGeometryF5) (half_idx : Usize)
    (xfull : Bytes) (lines : Fin 21 → Line₁)
    (hlen : openings.val.length = 19488)
    (hok : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val + 736) 160) 160)
    (hids : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val)
    (hgeo : GeoValues xfull lines geo)
    (hhalf : half_idx.val < 2) :
    ∀ rem (i : Usize) (terms : Array (Array Quintic 21#usize) 5#usize),
      i.val + rem = 21 →
      LineTermOK (bytes openings.val) lines half_idx.val terms i.val →
      ∃ terms',
        line_sums_half_g_loop0 openings queries geo half_idx terms i = Result.ok terms' ∧
        LineTermOK (bytes openings.val) lines half_idx.val terms' 21 := by
  have hQval : QUERIES.val = 21 := by unfold QUERIES; decide
  intro rem
  induction rem with
  | zero =>
    intro i terms hir hinv
    have hge : ¬ i < QUERIES := by intro h; simp only [UScalar.lt_equiv, hQval] at h; omega
    have hbody : line_sums_half_g_loop0.body openings queries geo half_idx terms i =
        Result.ok (ControlFlow.done terms) := by
      simp only [line_sums_half_g_loop0.body, hge, ↓reduceIte]
    refine ⟨terms, ?_, by simpa [show i.val = 21 by omega] using hinv⟩
    unfold line_sums_half_g_loop0; rw [loop]; simp only [hbody, bind_ok]
  | succ rem ih =>
    intro i terms hir hinv
    have hlt : i.val < 21 := by omega
    have hlt' : i < QUERIES := by simp only [UScalar.lt_equiv, hQval]; omega
    let idx : Fin 21 := ⟨i.val, hlt⟩
    have hsz : 19488 < UScalar.size .Usize := by
      have := UScalar.hSize (Slice.len openings); simp only [Slice.len, hlen] at this; exact this
    let i2 := Usize.wrapping_mul i 928#usize
    have hi2 : i2.val = 928 * i.val := by
      rw [show i2 = _ from rfl, Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]; ring
    let i4 := Usize.wrapping_add i2 736#usize
    have hi4 : i4.val = 928 * i.val + 736 := by
      rw [show i4 = _ from rfl, Usize.wrapping_add_val_eq, hi2, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]
    let i8 := Usize.wrapping_add i4 160#usize
    have hi8 : i8.val = 928 * i.val + 896 := by
      rw [show i8 = _ from rfl, Usize.wrapping_add_val_eq, hi4, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨q, eq_slice, hq_bytes⟩ := leaf_slice openings i4 i8 (by omega) (by omega)
    have hq_bytes' : bytes q.val = slice (bytes openings.val) (928 * i.val + 736) 160 := by
      rw [hq_bytes, show i8.val - i4.val = 160 by omega, hi4]
    have hq_len : q.val.length = 160 := by
      have h := congrArg List.length hq_bytes'
      simp only [bytes_length, slice, List.length_take, List.length_drop, hlen] at h
      omega
    have hq_groups : ∀ k < 8, groupOK q k :=
      (groups_ok q 8 (by omega)).mp (by rw [hq_bytes']; exact hok idx)
    -- Read v0, v1, v2, v3 via field_read
    obtain ⟨v0, ev0, cv0_iff, vv0⟩ := field_read q half_idx (by omega)
    let j1 := Usize.wrapping_add 2#usize half_idx
    have hj1 : j1.val = 2 + half_idx.val := by
      rw [show j1 = _ from rfl, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨v1, ev1, cv1_iff, vv1⟩ := field_read q j1 (by omega)
    let j2 := Usize.wrapping_add 4#usize half_idx
    have hj2 : j2.val = 4 + half_idx.val := by
      rw [show j2 = _ from rfl, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨v2, ev2, cv2_iff, vv2⟩ := field_read q j2 (by omega)
    let j3 := Usize.wrapping_add 6#usize half_idx
    have hj3 : j3.val = 6 + half_idx.val := by
      rw [show j3 = _ from rfl, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨v3, ev3, cv3_iff, vv3⟩ := field_read q j3 (by omega)
    have cv0 : CanonF v0 := cv0_iff.mpr (hq_groups _ (by omega))
    have cv1 : CanonF v1 := cv1_iff.mpr (hq_groups _ (by omega))
    have cv2 : CanonF v2 := cv2_iff.mpr (hq_groups _ (by omega))
    have cv3 : CanonF v3 := cv3_iff.mpr (hq_groups _ (by omega))
    -- Geometry inverses lx = inv[2], ly = inv[3]
    obtain ⟨invRow, _, hinvRow, _, hrowGeo⟩ := hgeo.2.2 idx
    have hvec_inv := vec_index_ok geo.inverses i hinvRow
    obtain ⟨_, _, lx, hlx, clx, vlx⟩ := hrowGeo.1 2
    obtain ⟨_, _, ly, hly, cly, vly⟩ := hrowGeo.1 3
    have hlx_idx := array_index_of_getElem? invRow 2#usize hlx
    have hly_idx := array_index_of_getElem? invRow 3#usize hly
    have hlxu : (UScalar.cast .U64 lx).val = lx.val := U32.cast_U64_val_eq lx
    have hlyu : (UScalar.cast .U64 ly).val = ly.val := U32.cast_U64_val_eq ly
    -- Inner loop
    obtain ⟨o01, o11, o21, o31, hinner, co0, co1, co2, co3, vo0, vo1, vo2, vo3⟩ :=
      line_sums_inner_refines v0 v1 v2 v3 (UScalar.cast .U64 lx) (UScalar.cast .U64 ly)
        cv0 cv1 cv2 cv3 (hlxu ▸ clx) (hlyu ▸ cly)
        5 0#usize (Array.repeat 5#usize 0#u32) (Array.repeat 5#usize 0#u32)
        (Array.repeat 5#usize 0#u32) (Array.repeat 5#usize 0#u32) (by decide)
        (by intro j hj; simp at hj)
    -- Update terms[0..3][i]
    obtain ⟨a1, back0, him0, ha1, hb0⟩ := array_index_mut_ok terms 0#usize (by decide)
    obtain ⟨a2, ea2, ha2_at, ha2_ne⟩ := array_update_ok a1 i o01 hlt
    let terms1 := back0 a2
    obtain ⟨a3, back1, him1, ha3, hb1⟩ := array_index_mut_ok terms1 1#usize (by decide)
    obtain ⟨a4, ea4, ha4_at, ha4_ne⟩ := array_update_ok a3 i o11 hlt
    let terms2 := back1 a4
    obtain ⟨a5, back2, him2, ha5, hb2⟩ := array_index_mut_ok terms2 2#usize (by decide)
    obtain ⟨a6, ea6, ha6_at, ha6_ne⟩ := array_update_ok a5 i o21 hlt
    let terms3 := back2 a6
    obtain ⟨a7, back3, him3, ha7, hb3⟩ := array_index_mut_ok terms3 3#usize (by decide)
    obtain ⟨a8, ea8, ha8_at, ha8_ne⟩ := array_update_ok a7 i o31 hlt
    let terms4 := back3 a8
    -- Select lane = queries[i] & 3
    obtain ⟨qi, hqi_idx, hqi_get⟩ := array_index_ok queries i hlt
    have hqi_val : qi.val = (Exchange.line (lines idx)).val := by
      have h := hids idx
      have hat : at21 queries idx = qi := by simp [at21, idx, hqi_get]
      rwa [hat] at h
    have hline_mod : (Exchange.line (lines idx)).val % 4 = (lines idx).2.val := by
      simp only [Exchange.line, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      omega
    have hqi_cast : (UScalar.cast .Usize qi).val = qi.val := by
      have hnb : 32 ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
      have hle : qi.val < 2 ^ UScalarTy.Usize.numBits := by
        have h1 : qi.val < 2 ^ 21 := by rw [hqi_val]; exact (Exchange.line (lines idx)).isLt
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hle
    have hlane_val : ((UScalar.cast .Usize qi) &&& 3#usize).val = (lines idx).2.val := by
      rw [UScalar.val_and, UScalar.ofNatCore_val_eq, hqi_cast, hqi_val]
      change (Exchange.line (lines idx)).val &&& (2 ^ 2 - 1) = (lines idx).2.val
      rw [Nat.and_two_pow_sub_one_eq_mod, hline_mod]
    let v02 : Quintic := match ((UScalar.cast .Usize qi) &&& 3#usize).val with
      | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
    have hv02_c : CanonF v02 := by
      dsimp only [v02]; rw [hlane_val]
      have h := (lines idx).2.isLt
      match h2 : (lines idx).2.val with
      | 0 => exact cv0 | 1 => exact cv1 | 2 => exact cv2 | 3 => exact cv3 | _ + 4 => omega
    have hv02_v : absF v02 = foldedHalfF (bytes openings.val) idx (lines idx).2 half_idx.val := by
      dsimp only [v02]; rw [hlane_val]
      have h := (lines idx).2.isLt
      match h2 : (lines idx).2.val with
      | 0 => simp only [h2, vv0, hq_bytes', foldedHalfF, idx, Nat.mul_zero, Nat.zero_add]
      | 1 => simp only [h2, vv1, hq_bytes', hj1, foldedHalfF, idx, Nat.mul_one]
      | 2 => simp only [h2, vv2, hq_bytes', hj2, foldedHalfF, idx]
      | 3 => simp only [h2, vv3, hq_bytes', hj3, foldedHalfF, idx]
      | _ + 4 => omega
    obtain ⟨a9, back4, him4, ha9, hb4⟩ := array_index_mut_ok terms4 4#usize (by decide)
    obtain ⟨a10, ea10, ha10_at, ha10_ne⟩ := array_update_ok a9 i v02 hlt
    let terms5 := back4 a10
    have hi15 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbody : line_sums_half_g_loop0.body openings queries geo half_idx terms i =
        Result.ok (ControlFlow.cont (terms5, Usize.wrapping_add i 1#usize)) := by
      simp only [line_sums_half_g_loop0.body, hlt', ↓reduceIte,
        opening_bytes_ok, folded_off_ok, folded_leaf_bytes_ok,
        eq_slice, ev0, ev1, ev2, ev3, hvec_inv, hlx_idx, hly_idx, hinner,
        him0, ea2, him1, ea4, him2, ea6, him3, ea8, hqi_idx, him4,
        Aeneas.Std.uncurry, bind_ok, bind_lift, terms5, terms4, terms3, terms2, terms1,
        i2, i4, i8, j1, j2, j3]
      cases hcase : ((UScalar.cast .Usize qi) &&& 3#usize).val with
      | zero =>
        have hv : v02 = v0 := by dsimp only [v02]; rw [hcase]; rfl
        simp only [← hv, ea10, bind_ok]
      | succ n =>
        cases n with
        | zero =>
          have hv : v02 = v1 := by dsimp only [v02]; rw [hcase]; rfl
          simp only [← hv, ea10, bind_ok]
        | succ n =>
          cases n with
          | zero =>
            have hv : v02 = v2 := by dsimp only [v02]; rw [hcase]; rfl
            simp only [← hv, ea10, bind_ok]
          | succ _ =>
            have hv : v02 = v3 := by dsimp only [v02]; rw [hcase]; rfl
            simp only [← hv, ea10, bind_ok]
    -- Track row pointers in terms5
    have ht5_0 : terms5.val[0]? = some a2 := by
      have h4 := (hb4 a10).2 0 (by decide); have h3 := (hb3 a8).2 0 (by decide)
      have h2 := (hb2 a6).2 0 (by decide); have h1 := (hb1 a4).2 0 (by decide)
      exact h4.trans (h3.trans (h2.trans (h1.trans (hb0 a2).1)))
    have ht5_1 : terms5.val[1]? = some a4 := by
      have h4 := (hb4 a10).2 1 (by decide); have h3 := (hb3 a8).2 1 (by decide)
      have h2 := (hb2 a6).2 1 (by decide)
      exact h4.trans (h3.trans (h2.trans (hb1 a4).1))
    have ht5_2 : terms5.val[2]? = some a6 := by
      have h4 := (hb4 a10).2 2 (by decide); have h3 := (hb3 a8).2 2 (by decide)
      exact h4.trans (h3.trans (hb2 a6).1)
    have ht5_3 : terms5.val[3]? = some a8 :=
      ((hb4 a10).2 3 (by decide)).trans (hb3 a8).1
    have ht5_4 : terms5.val[4]? = some a10 := (hb4 a10).1
    have ha3_old : terms.val[1]? = some a3 := ((hb0 a2).2 1 (by decide)).symm.trans ha3
    have ha5_old : terms.val[2]? = some a5 :=
      ((hb0 a2).2 2 (by decide)).symm.trans (((hb1 a4).2 2 (by decide)).symm.trans ha5)
    have ha7_old : terms.val[3]? = some a7 :=
      ((hb0 a2).2 3 (by decide)).symm.trans (((hb1 a4).2 3 (by decide)).symm.trans
        (((hb2 a6).2 3 (by decide)).symm.trans ha7))
    have ha9_old : terms.val[4]? = some a9 :=
      ((hb0 a2).2 4 (by decide)).symm.trans (((hb1 a4).2 4 (by decide)).symm.trans
        (((hb2 a6).2 4 (by decide)).symm.trans (((hb3 a8).2 4 (by decide)).symm.trans ha9)))
    have hinv' : LineTermOK (bytes openings.val) lines half_idx.val terms5 (Usize.wrapping_add i 1#usize).val := by
      intro j hj
      by_cases hjeq : j.val = i.val
      · have hji : j = idx := Fin.ext hjeq
        subst hji
        have hv0f : absF v0 = foldedHalfF (bytes openings.val) idx 0 half_idx.val := by
          simp only [vv0, hq_bytes', foldedHalfF, idx, Fin.val_zero, Nat.mul_zero, Nat.zero_add]
        have hv1f : absF v1 = foldedHalfF (bytes openings.val) idx 1 half_idx.val := by
          simp only [vv1, hq_bytes', hj1, foldedHalfF, idx, Fin.val_one, Nat.mul_one]
        have hv2f : absF v2 = foldedHalfF (bytes openings.val) idx 2 half_idx.val := by
          simp only [vv2, hq_bytes', hj2, foldedHalfF, idx, Fin.val_two]
        have hv3f : absF v3 = foldedHalfF (bytes openings.val) idx 3 half_idx.val := by
          simp only [vv3, hq_bytes', hj3, foldedHalfF, idx, show (3 : Lane).val = 3 by rfl]
        have hlxM : (lx.val : M) = (divisor (lines idx) 2)⁻¹ := vlx
        have hlyM : (ly.val : M) = (divisor (lines idx) 3)⁻¹ := vly
        refine ⟨a2, a4, a6, a8, a10, o01, o11, o21, o31, v02,
          ht5_0, ha2_at, ht5_1, ha4_at, ht5_2, ha6_at, ht5_3, ha8_at, ht5_4, ha10_at,
          co0, co1, co2, co3, hv02_c, ?_, ?_, ?_, ?_, hv02_v⟩
        · rw [vo0, hv0f, hv1f, hv2f, hv3f]
        · rw [vo1, hv0f, hv1f, hv2f, hv3f, hlxu, hlyu, hlxM, hlyM]
        · rw [vo2, hv0f, hv1f, hv2f, hv3f]
        · rw [vo3, hv0f, hv1f, hv2f, hv3f, hlxu, hlyu, hlxM, hlyM]
      · obtain ⟨r0, r1, r2, r3, r4, t0, t1, t2, t3, t4,
          hr0, ht0, hr1, ht1, hr2, ht2, hr3, ht3, hr4, ht4, rest⟩ := hinv j (by omega)
        have e0 := Option.some.inj (ha1.symm.trans hr0); subst e0
        have e1 := Option.some.inj (ha3_old.symm.trans hr1); subst e1
        have e2 := Option.some.inj (ha5_old.symm.trans hr2); subst e2
        have e3 := Option.some.inj (ha7_old.symm.trans hr3); subst e3
        have e4 := Option.some.inj (ha9_old.symm.trans hr4); subst e4
        exact ⟨a2, a4, a6, a8, a10, t0, t1, t2, t3, t4,
          ht5_0, (ha2_ne j.val hjeq).trans ht0,
          ht5_1, (ha4_ne j.val hjeq).trans ht1,
          ht5_2, (ha6_ne j.val hjeq).trans ht2,
          ht5_3, (ha8_ne j.val hjeq).trans ht3,
          ht5_4, (ha10_ne j.val hjeq).trans ht4, rest⟩
    obtain ⟨terms', hrec, hfin⟩ := ih (Usize.wrapping_add i 1#usize) terms5 (by omega) hinv'
    refine ⟨terms', ?_, hfin⟩
    unfold line_sums_half_g_loop0; rw [loop]; simp only [hbody, Aeneas.Std.uncurry, bind_ok]
    exact hrec

/-! ### 3. The five 21-step `DenseDot` loops and `line_sums_half_g` -/

theorem line_sums_dot_loop_aux
    (val : ℕ → F)
    (body : core.ops.range.Range Usize → DenseDot →
      Result (ControlFlow (core.ops.range.Range Usize × DenseDot) DenseDot))
    (hbody_none : ∀ iter d,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = Result.ok (none, iter) →
      body iter d = Result.ok (ControlFlow.done d))
    (hbody_some : ∀ iter (i : Usize) iter1 (d : DenseDot) (v : F),
      i.val < 21 → DenseVal d i.val v →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = Result.ok (some i, iter1) →
      ∃ d', body iter d = Result.ok (ControlFlow.cont (iter1, d')) ∧
        DenseVal d' (i.val + 1) (v + val i.val)) :
    ∀ rem (start : Usize) (d : DenseDot) (v : F),
      start.val + rem = 21 →
      DenseVal d start.val v →
      ∃ d', loop (fun (iter1, d1) => body iter1 d1) ({ start := start, «end» := QUERIES }, d) =
          Result.ok d' ∧
        DenseVal d' 21 (v + ∑ t ∈ Finset.range rem, val (start.val + t)) := by
  have hQval : QUERIES.val = 21 := by unfold QUERIES; decide
  intro rem
  induction rem with
  | zero =>
    intro start d v hsr hd
    have hnext := range_next_ge start QUERIES (by omega)
    have hb : body { start := start, «end» := QUERIES } d = Result.ok (ControlFlow.done d) :=
      hbody_none _ d hnext
    refine ⟨d, ?_, by simpa [show start.val = 21 by omega] using hd⟩
    rw [loop]; simp only [hb, bind_ok]
  | succ rem ih =>
    intro start d v hsr hd
    have hlt : start.val < 21 := by omega
    have hnext := range_next_lt start QUERIES (by omega)
    have hinc : (inc start).val = start.val + 1 := by
      have hQsize := UScalar.hSize QUERIES
      rw [inc, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨d1, hb, hd1⟩ := hbody_some _ start _ d v hlt hd hnext
    obtain ⟨d', hrec, hd'⟩ := ih (inc start) d1 (v + val start.val) (by omega) (hinc ▸ hd1)
    refine ⟨d', ?_, ?_⟩
    · rw [loop]; simp only [hb, bind_ok]; exact hrec
    · have heq : v + val start.val + ∑ t ∈ Finset.range rem, val ((inc start).val + t) =
          v + ∑ t ∈ Finset.range (rem + 1), val (start.val + t) := by
        rw [Finset.sum_range_succ', Nat.add_zero]
        have hsum : (∑ t ∈ Finset.range rem, val ((inc start).val + t)) =
            ∑ t ∈ Finset.range rem, val (start.val + (t + 1)) := by
          apply Finset.sum_congr rfl; intro t _
          rw [show (inc start).val + t = start.val + (t + 1) by omega]
        rw [hsum]; ring
      rwa [← heq]

theorem line_sums_half_g_refines (openings : Slice U8) (queries : Array U32 21#usize)
    (geo : QueryGeometryF5) (w : Array Quintic 21#usize)
    (line : alloc.vec.Vec (Array Quintic 2#usize)) (half_idx : Usize)
    (xfull : Bytes) (lines : Fin 21 → Line₁)
    (hlen : openings.val.length = 19488)
    (hok : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val + 736) 160) 160)
    (hids : ∀ j : Fin 21, (at21 queries j).val = (Exchange.line (lines j)).val)
    (hgeo : GeoValues xfull lines geo)
    (hw : ∀ i < 21, ∃ wi, w.val[i]? = some wi ∧ CanonF wi)
    (hline : LineProjOK lines w line 21)
    (hhalf : half_idx.val < 2) :
    ∃ out, line_sums_half_g openings queries geo w (alloc.vec.Vec.deref line) half_idx = Result.ok out ∧
      ∀ k : Fin 5, ∃ q, out.val[k.val]? = some q ∧ CanonF q ∧
        absF q = ∑ i : Fin 21,
          let wi := absF (w.val[i.val]?.getD Quintic.ZERO)
          let v0 := foldedHalfF (bytes openings.val) i 0 half_idx.val
          let v1 := foldedHalfF (bytes openings.val) i 1 half_idx.val
          let v2 := foldedHalfF (bytes openings.val) i 2 half_idx.val
          let v3 := foldedHalfF (bytes openings.val) i 3 half_idx.val
          let lx : F := algebraMap M F (divisor (lines i) 2)⁻¹
          let ly : F := algebraMap M F (divisor (lines i) 3)⁻¹
          let iz : F := algebraMap M F (divisor (lines i) 4)⁻¹
          match k.val with
          | 0 => (v0 + v1 + v2 + v3) * (wi * (4 : F)⁻¹)
          | 1 => ((v0 - v1) * lx + (v3 - v2) * ly) * (wi * (4 : F)⁻¹)
          | 2 => (v0 + v1 - v2 - v3) * (wi * (4 : F)⁻¹ * iz)
          | 3 => ((v0 - v1) * lx - (v3 - v2) * ly) * (wi * (4 : F)⁻¹ * iz)
          | _ => foldedHalfF (bytes openings.val) i (lines i).2 half_idx.val * wi := by
  let initTerms := Array.repeat 5#usize (Array.repeat 21#usize Quintic.ZERO)
  obtain ⟨terms1, hloop0, hterms⟩ := line_sums_loop0_refines openings queries geo half_idx xfull lines
    hlen hok hids hgeo hhalf 21 0#usize initTerms (by decide) (by intro i hi; simp at hi)
  obtain ⟨d0, ed0, hd0⟩ := dense_init
  let lineSlice := alloc.vec.Vec.deref line
  have hlineSlice : ∀ (i : Usize) (hi : i.val < 21),
      ∃ wi row l0 l1,
        w.val[i.val]? = some wi ∧
        Slice.index_usize lineSlice i = Result.ok row ∧
        row.val[0]? = some l0 ∧ row.val[1]? = some l1 ∧
        CanonF l0 ∧ CanonF l1 ∧
        absF l0 = absF wi * (4 : F)⁻¹ ∧
        absF l1 = absF wi * (4 : F)⁻¹ * algebraMap M F (divisor (lines ⟨i.val, hi⟩) 4)⁻¹ := by
    intro i hi
    obtain ⟨wi, row, l0, l1, hwi, hrow, hl0, hl1, cl0, cl1, vl0, vl1⟩ := hline.2 ⟨i.val, hi⟩ hi
    refine ⟨wi, row, l0, l1, hwi, ?_, hl0, hl1, cl0, cl1, vl0, vl1⟩
    simp [lineSlice, alloc.vec.Vec.deref, Slice.index_usize, hrow]
  -- Helper for extracting terms[rowIdx][i]
  have hterm_at : ∀ (rowIdx : Usize) (hrow : rowIdx.val < 5) (i : Usize) (hi : i.val < 21),
      ∃ r q, terms1.val[rowIdx.val]? = some r ∧ r.val[i.val]? = some q ∧ CanonF q ∧
        absF q =
          let idx : Fin 21 := ⟨i.val, hi⟩
          let v0 := foldedHalfF (bytes openings.val) idx 0 half_idx.val
          let v1 := foldedHalfF (bytes openings.val) idx 1 half_idx.val
          let v2 := foldedHalfF (bytes openings.val) idx 2 half_idx.val
          let v3 := foldedHalfF (bytes openings.val) idx 3 half_idx.val
          let lx : F := algebraMap M F (divisor (lines idx) 2)⁻¹
          let ly : F := algebraMap M F (divisor (lines idx) 3)⁻¹
          match rowIdx.val with
          | 0 => v0 + v1 + v2 + v3
          | 1 => (v0 - v1) * lx + (v3 - v2) * ly
          | 2 => v0 + v1 - v2 - v3
          | 3 => (v0 - v1) * lx - (v3 - v2) * ly
          | _ => foldedHalfF (bytes openings.val) idx (lines idx).2 half_idx.val := by
    intro rowIdx hrow i hi
    obtain ⟨r0, r1, r2, r3, r4, t0, t1, t2, t3, t4,
      hr0, ht0, hr1, ht1, hr2, ht2, hr3, ht3, hr4, ht4,
      ct0, ct1, ct2, ct3, ct4, vt0, vt1, vt2, vt3, vt4⟩ := hterms ⟨i.val, hi⟩ hi
    match hrv : rowIdx.val with
    | 0 => exact ⟨r0, t0, hr0, ht0, ct0, vt0⟩
    | 1 => exact ⟨r1, t1, hr1, ht1, ct1, vt1⟩
    | 2 => exact ⟨r2, t2, hr2, ht2, ct2, vt2⟩
    | 3 => exact ⟨r3, t3, hr3, ht3, ct3, vt3⟩
    | 4 => exact ⟨r4, t4, hr4, ht4, ct4, vt4⟩
    | _ + 5 => omega
  -- Helper to run any of loops 1..4
  let valOf (k : ℕ) (n : ℕ) : F :=
    if h : n < 21 then
      let i : Fin 21 := ⟨n, h⟩
      let wi := absF (w.val[i.val]?.getD Quintic.ZERO)
      let v0 := foldedHalfF (bytes openings.val) i 0 half_idx.val
      let v1 := foldedHalfF (bytes openings.val) i 1 half_idx.val
      let v2 := foldedHalfF (bytes openings.val) i 2 half_idx.val
      let v3 := foldedHalfF (bytes openings.val) i 3 half_idx.val
      let lx : F := algebraMap M F (divisor (lines i) 2)⁻¹
      let ly : F := algebraMap M F (divisor (lines i) 3)⁻¹
      let iz : F := algebraMap M F (divisor (lines i) 4)⁻¹
      match k with
      | 0 => (v0 + v1 + v2 + v3) * (wi * (4 : F)⁻¹)
      | 1 => ((v0 - v1) * lx + (v3 - v2) * ly) * (wi * (4 : F)⁻¹)
      | 2 => (v0 + v1 - v2 - v3) * (wi * (4 : F)⁻¹ * iz)
      | 3 => ((v0 - v1) * lx - (v3 - v2) * ly) * (wi * (4 : F)⁻¹ * iz)
      | _ => foldedHalfF (bytes openings.val) i (lines i).2 half_idx.val * wi
    else 0
  have hsum_fin : ∀ k, (0 + ∑ t ∈ Finset.range 21, valOf k (0 + t)) =
      ∑ i : Fin 21,
        let wi := absF (w.val[i.val]?.getD Quintic.ZERO)
        let v0 := foldedHalfF (bytes openings.val) i 0 half_idx.val
        let v1 := foldedHalfF (bytes openings.val) i 1 half_idx.val
        let v2 := foldedHalfF (bytes openings.val) i 2 half_idx.val
        let v3 := foldedHalfF (bytes openings.val) i 3 half_idx.val
        let lx : F := algebraMap M F (divisor (lines i) 2)⁻¹
        let ly : F := algebraMap M F (divisor (lines i) 3)⁻¹
        let iz : F := algebraMap M F (divisor (lines i) 4)⁻¹
        match k with
        | 0 => (v0 + v1 + v2 + v3) * (wi * (4 : F)⁻¹)
        | 1 => ((v0 - v1) * lx + (v3 - v2) * ly) * (wi * (4 : F)⁻¹)
        | 2 => (v0 + v1 - v2 - v3) * (wi * (4 : F)⁻¹ * iz)
        | 3 => ((v0 - v1) * lx - (v3 - v2) * ly) * (wi * (4 : F)⁻¹ * iz)
        | _ => foldedHalfF (bytes openings.val) i (lines i).2 half_idx.val * wi := by
    intro k
    rw [zero_add, ← Fin.sum_univ_eq_sum_range (fun t => valOf k (0 + t)) 21]
    apply Finset.sum_congr rfl; intro i _
    simp only [Nat.zero_add, valOf, i.isLt, ↓reduceDIte]
  -- Loop 1 (terms[0] * line[i][0])
  obtain ⟨d1, hloop1, hd1⟩ := line_sums_dot_loop_aux (valOf 0)
    (line_sums_half_g_loop1.body lineSlice terms1)
    (fun iter d h => by simp only [line_sums_half_g_loop1.body, h, Aeneas.Std.uncurry, bind_ok])
    (fun iter i iter1 d v hi hd hnext => by
      obtain ⟨r, q, hr, hq, cq, vq⟩ := hterm_at 0#usize (by decide) i hi
      obtain ⟨wi, row, l0, _, hwi, hrow, hl0, _, cl0, _, vl0, _⟩ := hlineSlice i hi
      have hroom : (i.val + 1) * cap < 18446744073709551616 := by unfold cap; omega
      obtain ⟨d', ed', hd'⟩ := dense_step hd hroom cq cl0
      refine ⟨d', ?_, ?_⟩
      · simp only [line_sums_half_g_loop1.body, hnext, Aeneas.Std.uncurry,
          array_index_of_getElem? terms1 0#usize hr, array_index_of_getElem? r i hq,
          hrow, array_index_of_getElem? row 0#usize hl0, ed', bind_ok]
      · convert hd' using 1
        simp only [valOf, hi, ↓reduceDIte, hwi, Option.getD_some, vq, vl0, UScalar.ofNatCore_val_eq])
    21 0#usize d0 0 (by decide) hd0
  -- Loop 2 (terms[1] * line[i][0])
  obtain ⟨d2, hloop2, hd2⟩ := line_sums_dot_loop_aux (valOf 1)
    (line_sums_half_g_loop2.body lineSlice terms1)
    (fun iter d h => by simp only [line_sums_half_g_loop2.body, h, Aeneas.Std.uncurry, bind_ok])
    (fun iter i iter1 d v hi hd hnext => by
      obtain ⟨r, q, hr, hq, cq, vq⟩ := hterm_at 1#usize (by decide) i hi
      obtain ⟨wi, row, l0, _, hwi, hrow, hl0, _, cl0, _, vl0, _⟩ := hlineSlice i hi
      have hroom : (i.val + 1) * cap < 18446744073709551616 := by unfold cap; omega
      obtain ⟨d', ed', hd'⟩ := dense_step hd hroom cq cl0
      refine ⟨d', ?_, ?_⟩
      · simp only [line_sums_half_g_loop2.body, hnext, Aeneas.Std.uncurry,
          array_index_of_getElem? terms1 1#usize hr, array_index_of_getElem? r i hq,
          hrow, array_index_of_getElem? row 0#usize hl0, ed', bind_ok]
      · convert hd' using 1
        simp only [valOf, hi, ↓reduceDIte, hwi, Option.getD_some, vq, vl0, UScalar.ofNatCore_val_eq])
    21 0#usize d0 0 (by decide) hd0
  -- Loop 3 (terms[2] * line[i][1])
  obtain ⟨d3, hloop3, hd3⟩ := line_sums_dot_loop_aux (valOf 2)
    (line_sums_half_g_loop3.body lineSlice terms1)
    (fun iter d h => by simp only [line_sums_half_g_loop3.body, h, Aeneas.Std.uncurry, bind_ok])
    (fun iter i iter1 d v hi hd hnext => by
      obtain ⟨r, q, hr, hq, cq, vq⟩ := hterm_at 2#usize (by decide) i hi
      obtain ⟨wi, row, _, l1, hwi, hrow, _, hl1, _, cl1, _, vl1⟩ := hlineSlice i hi
      have hroom : (i.val + 1) * cap < 18446744073709551616 := by unfold cap; omega
      obtain ⟨d', ed', hd'⟩ := dense_step hd hroom cq cl1
      refine ⟨d', ?_, ?_⟩
      · simp only [line_sums_half_g_loop3.body, hnext, Aeneas.Std.uncurry,
          array_index_of_getElem? terms1 2#usize hr, array_index_of_getElem? r i hq,
          hrow, array_index_of_getElem? row 1#usize hl1, ed', bind_ok]
      · convert hd' using 1
        simp only [valOf, hi, ↓reduceDIte, hwi, Option.getD_some, vq, vl1, UScalar.ofNatCore_val_eq])
    21 0#usize d0 0 (by decide) hd0
  -- Loop 4 (terms[3] * line[i][1])
  obtain ⟨d4, hloop4, hd4⟩ := line_sums_dot_loop_aux (valOf 3)
    (line_sums_half_g_loop4.body lineSlice terms1)
    (fun iter d h => by simp only [line_sums_half_g_loop4.body, h, Aeneas.Std.uncurry, bind_ok])
    (fun iter i iter1 d v hi hd hnext => by
      obtain ⟨r, q, hr, hq, cq, vq⟩ := hterm_at 3#usize (by decide) i hi
      obtain ⟨wi, row, _, l1, hwi, hrow, _, hl1, _, cl1, _, vl1⟩ := hlineSlice i hi
      have hroom : (i.val + 1) * cap < 18446744073709551616 := by unfold cap; omega
      obtain ⟨d', ed', hd'⟩ := dense_step hd hroom cq cl1
      refine ⟨d', ?_, ?_⟩
      · simp only [line_sums_half_g_loop4.body, hnext, Aeneas.Std.uncurry,
          array_index_of_getElem? terms1 3#usize hr, array_index_of_getElem? r i hq,
          hrow, array_index_of_getElem? row 1#usize hl1, ed', bind_ok]
      · convert hd' using 1
        simp only [valOf, hi, ↓reduceDIte, hwi, Option.getD_some, vq, vl1, UScalar.ofNatCore_val_eq])
    21 0#usize d0 0 (by decide) hd0
  -- Loop 5 (terms[4] * w[i])
  obtain ⟨d5, hloop5, hd5⟩ := line_sums_dot_loop_aux (valOf 4)
    (line_sums_half_g_loop5.body w terms1)
    (fun iter d h => by simp only [line_sums_half_g_loop5.body, h, Aeneas.Std.uncurry, bind_ok])
    (fun iter i iter1 d v hi hd hnext => by
      obtain ⟨r, q, hr, hq, cq, vq⟩ := hterm_at 4#usize (by decide) i hi
      obtain ⟨wi, hwi, cwi⟩ := hw i.val hi
      have hroom : (i.val + 1) * cap < 18446744073709551616 := by unfold cap; omega
      obtain ⟨d', ed', hd'⟩ := dense_step hd hroom cq cwi
      refine ⟨d', ?_, ?_⟩
      · simp only [line_sums_half_g_loop5.body, hnext, Aeneas.Std.uncurry,
          array_index_of_getElem? terms1 4#usize hr, array_index_of_getElem? r i hq,
          array_index_of_getElem? w i hwi, ed', bind_ok]
      · convert hd' using 1
        simp only [valOf, hi, ↓reduceDIte, hwi, Option.getD_some, vq, UScalar.ofNatCore_val_eq])
    21 0#usize d0 0 (by decide) hd0
  -- Finish all 5 DenseDots and build out
  obtain ⟨q0, eq0, cq0, vq0⟩ := dense_done hd1
  obtain ⟨q1, eq1, cq1, vq1⟩ := dense_done hd2
  obtain ⟨q2, eq2, cq2, vq2⟩ := dense_done hd3
  obtain ⟨q3, eq3, cq3, vq3⟩ := dense_done hd4
  obtain ⟨q4, eq4, cq4, vq4⟩ := dense_done hd5
  let out0 := Array.repeat 5#usize Quintic.ZERO
  obtain ⟨out1, eout1, ho1_at, ho1_ne⟩ := array_update_ok out0 0#usize q0 (by decide)
  obtain ⟨out2, eout2, ho2_at, ho2_ne⟩ := array_update_ok out1 1#usize q1 (by decide)
  obtain ⟨out3, eout3, ho3_at, ho3_ne⟩ := array_update_ok out2 2#usize q2 (by decide)
  obtain ⟨out4, eout4, ho4_at, ho4_ne⟩ := array_update_ok out3 3#usize q3 (by decide)
  obtain ⟨out5, eout5, ho5_at, ho5_ne⟩ := array_update_ok out4 4#usize q4 (by decide)
  refine ⟨out5, ?_, ?_⟩
  · simp only [line_sums_half_g, initTerms] at hloop0 ⊢
    simp only [hloop0, ed0, line_sums_half_g_loop1, line_sums_half_g_loop2,
      line_sums_half_g_loop3, line_sums_half_g_loop4, line_sums_half_g_loop5,
      hloop1, hloop2, hloop3, hloop4, hloop5, eq0, eq1, eq2, eq3, eq4,
      eout1, eout2, eout3, eout4, eout5, bind_ok, out0, lineSlice]
  · intro k
    match hk : k.val with
    | 0 =>
      refine ⟨q0, (ho5_ne 0 (by decide)).trans ((ho4_ne 0 (by decide)).trans
        ((ho3_ne 0 (by decide)).trans ((ho2_ne 0 (by decide)).trans ho1_at))), cq0, ?_⟩
      simpa only [UScalar.ofNatCore_val_eq, hsum_fin 0] using vq0
    | 1 =>
      refine ⟨q1, (ho5_ne 1 (by decide)).trans ((ho4_ne 1 (by decide)).trans
        ((ho3_ne 1 (by decide)).trans ho2_at)), cq1, ?_⟩
      simpa only [UScalar.ofNatCore_val_eq, hsum_fin 1] using vq1
    | 2 =>
      refine ⟨q2, (ho5_ne 2 (by decide)).trans ((ho4_ne 2 (by decide)).trans ho3_at), cq2, ?_⟩
      simpa only [UScalar.ofNatCore_val_eq, hsum_fin 2] using vq2
    | 3 =>
      refine ⟨q3, (ho5_ne 3 (by decide)).trans ho4_at, cq3, ?_⟩
      simpa only [UScalar.ofNatCore_val_eq, hsum_fin 3] using vq3
    | 4 =>
      refine ⟨q4, ho5_at, cq4, ?_⟩
      simpa only [UScalar.ofNatCore_val_eq, hsum_fin 4] using vq4
    | _ + 5 => omega

/-! ### 4. Concrete geometry, layout, and query-order predicates discharging `LineInputs` -/

/-- Concrete 4-lane inverse circle fibre transform matching `projected_f5` and `joint_base_g`. -/
def circleInvMap (i : Line₁) (B : Lane → G) : Lane → G :=
  let ix : G := algebraMap F G (algebraMap M F (divisor i 0)⁻¹)
  let iy : G := algebraMap F G (algebraMap M F (divisor i 1)⁻¹)
  let q4 : G := algebraMap F G (4 : F)⁻¹
  fun k => match k.val with
    | 0 => q4 * (B 0 + B 1 + B 2 + B 3)
    | 1 => q4 * iy * (B 0 - B 1 - B 2 + B 3)
    | 2 => q4 * ix * (B 0 + B 1 - B 2 - B 3)
    | _ => q4 * (ix * iy) * (B 0 - B 1 + B 2 - B 3)

/-- Concrete 4-lane inverse folded-line fibre transform matching `projected_f5` and `line_sums_half_g`. -/
def lineInvMap (j : Line₂) (V : Lane → G) : Lane → G :=
  let lx : G := algebraMap F G (algebraMap M F (divisor (j, 0) 2)⁻¹)
  let ly : G := algebraMap F G (algebraMap M F (divisor (j, 0) 3)⁻¹)
  let iz : G := algebraMap F G (algebraMap M F (divisor (j, 0) 4)⁻¹)
  let q4 : G := algebraMap F G (4 : F)⁻¹
  fun k => match k.val with
    | 0 => q4 * (V 0 + V 1 + V 2 + V 3)
    | 1 => q4 * ((V 0 - V 1) * lx + (V 3 - V 2) * ly)
    | 2 => q4 * iz * (V 0 + V 1 - V 2 - V 3)
    | _ => q4 * iz * ((V 0 - V 1) * lx - (V 3 - V 2) * ly)

/-- Instantiation predicate binding the abstract `Geometry` maps `D.b`, `D.e`, `D.inv₀`, `D.inv₁`
to the concrete circle and line transforms implemented by the pinned verifier. -/
structure GeometryLineMatch (D : Geometry M F G) : Prop where
  b_eq : D.b = algebraMap M F
  e_eq : D.e = algebraMap F G
  inv₀_eq : ∀ (i : Line₁) (B : Lane → G) (k : Lane), D.inv₀ i B k = circleInvMap i B k
  inv₁_eq : ∀ (j : Line₂) (V : Lane → G) (k : Lane), D.inv₁ j V k = lineInvMap j V k

/-- Instantiation predicate binding the abstract `Layout` decoders `c1`, `c2`, `fold` to the
concrete opening-leaf byte layout (`[tag0, tag1] ++ payload ++ blinding`). -/
structure LayoutOpeningMatch (layout : Layout M F G Bytes) : Prop where
  c1_base : ∀ (leaf : Bytes) (l : Lane) (col : Fin 27),
    (layout.c1 leaf l).1 col = (Payload.word leaf (2 + 128 * l.val + 4 * col.val) : M)
  c1_mask : ∀ (leaf : Bytes) (l : Lane),
    (layout.c1 leaf l).2 = readF (leaf.drop (2 + 128 * l.val + 108)) 0
  c2_eq : ∀ (leaf : Bytes) (l : Lane) (h : Fin 2),
    layout.c2 leaf l h = readF (leaf.drop (2 + 40 * l.val + 20 * h.val)) 0
  fold_eq : ∀ (leaf : Bytes) (l : Lane),
    layout.fold leaf l = readG (leaf.drop 2) l.val

/-- Model-vs-verifier alignment condition: `Sound/Decision.lean`'s `enumSet` order on the 21
sampled lines coincides with the verifier's transcript scan order `r.lines`. -/
def QueryOrderAligned (D : Geometry M F G) (a : Packet D) (r : Values) : Prop :=
  ∀ i : Fin 21, IOP.index D m a.w i = r.lines i

theorem residual_eval_eq (D : Geometry M F G) (w : Coins D m) (v : Line₁ → G) :
    (IOP.residual D m w v).eval (rho D m w) =
      ∑ i : Fin 21, v (IOP.index D m w i) * (rho D m w) ^ i.val := by
  rw [IOP.residual, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.eval_monomial]

theorem readF_drop_eq_readExtAt (x : Bytes) (off : ℕ) :
    readF (x.drop off) 0 = readExtAt x off := by
  unfold readF readExtAt
  rw [basis5]
  have hw : ∀ k : ℕ, Payload.word (x.drop off) k = Payload.word x (off + k) := fun k => by
    simp only [Payload.word, List.getElem?_drop, Nat.add_assoc]
  simp only [Nat.mul_zero, Nat.zero_add, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl, hw,
    Nat.add_zero, show 4 * 1 = 4 by decide, show 4 * 2 = 8 by decide,
    show 4 * 3 = 12 by decide, show 4 * 4 = 16 by decide]

theorem slice_drop_two_openings (x : Bytes) (t0 t1 : UInt8) (off len : ℕ) (tail : Bytes) :
    ([t0, t1] ++ slice x off len ++ tail).drop 2 = slice x off len ++ tail := by
  rfl

theorem word_append_left (u v : Bytes) (k : ℕ) (hk : k + 4 ≤ u.length) :
    Payload.word (u ++ v) k = Payload.word u k := by
  simp only [Payload.word, List.getElem?_append_left (show k < u.length by omega),
    List.getElem?_append_left (show k + 1 < u.length by omega),
    List.getElem?_append_left (show k + 2 < u.length by omega),
    List.getElem?_append_left (show k + 3 < u.length by omega)]

theorem readExtAt_append_left (u v : Bytes) (off : ℕ) (hoff : off + 20 ≤ u.length) :
    readExtAt (u ++ v) off = readExtAt u off := by
  unfold readExtAt
  rw [word_append_left u v off (by omega),
      word_append_left u v (off + 4) (by omega),
      word_append_left u v (off + 8) (by omega),
      word_append_left u v (off + 12) (by omega),
      word_append_left u v (off + 16) (by omega)]

theorem readG_append_left (u v : Bytes) (i : ℕ) (hi : 40 * i + 40 ≤ u.length) :
    readG (u ++ v) i = readG u i := by
  unfold readG
  congr 1; funext j k
  rw [word_append_left u v (40 * i + 20 * j.val + 4 * k.val) (by omega)]

theorem openingWord_eq_model_word {D : Geometry M F G} {layout : Layout M F G Bytes}
    {a : Packet D} {x : Bytes} {lines : Fin 21 → Line₁}
    (hgeoD : GeometryLineMatch D) (hlay : LayoutOpeningMatch layout)
    (hlen : x.length = 65372)
    (hleaves : LeavesAt x lines a.leaves)
    (i : Fin 21) (l : Lane) (col : Col) :
    openingWord (slice x 12952 19488) i l col =
      IOP.word D (messages D layout a) (lines i, l) col := by
  have hl := hleaves i
  have hfirst : a.leaves.first (lines i) =
      [0x10, 0x71] ++ slice x (12952 + 928 * i.val) 512 ++ slice x (12952 + 928 * i.val + 672) 32 := by
    have h := congrArg Prod.fst hl; simpa [openingsAt] using h.symm
  have hsecond : a.leaves.second (lines i) =
      [0x10, 0xf1] ++ slice x (12952 + 928 * i.val + 512) 160 ++ slice x (12952 + 928 * i.val + 704) 32 := by
    have h := congrArg (fun p => p.2.1) hl; simpa [openingsAt] using h.symm
  have hlen512 : (slice x (12952 + 928 * i.val) 512).length = 512 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hlen160 : (slice x (12952 + 928 * i.val + 512) 160).length = 160 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  unfold openingWord IOP.word
  by_cases h27 : col.val < 27
  · simp only [h27, ↓reduceDIte, messages, hgeoD.b_eq, hlay.c1_base, hfirst]
    have h2 : Payload.word ([0x10, 0x71] ++ slice x (12952 + 928 * i.val) 512 ++
        slice x (12952 + 928 * i.val + 672) 32) (2 + 128 * l.val + 4 * col.val) =
      Payload.word (slice x (12952 + 928 * i.val) 512 ++
        slice x (12952 + 928 * i.val + 672) 32) (128 * l.val + 4 * col.val) := by
      have hdrop : ∀ (bs : Bytes) (k : ℕ), Payload.word ([0x10, 0x71] ++ bs) (2 + k) = Payload.word bs k := by
        intro bs k
        have hg : ∀ n, (([0x10, 0x71] : Bytes) ++ bs)[2 + n]? = bs[n]? := fun n => by
          rw [show 2 + n = n + 2 by omega]; rfl
        simp only [Payload.word, show 2 + k + 1 = 2 + (k + 1) by omega,
          show 2 + k + 2 = 2 + (k + 2) by omega, show 2 + k + 3 = 2 + (k + 3) by omega, hg]
      simpa only [List.append_assoc, Nat.add_assoc] using hdrop _ (128 * l.val + 4 * col.val)
    rw [h2, word_append_left _ _ _ (by rw [hlen512]; omega),
      slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
    simp only [↓reduceIte]
    rw [show 12952 + (928 * i.val + 128 * l.val + 4 * col.val) =
      12952 + 928 * i.val + (128 * l.val + 4 * col.val) by omega]
  · by_cases h29 : col.val < 29
    · simp only [h27, h29, ↓reduceDIte, messages, hlay.c2_eq, hsecond]
      have hdrop2 : ([0x10, 0xf1] ++ slice x (12952 + 928 * i.val + 512) 160 ++
          slice x (12952 + 928 * i.val + 704) 32).drop (2 + 40 * l.val + 20 * (col.val - 27)) =
        (slice x (12952 + 928 * i.val + 512) 160 ++
          slice x (12952 + 928 * i.val + 704) 32).drop (40 * l.val + 20 * (col.val - 27)) := by
        rw [show 2 + 40 * l.val + 20 * (col.val - 27) = 2 + (40 * l.val + 20 * (col.val - 27)) by omega,
          ← List.drop_drop]
        rfl
      rw [hdrop2, readF_drop_eq_readExtAt, readExtAt_append_left _ _ _ (by rw [hlen160]; omega)]
      by_cases h27eq : col.val = 27
      · simp only [h27eq, ↓reduceIte]
        unfold readExtAt
        rw [slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
        congr 1 <;> congr 1 <;> congr 1 <;> omega
      · have h28 : col.val = 28 := by omega
        simp only [h27eq, h28, ↓reduceIte]
        unfold readExtAt
        rw [slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
            slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
        congr 1 <;> congr 1 <;> congr 1 <;> omega
    · have h29eq : col.val = 29 := by omega
      simp only [h27, h29, show ¬ col.val = 27 by omega, show ¬ col.val = 28 by omega,
        ↓reduceDIte, ↓reduceIte, messages, hlay.c1_mask, hfirst]
      have hdrop2 : ([0x10, 0x71] ++ slice x (12952 + 928 * i.val) 512 ++
          slice x (12952 + 928 * i.val + 672) 32).drop (2 + 128 * l.val + 108) =
        (slice x (12952 + 928 * i.val) 512 ++
          slice x (12952 + 928 * i.val + 672) 32).drop (128 * l.val + 108) := by
        rw [show 2 + 128 * l.val + 108 = 2 + (128 * l.val + 108) by omega, ← List.drop_drop]; rfl
      rw [hdrop2, readF_drop_eq_readExtAt, readExtAt_append_left _ _ _ (by rw [hlen512]; omega)]
      unfold readExtAt
      rw [slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega),
          slice_word _ _ _ _ (by omega), slice_word _ _ _ _ (by omega)]
      congr 1 <;> congr 1 <;> congr 1 <;> omega

theorem folded_V_eq_pair {D : Geometry M F G} {layout : Layout M F G Bytes}
    {a : Packet D} {x : Bytes} {lines : Fin 21 → Line₁}
    (hlay : LayoutOpeningMatch layout) (hlen : x.length = 65372)
    (hleaves : LeavesAt x lines a.leaves) (i : Fin 21) (l : Lane) :
    (messages D layout a).V ((lines i).1, l) =
      algebraMap F G (foldedHalfF (slice x 12952 19488) i l 0) +
      AdjoinRoot.root (quadratic F) * algebraMap F G (foldedHalfF (slice x 12952 19488) i l 1) := by
  have hfold : a.leaves.folded (lines i).1 =
      [0x10, 0x72] ++ slice x (12952 + 928 * i.val + 736) 160 ++ slice x (12952 + 928 * i.val + 896) 32 := by
    have h := congrArg (fun p => p.2.2) (hleaves i); simpa [openingsAt] using h.symm
  have hlen160 : (slice x (12952 + 928 * i.val + 736) 160).length = 160 := by
    simp only [slice, List.length_take, List.length_drop, hlen]; omega
  have hslice_eq : slice (slice x 12952 19488) (928 * i.val + 736) 160 =
      slice x (12952 + 928 * i.val + 736) 160 := by
    simp only [slice, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (show 160 ≤ 19488 - (928 * i.val + 736) by omega), Nat.add_assoc]
  simp only [messages, hlay.fold_eq, hfold, slice_drop_two_openings]
  rw [readG_append_left _ _ l.val (by rw [hlen160]; omega), readG_as_pair]
  simp only [foldedHalfF, hslice_eq, Nat.add_zero]

theorem joinHalf_absG (lo hi : LineHalf) (k : Fin 5) {ql qh : Quintic}
    (hl : lo.val[k.val]? = some ql) (hh : hi.val[k.val]? = some qh) :
    absG (joinHalf lo hi k.val) =
      algebraMap F G (absF ql) + AdjoinRoot.root (quadratic F) * algebraMap F G (absF qh) := by
  simp only [joinHalf, absG, limb, hl, hh, Option.getD_some]

/-- Discharges `LineInputs D layout a b r` completely from `ProjectedRefine`, `JointBaseRefine`,
and `LineSumsRefine`, under concrete geometry/layout instantiation and `QueryOrderAligned`. -/
theorem source_line_inputs {D : Geometry M F G} {layout : Layout M F G Bytes}
    {H : Bytes → Block} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    {success : ∀ i, (Online.readCoins basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome}
    {leaves : Leaves Bytes}
    (hgeoD : GeometryLineMatch D) (hlay : LayoutOpeningMatch layout)
    (src : Source H pub o b s ks r)
    (hleaves : LeavesAt (bytes b.val) r.lines leaves)
    (coins : SourceCoins D H b s ks r log success leaves)
    (hord : QueryOrderAligned D (packet D (Refine.history (pin3H H) (pin3Ks ks))
      (Online.attempt basisF D (v2Packing D)
        (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)) r) :
    LineInputs D layout (packet D (Refine.history (pin3H H) (pin3Ks ks))
      (Online.attempt basisF D (v2Packing D)
        (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)) b r := by
  let t := Refine.history (pin3H H) (pin3Ks ks)
  let att := Online.attempt basisF D (v2Packing D) t log success leaves
  let a := packet D t att
  intro openings proj joint lo hi hop hproj hjoint hlo hhi
  have hlenB : b.val.length = 65372 := by
    have h := src.wire.1.1; rwa [bytes_length] at h
  -- Establish exact bytes and length of `openings`
  obtain ⟨op', eop', vop'⟩ := leaf_slice b 12952#usize 32440#usize (by decide) (by simp [hlenB])
  unfold sectionAt at hop
  rw [hop, Result.ok.injEq] at eop'
  subst op'
  have hop_bytes : bytes openings.val = slice (bytes b.val) 12952 19488 := by
    simpa only [UScalar.ofNatCore_val_eq] using vop'
  have hop_len : openings.val.length = 19488 := by
    have h := congrArg List.length hop_bytes
    simp only [bytes_length, slice, List.length_take, List.length_drop, hlenB] at h
    omega
  have hok_c12 : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val) 672) 672 := by
    intro i
    have h := (src.wire.1.2.2 i.val i.isLt).1
    rwa [hop_bytes, slice, slice, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (show 672 ≤ 19488 - 928 * i.val by omega)]
  have hok_fold : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val + 736) 160) 160 := by
    intro i
    have h := (src.wire.1.2.2 i.val i.isLt).2
    rwa [hop_bytes, slice, slice, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (show 160 ≤ 19488 - (928 * i.val + 736) by omega), ← Nat.add_assoc]
  -- Source geometry and rho powers
  have hgv : GeoValues (bytes b.val) r.lines r.geo := (source_geometry src).1
  have hpow := source_rho_powers hgeoD.e_eq src coins
  have hw_c : ∀ i < 21, ∃ wi, r.w.val[i]? = some wi ∧ CanonF wi := fun i hi => by
    obtain ⟨wi, hwi, cwi, _, _⟩ := hpow i hi; exact ⟨wi, hwi, cwi⟩
  -- Unify projected_f5
  obtain ⟨proj', eproj', hcirc, hline⟩ := projected_f5_refines (bytes b.val) r.lines r.w hw_c r.geo hgv
  rw [hproj, Result.ok.injEq, core.result.Result.Ok.injEq] at eproj'
  subst proj'
  have hcircle_c : ∀ k < 4, ∃ ck, proj.circle.val[k]? = some ck ∧
      ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q := by
    intro k hk
    obtain ⟨_, _, _, _, _, r0, r1, r2, r3, _, hr0, _, hr1, _, hr2, _, hr3, _⟩ := hcirc 0 (by decide)
    match k with
    | 0 =>
      refine ⟨r0, hr0, fun i hi => ?_⟩
      obtain ⟨_, c0, _, _, _, r0', _, _, _, _, hr0', hc0, _, _, _, _, _, _, cc0, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr0.symm.trans hr0'); subst e; exact ⟨c0, hc0, cc0⟩
    | 1 =>
      refine ⟨r1, hr1, fun i hi => ?_⟩
      obtain ⟨_, _, c1, _, _, _, r1', _, _, _, _, _, hr1', hc1, _, _, _, _, _, cc1, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr1.symm.trans hr1'); subst e; exact ⟨c1, hc1, cc1⟩
    | 2 =>
      refine ⟨r2, hr2, fun i hi => ?_⟩
      obtain ⟨_, _, _, c2, _, _, _, r2', _, _, _, _, _, _, hr2', hc2, _, _, _, _, cc2, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr2.symm.trans hr2'); subst e; exact ⟨c2, hc2, cc2⟩
    | 3 =>
      refine ⟨r3, hr3, fun i hi => ?_⟩
      obtain ⟨_, _, _, _, c3, _, _, _, r3', _, _, _, _, _, _, _, hr3', hc3, _, _, _, cc3, _⟩ := hcirc ⟨i, hi⟩ hi
      have e := Option.some.inj (hr3.symm.trans hr3'); subst e; exact ⟨c3, hc3, cc3⟩
  -- Canonicality of r.g
  have hg_c : ∀ j < 30, ∃ gj, r.g.val[j]? = some gj ∧ CanonG gj := by
    intro j hj
    have hlt : j < r.g.val.length := by rw [r.g.property]; exact hj
    exact ⟨r.g.val[j], List.getElem?_eq_getElem hlt, src.coins.2.2.2 _ (List.getElem_mem hlt)⟩
  -- Unify joint_base_g
  obtain ⟨c0, c1, c2, c3, ejoint', cc0, cc1, cc2, cc3, hjoint_val⟩ :=
    joint_base_g_refines openings r.g proj.circle hop_len hok_c12 hg_c hcircle_c
  rw [hjoint, Result.ok.injEq, core.result.Result.Ok.injEq] at ejoint'
  -- Unify line_sums_half_g for half 0 and half 1
  obtain ⟨lo', elo', hlo_val⟩ := line_sums_half_g_refines openings r.p.queries r.geo r.w
    proj.line 0#usize (bytes b.val) r.lines hop_len hok_fold src.sample.1 hgv hw_c hline (by decide)
  rw [hlo, Result.ok.injEq] at elo'; subst lo'
  obtain ⟨hi', ehi', hhi_val⟩ := line_sums_half_g_refines openings r.p.queries r.geo r.w
    proj.line 1#usize (bytes b.val) r.lines hop_len hok_fold src.sample.1 hgv hw_c hline (by decide)
  rw [hhi, Result.ok.injEq] at ehi'; subst hi'
  -- Helper facts connecting model coins to verifier values
  have hleavesA : LeavesAt (bytes b.val) r.lines a.leaves := hleaves
  have hrho : rho D m a.w = algebraMap F G (absF r.p.rho) := by
    change D.e (att.w .residual) = _
    rw [hgeoD.e_eq, coins.residual]
  have hw_eq : ∀ i : Fin 21, algebraMap F G (absF (r.w.val[i.val]?.getD Quintic.ZERO)) =
      (rho D m a.w) ^ i.val := by
    intro i
    obtain ⟨wi, hwi, _, _, vwi⟩ := hpow i.val i.isLt
    rw [hwi, Option.getD_some, vwi]; rfl
  have hBword : ∀ (i : Fin 21) (l : Lane),
      algebraMap F G (openingWord (bytes openings.val) i l 0) +
      ∑ j : Fin 29, absG (r.g.val[j.val + 1]?.getD Decic.ZERO) *
        algebraMap F G (openingWord (bytes openings.val) i l j.succ) =
      Bword D m (messages D layout a) a.w (r.lines i, l) := by
    intro i l
    simp only [Bword, batch, smul_eq_mul, hgeoD.e_eq]
    rw [hop_bytes, openingWord_eq_model_word hgeoD hlay (by rw [bytes_length]; exact hlenB) hleavesA i l 0]
    apply congrArg (algebraMap F G (IOP.word D (messages D layout a) (r.lines i, l) 0) + ·)
    apply Finset.sum_congr rfl; intro j _
    obtain ⟨z, hz, _, hvz⟩ := coins.affine j
    rw [hz, Option.getD_some, ← hvz,
      openingWord_eq_model_word hgeoD hlay (by rw [bytes_length]; exact hlenB) hleavesA i l j.succ]
    rfl
  -- Helper: joinHalf lo hi k matches the sum over i of w_i * (lineInvMap or V_lane)
  have hjoin_val : ∀ k : Fin 5,
      absG (joinHalf lo hi k.val) = ∑ i : Fin 21,
        (rho D m a.w) ^ i.val *
        match k.val with
        | 0 => lineInvMap (r.lines i).1 (fun l => (messages D layout a).V ((r.lines i).1, l)) 0
        | 1 => lineInvMap (r.lines i).1 (fun l => (messages D layout a).V ((r.lines i).1, l)) 1
        | 2 => lineInvMap (r.lines i).1 (fun l => (messages D layout a).V ((r.lines i).1, l)) 2
        | 3 => lineInvMap (r.lines i).1 (fun l => (messages D layout a).V ((r.lines i).1, l)) 3
        | _ => (messages D layout a).V (r.lines i) := by
    intro k
    obtain ⟨ql, hql, _, vql⟩ := hlo_val k
    obtain ⟨qh, hqh, _, vqh⟩ := hhi_val k
    rw [joinHalf_absG lo hi k hql hqh, vql, vqh]
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hV : ∀ l : Lane,
        (messages D layout a).V ((r.lines i).1, l) =
          algebraMap F G (foldedHalfF (bytes openings.val) i l 0) +
          AdjoinRoot.root (quadratic F) * algebraMap F G (foldedHalfF (bytes openings.val) i l 1) := by
      intro l
      rw [hop_bytes]
      exact folded_V_eq_pair hlay (by rw [bytes_length]; exact hlenB) hleavesA i l
    have hwi := hw_eq i
    have hklt := k.isLt
    match hk : k.val with
    | 0 =>
      simp only [lineInvMap, Fin.val_zero, map_mul, map_add, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]
      ring
    | 1 =>
      simp only [lineInvMap, Fin.val_one, map_mul, map_add, map_sub, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]
      have hd2 : divisor ((r.lines i).1, 0) 2 = divisor (r.lines i) 2 := rfl
      have hd3 : divisor ((r.lines i).1, 0) 3 = divisor (r.lines i) 3 := rfl
      rw [hd2, hd3]; ring
    | 2 =>
      simp only [lineInvMap, Fin.val_two, map_mul, map_add, map_sub, hwi, hV 0, hV 1, hV 2, hV 3,
        UScalar.ofNatCore_val_eq]
      have hd4 : divisor ((r.lines i).1, 0) 4 = divisor (r.lines i) 4 := rfl
      rw [hd4]; ring
    | 3 =>
      simp only [lineInvMap, show (3 : Lane).val = 3 by rfl, map_mul, map_sub, hwi,
        hV 0, hV 1, hV 2, hV 3, UScalar.ofNatCore_val_eq]
      have hd2 : divisor ((r.lines i).1, 0) 2 = divisor (r.lines i) 2 := rfl
      have hd3 : divisor ((r.lines i).1, 0) 3 = divisor (r.lines i) 3 := rfl
      have hd4 : divisor ((r.lines i).1, 0) 4 = divisor (r.lines i) 4 := rfl
      rw [hd2, hd3, hd4]; ring
    | 4 =>
      simp only [UScalar.ofNatCore_val_eq]
      have hVi : (messages D layout a).V (r.lines i) =
          (messages D layout a).V ((r.lines i).1, (r.lines i).2) := rfl
      rw [hVi, hV (r.lines i).2]
      simp only [map_mul, hwi]
      ring
    | _ + 5 => omega
  -- Helper: absG c_k matches sum over i of rho^i * circleInvMap (r.lines i) (Bword ...) k
  have hc_val : ∀ k : Fin 4,
      absG (([c0, c1, c2, c3] : List Decic)[k.val]?.getD Decic.ZERO) =
        ∑ i : Fin 21, (rho D m a.w) ^ i.val *
          circleInvMap (r.lines i) (fun l => Bword D m (messages D layout a) a.w (r.lines i, l)) k := by
    intro k
    obtain ⟨ck, hck, hvk⟩ := hjoint_val k
    rw [hvk]
    apply Finset.sum_congr rfl; intro i _
    obtain ⟨wi, p0, p1, p2, p3, r0, r1, r2, r3, hwi,
      hr0, hp0, hr1, hp1, hr2, hp2, hr3, hp3, _, _, _, _, vp0, vp1, vp2, vp3⟩ := hcirc i i.isLt
    have hwi' : algebraMap F G (absF wi) = (rho D m a.w) ^ i.val := by
      have := hw_eq i; rwa [hwi, Option.getD_some] at this
    rw [hBword i 0, hBword i 1, hBword i 2, hBword i 3]
    have hklt := k.isLt
    match hk : k.val with
    | 0 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr0); subst er
      simp only [hp0, vp0, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 1 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr1); subst er
      simp only [hp1, vp1, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 2 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr2); subst er
      simp only [hp2, vp2, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | 3 =>
      rw [hk] at hck; have er := Option.some.inj (hck.symm.trans hr3); subst er
      simp only [hp3, vp3, hadamardG, circleInvMap, map_mul, hwi', hk]; ring
    | _ + 4 => omega
  refine ⟨c0, c1, c2, c3, ejoint', cc0, cc1, cc2, cc3, ?_, ?_⟩
  · -- Left residual equation
    change (IOP.residual D m a.w (left D m (messages D layout a) a.w)).eval (rho D m a.w) = _
    rw [residual_eval_eq]
    have h0 := hc_val 0; have h1 := hc_val 1; have h2 := hc_val 2; have h3 := hc_val 3
    have h4 := hjoin_val 4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h0 h1 h2 h3
    simp only [show (4 : Fin 5).val = 4 by rfl] at h4
    rw [h0, h1, h2, h3, h4]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [hord i]
    simp only [left, mix, U, channels, hgeoD.inv₀_eq, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ,
      show Fin.succ (0 : Fin 3) = (1 : Lane) from rfl,
      show Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Lane) from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Lane) from rfl]
    have hu : (a.w .fold₀ : G) = absG r.u := coins.fold₀
    rw [hu]; ring
  · -- Query claim equation
    change queryClaim D m (messages D layout a) a.w = _
    simp only [queryClaim, residual_eval_eq, cubicAt]
    have h0 := hjoin_val 0; have h1 := hjoin_val 1; have h2 := hjoin_val 2; have h3 := hjoin_val 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [hord i]
    simp only [rightValue, mix, Vchan, channels, hgeoD.inv₁_eq, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ,
      show Fin.succ (0 : Fin 3) = (1 : Lane) from rfl,
      show Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Lane) from rfl,
      show Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Lane) from rfl]
    have hv : (a.w .fold₁ : G) = absG r.v := coins.fold₁
    rw [hv]; ring

#print axioms line_sums_half_g_refines
#print axioms source_line_inputs
end
end V2.Refine.OnlineProof
