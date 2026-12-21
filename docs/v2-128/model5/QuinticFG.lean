import model4.Helper
import Sound.Powers
import Mathlib.Tactic.LinearCombination

/-!
# Quintic, Prepared, and ScalarDot Arithmetic Refinement for Frozen PIN-3 `FGProver`

Ports `prover-refine3/QuinticArith.lean` to the frozen `V2-PIN-3` prover namespace
`FGProver` (`AspisV2Prover/Funs.lean`, SHA-256 `54792cd6`), adding `Prepared.new`,
`Prepared.mul`, `ScalarDot.new`, `ScalarDot.push`, and `ScalarDot.finish`, and
bridging `CanonF` / `absF` with `V2Model.Faerie.canonical` / `V2Model.Faerie.decode`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace V2Model.Model5.FGArith
open Aeneas Aeneas.Std FGProver V2.Sound
open FGProver.aspis_core.field FGProver.aspis_core.field.quintic
open V2.Sound.RO V2.Sound.RO.Exchange
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem bind_lift {α β : Type} (x : α) (f : α → Result β) :
    Aeneas.Std.bind (Aeneas.Std.lift x) f = f x := by
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]

def CanonM31 (x : M31) : Prop := x.val < p
def absM31 (x : M31) : M := (x.val : M)

theorem emitted_P_val : aspis_core.field.P.val = p := by
  unfold aspis_core.field.P; decide

theorem emitted_P_U32_val : P_U32.val = p := by
  unfold P_U32; decide

theorem u32_add_no_wrap (x y : U32) (h : x.val + y.val < 4294967296) :
    (U32.wrapping_add x y).val = x.val + y.val := by
  rw [U32.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

theorem u32_sub_no_wrap (x y : U32) (h : y.val ≤ x.val) :
    (U32.wrapping_sub x y).val = x.val - y.val := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (4294967296 - y.val)) % 4294967296 = x.val - y.val
  have hx := U32.le_max x
  have hy := U32.le_max y
  have he : x.val + (4294967296 - y.val) = (x.val - y.val) + 4294967296 := by omega
  rw [he, Nat.add_mod]
  have hb : x.val - y.val < 4294967296 := by omega
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hb]

theorem m31_add_refines (x y : M31) (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, M31.add x y = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x + absM31 y := by
  unfold CanonM31 at hx hy
  have hv : (U32.wrapping_add x y).val = x.val + y.val := u32_add_no_wrap x y (by
    simp only [p, Nat.reducePow, Nat.reduceSub] at *; omega)
  refine ⟨if U32.wrapping_add x y ≥ aspis_core.field.P
      then U32.wrapping_sub (U32.wrapping_add x y) aspis_core.field.P
      else U32.wrapping_add x y, ?_, ?_, ?_⟩
  · simp only [M31.add, bind_lift]; split_ifs <;> rfl
  · split_ifs with h
    · have hsub := u32_sub_no_wrap (U32.wrapping_add x y) aspis_core.field.P h
      unfold CanonM31; rw [hsub, hv, emitted_P_val]; omega
    · unfold CanonM31
      have hlt : ¬ p ≤ (U32.wrapping_add x y).val := by
        change ¬ aspis_core.field.P.val ≤ _ at h; rwa [emitted_P_val] at h
      omega
  · split_ifs with h
    · have hsub := u32_sub_no_wrap (U32.wrapping_add x y) aspis_core.field.P h
      have hge : p ≤ x.val + y.val := by
        change aspis_core.field.P.val ≤ _ at h; rwa [emitted_P_val, hv] at h
      unfold absM31
      rw [hsub, hv, emitted_P_val, Nat.cast_sub hge, ZMod.natCast_self, sub_zero, Nat.cast_add]
    · unfold absM31; rw [hv, Nat.cast_add]

theorem m31_sub_refines (x y : M31) (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, M31.sub x y = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x - absM31 y := by
  unfold CanonM31 at hx hy
  have hp : p = 2147483647 := rfl
  have h1 : (U32.wrapping_add x aspis_core.field.P).val = x.val + p := by
    rw [u32_add_no_wrap, emitted_P_val]; rw [emitted_P_val]; omega
  have h2 : (U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y).val = x.val + p - y.val := by
    rw [u32_sub_no_wrap, h1]; rw [h1]; omega
  let d := U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y
  refine ⟨if d ≥ aspis_core.field.P then U32.wrapping_sub d aspis_core.field.P else d, ?_, ?_, ?_⟩
  · simp only [M31.sub, bind_lift, d]; split_ifs <;> rfl
  · split_ifs with h
    · unfold CanonM31
      rw [u32_sub_no_wrap d aspis_core.field.P h, emitted_P_val]
      rw [show d.val = x.val + p - y.val from h2]; omega
    · unfold CanonM31
      have hlt : ¬ p ≤ d.val := by
        change ¬ aspis_core.field.P.val ≤ d.val at h; rwa [emitted_P_val] at h
      omega
  · have hcast : (d.val : M) = (x.val : M) - (y.val : M) := by
      rw [show d.val = x.val + p - y.val from h2, Nat.cast_sub (by omega), Nat.cast_add,
        ZMod.natCast_self, add_zero]
    split_ifs with h
    · unfold absM31
      have hge : p ≤ d.val := by
        change aspis_core.field.P.val ≤ d.val at h; rwa [emitted_P_val] at h
      rw [u32_sub_no_wrap d aspis_core.field.P h, emitted_P_val, Nat.cast_sub hge,
        ZMod.natCast_self, sub_zero, hcast]
    · exact hcast

def limb {α : Type} [Inhabited α] (x : Array α 5#usize) (i : ℕ) : α :=
  x.val[i]?.getD default

def CanonF (x : Quintic) : Prop :=
  CanonM31 (limb x 0) ∧ CanonM31 (limb x 1) ∧ CanonM31 (limb x 2) ∧
  CanonM31 (limb x 3) ∧ CanonM31 (limb x 4)

def eval5 (a b c d e : M) : F :=
  let t := AdjoinRoot.root V2.Sound.quintic
  let j := algebraMap M F
  j a + j b * t + j c * t^2 + j d * t^3 + j e * t^4

def absF (x : Quintic) : F :=
  eval5 (absM31 (limb x 0)) (absM31 (limb x 1)) (absM31 (limb x 2))
    (absM31 (limb x 3)) (absM31 (limb x 4))

theorem quintic_zero_canon : CanonF Quintic.ZERO := by
  unfold CanonF Quintic.ZERO CanonM31 limb; decide

theorem quintic_zero_abs : absF Quintic.ZERO = 0 := by
  unfold absF eval5 Quintic.ZERO absM31 limb; simp [Array.repeat_val]

theorem eval5_add (a b c d e f g h i j : M) :
    eval5 (a + f) (b + g) (c + h) (d + i) (e + j) = eval5 a b c d e + eval5 f g h i j := by
  simp only [eval5, map_add]; ring

theorem eval5_sub (a b c d e f g h i j : M) :
    eval5 (a - f) (b - g) (c - h) (d - i) (e - j) = eval5 a b c d e - eval5 f g h i j := by
  simp only [eval5, map_sub]; ring

def five {α : Type} (a b c d e : α) : Array α 5#usize :=
  Array.make 5#usize [a, b, c, d, e]

theorem expand_five {α : Type} [Inhabited α] (x : Array α 5#usize) :
    five (limb x 0) (limb x 1) (limb x 2) (limb x 3) (limb x 4) = x := by
  apply Aeneas.Std.Array.ext
  have h : x.val.length = 5 := x.property
  simp only [five, Array.make_val, limb]
  generalize x.val = l at h ⊢
  match l with
  | [a, b, c, d, e] => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h

theorem idx0 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 0#usize = Result.ok (limb x 0) := by
  rw [← expand_five x]; rfl

theorem idx1 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 1#usize = Result.ok (limb x 1) := by
  rw [← expand_five x]; rfl

theorem idx2 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 2#usize = Result.ok (limb x 2) := by
  rw [← expand_five x]; rfl

theorem idx3 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 3#usize = Result.ok (limb x 3) := by
  rw [← expand_five x]; rfl

theorem idx4 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 4#usize = Result.ok (limb x 4) := by
  rw [← expand_five x]; rfl

theorem read_at (x : Quintic) (i : Usize) (h : i.val < 5) :
    Array.index_usize x i = Result.ok (limb x i.val) := by
  have hi : i.val < x.val.length := by rw [x.property]; exact h
  simp [Array.index_usize, limb, List.getElem?_eq_getElem hi]

theorem write_at (x : Quintic) (i : Usize) (a : U32) (h : i.val < 5) :
    Array.update x i a = Result.ok (Aeneas.Std.Array.set x i a) := by
  have hi : i.val < x.val.length := by rw [x.property]; exact h
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi]

theorem write_all (a b c d e : U32) :
    (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set
      (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Array.repeat 5#usize 0#u32)
        0#usize a) 1#usize b) 2#usize c) 3#usize d) 4#usize e) =
      five a b c d e := by
  apply Aeneas.Std.Array.ext
  simp only [Aeneas.Std.Array.set_val_eq, Array.repeat_val, UScalar.ofNatCore_val_eq,
    five, Array.make_val]
  rfl

theorem next_val (i n : Usize) (h : i < n) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def, UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.hBounds)

/-! ### M31 and U64 Mersenne folding -/

private def mersenneFold (n : ℕ) : ℕ := n % 2147483648 + n / 2147483648

private theorem mersenneFold_residue (n : ℕ) : (mersenneFold n : M) = (n : M) := by
  have he := Nat.mod_add_div n 2147483648
  have hc := congrArg (fun k : ℕ => (k : M)) he
  have hb : ((2147483648 : ℕ) : M) = 1 := by
    change ((p + 1 : ℕ) : ZMod p) = 1
    rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  simpa only [mersenneFold, Nat.cast_add, Nat.cast_mul, hb, one_mul] using hc

private theorem mersenneFold_u64_bound (n : ℕ) (hn : n < 18446744073709551616) :
    mersenneFold n ≤ 10737418238 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  unfold mersenneFold; omega

private theorem canonical_limb_product_bound (a b : ℕ) (ha : a < p) (hb : b < p) :
    a * b ≤ 4611686009837453316 :=
  Nat.mul_le_mul (show a ≤ 2147483646 by unfold p at ha; omega)
    (show b ≤ 2147483646 by unfold p at hb; omega)

theorem u64_add_no_wrap (x y : U64) (h : x.val + y.val < 18446744073709551616) :
    (U64.wrapping_add x y).val = x.val + y.val := by
  rw [U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u64_sub_no_wrap (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val - y.val := by
  rw [U64.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (18446744073709551616 - y.val)) % 18446744073709551616 = _
  have hx := U64.le_max x; have hy := U64.le_max y
  rw [show x.val + (18446744073709551616 - y.val) =
      x.val - y.val + 18446744073709551616 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private theorem u64_mul_no_wrap (x y : U64) (h : x.val * y.val < 18446744073709551616) :
    (U64.wrapping_mul x y).val = x.val * y.val := by
  rw [U64.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u32_wide_product_no_wrap (x y : U32) :
    (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val = x.val * y.val := by
  rw [u64_mul_no_wrap, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  have hx := U32.le_max x; have hy := U32.le_max y
  have hp := Nat.mul_le_mul hx hy
  change x.val * y.val ≤ 4294967295 * 4294967295 at hp; omega

private theorem u64_shr31_value (x : U64) :
    (U64.wrapping_shr x 31#u32).val = x.val / 2147483648 := by
  change (x.bv.ushiftRight (31 % 64)).toNat = _
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem u64_maskP_value (x : U64) :
    (x &&& UScalar.cast .U64 aspis_core.field.P).val = x.val % 2147483648 := by
  rw [UScalar.val_and, U32.cast_U64_val_eq, emitted_P_val]
  change x.val &&& (2^31 - 1) = x.val % 2^31
  exact Nat.and_two_pow_sub_one_eq_mod _ _

def fold64 (x : U64) : U64 :=
  U64.wrapping_add (x &&& P_U64) (U64.wrapping_shr x 31#u32)

theorem fold_eq (x : U64) : fold_m31 x = Result.ok (fold64 x) := by
  simp only [fold_m31, bind_lift, fold64]

private theorem fold_val (x : U64) : (fold64 x).val = mersenneFold x.val := by
  have eq : P_U64 = UScalar.cast .U64 aspis_core.field.P := by
    apply UScalar.val_eq_imp; rw [U32.cast_U64_val_eq, emitted_P_val, P_U64]; rfl
  rw [fold64, eq]
  have hb := mersenneFold_u64_bound x.val (by have := U64.le_max x; omega)
  rw [u64_add_no_wrap _ _ (by rw [u64_maskP_value, u64_shr31_value]; unfold mersenneFold at hb; omega),
    u64_maskP_value, u64_shr31_value]; rfl

private theorem red1_refines (x : U64) (h : x.val ≤ 4611686009837453316) :
    ∃ z, red1 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (x.val : M) := by
  let v := fold64 x
  have hv : v.val < 2 * p := by
    rw [show v = fold64 x from rfl, fold_val, mersenneFold]; change _ < 4294967294; omega
  have he : (v.val : M) = (x.val : M) := by
    rw [show v = fold64 x from rfl, fold_val, mersenneFold_residue]
  have hp : P_U64.val = p := by rw [P_U64]; rfl
  by_cases hg : v ≥ P_U64
  · have hl : p ≤ v.val := hp ▸ (show P_U64.val ≤ v.val from hg)
    let w := U64.wrapping_sub v P_U64
    have hw : w.val = v.val - p := by rw [show w = _ from rfl, u64_sub_no_wrap _ _ hg, hp]
    have hc : w.val < p := by omega
    have hn : w.val < 2 ^ UScalarTy.U32.numBits := by
      change w.val < 4294967296; change w.val < 2147483647 at hc; omega
    refine ⟨UScalar.cast .U32 w, ?_, ?_, ?_⟩
    · simp only [red1, fold_eq, bind_ok]; rw [ite_eq_left (show fold64 x ≥ P_U64 from hg), bind_ok]
    · rw [CanonM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn]; exact hc
    · rw [absM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn, hw,
        Nat.cast_sub hl, ZMod.natCast_self, sub_zero, he]
  · have hc : v.val < p := by rw [← hp]; exact lt_of_not_ge hg
    have hn : v.val < 2 ^ UScalarTy.U32.numBits := by
      change v.val < 4294967296; change v.val < 2147483647 at hc; omega
    refine ⟨UScalar.cast .U32 v, ?_, ?_, ?_⟩
    · simp only [red1, fold_eq, bind_ok]; rw [ite_eq_right (show ¬ fold64 x ≥ P_U64 from hg), bind_ok]
    · rw [CanonM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn]; exact hc
    · rw [absM31, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hn, he]

private theorem fast_mul (x y : U32) (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, m31_mul_fast x y = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x * absM31 y := by
  obtain ⟨z, e, c, r⟩ := red1_refines
    (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y))
    (by rw [u32_wide_product_no_wrap]; exact canonical_limb_product_bound _ _ hx hy)
  refine ⟨z, by simp only [m31_mul_fast, bind_lift, e, bind_ok], c, ?_⟩
  rw [r, u32_wide_product_no_wrap, Nat.cast_mul]; rfl

private theorem m31_squares (x : U32) (n i : Usize) (hx : CanonM31 x) :
    ∃ z, m31_sqn_loop x n i = Result.ok z ∧ CanonM31 z ∧
      absM31 z = absM31 x ^ (2 ^ (n.val - i.val)) := by
  generalize he : n.val - i.val = k
  induction k generalizing x i with
  | zero =>
    have hg : ¬ i < n := Nat.not_lt.mpr (by omega)
    refine ⟨x, ?_, hx, by rw [pow_zero, pow_one]⟩
    unfold m31_sqn_loop; rw [loop]; simp only [m31_sqn_loop.body, hg, ↓reduceIte, bind_ok]
  | succ k ih =>
    have hg : i < n := by change i.val < n.val; omega
    obtain ⟨y, ey, cy, ry⟩ := fast_mul x x hx hx
    obtain ⟨z, ez, cz, rz⟩ := ih y (Usize.wrapping_add i 1#usize) cy (by rw [next_val i n hg]; omega)
    refine ⟨z, ?_, cz, ?_⟩
    · unfold m31_sqn_loop at ez ⊢; rw [loop]
      simpa only [m31_sqn_loop.body, hg, ↓reduceIte, ey, bind_ok, bind_lift] using ez
    · rw [rz, ry, ← pow_two, ← pow_mul, pow_succ' 2 k]

private def Power (a : M) (x : U32) (n : ℕ) := CanonM31 x ∧ absM31 x = a ^ n

private theorem power_mul {a : M} {x y : U32} {m n : ℕ} (hx : Power a x m) (hy : Power a y n) :
    ∃ z, m31_mul_fast x y = Result.ok z ∧ Power a z (m + n) := by
  obtain ⟨z, e, c, r⟩ := fast_mul x y hx.1 hy.1
  exact ⟨z, e, c, by rw [r, hx.2, hy.2, pow_add]⟩

private theorem power_sqn {a : M} {x : U32} {m : ℕ} (hx : Power a x m) (n : Usize) :
    ∃ z, m31_sqn x n = Result.ok z ∧ Power a z (m * 2 ^ n.val) := by
  obtain ⟨z, e, c, r⟩ := m31_squares x n 0#usize hx.1
  exact ⟨z, e, c, by rw [r, hx.2, pow_mul]; rfl⟩

private theorem m31_inverse (x : U32) (hx : CanonM31 x) :
    ∃ z, m31_inv x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (absM31 x)⁻¹ := by
  have inv_exp : ∀ a : M, a ^ (p - 2) = a⁻¹ := fun a => by
    by_cases hz : a = 0
    · rw [hz, inv_zero, zero_pow (by decide : p - 2 ≠ 0)]
    apply mul_right_cancel₀ hz
    rw [inv_mul_cancel₀ hz, ← pow_succ, show p - 2 + 1 = p - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hz
  have a : Power (absM31 x) x 1 := ⟨hx, (pow_one _).symm⟩
  obtain ⟨_, e₁, b⟩ := power_mul a a
  obtain ⟨_, e₂, c⟩ := power_mul b a
  obtain ⟨_, e₃, d⟩ := power_mul c c
  obtain ⟨_, e₄, f⟩ := power_mul d a
  obtain ⟨_, e₅, g⟩ := power_sqn f 3#usize
  obtain ⟨_, e₆, h⟩ := power_mul g f
  obtain ⟨_, e₇, i⟩ := power_sqn h 6#usize
  obtain ⟨_, e₈, j⟩ := power_mul i h
  obtain ⟨_, e₉, k⟩ := power_sqn j 3#usize
  obtain ⟨_, e₁₀, l⟩ := power_mul k f
  obtain ⟨_, e₁₁, m⟩ := power_sqn l 14#usize
  obtain ⟨_, e₁₂, n⟩ := power_sqn j 2#usize
  obtain ⟨_, e₁₃, o⟩ := power_mul n c
  obtain ⟨_, e₁₄, q⟩ := power_mul m o
  obtain ⟨_, e₁₅, r⟩ := power_sqn q 2#usize
  obtain ⟨z, e₁₆, s⟩ := power_mul r a
  refine ⟨z, ?_, s.1, s.2.trans (inv_exp _)⟩
  simp only [m31_inv, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆, bind_ok]

/-! ### Quintic `from_m31`, `add`, `sub` -/

theorem f_from_m31 (v : M31) (hv : CanonM31 v) :
    ∃ z, Quintic.from_m31 v = Result.ok z ∧ CanonF z ∧ absF z = algebraMap M F (absM31 v) := by
  refine ⟨five v 0#u32 0#u32 0#u32 0#u32, rfl, ?_, ?_⟩
  · refine ⟨hv, ?_, ?_, ?_, ?_⟩ <;> (change (0#u32).val < p; decide)
  · change eval5 (absM31 v) (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) (absM31 0#u32) = _
    simp [eval5, absM31]

private def plus (a b : U32) : U32 :=
  let s := U32.wrapping_add a b
  if s ≥ P_U32 then U32.wrapping_sub s P_U32 else s

private def minus (a b : U32) : U32 :=
  if a ≥ b then U32.wrapping_sub a b else U32.wrapping_add a (U32.wrapping_sub P_U32 b)

private theorem plus_ok (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (plus a b) ∧ absM31 (plus a b) = absM31 a + absM31 b := by
  unfold CanonM31 at ha hb
  have hv : (U32.wrapping_add a b).val = a.val + b.val :=
    u32_add_no_wrap a b (by simp only [p, Nat.reducePow, Nat.reduceSub] at *; omega)
  unfold plus
  dsimp only
  split_ifs with h
  · have hge : p ≤ (U32.wrapping_add a b).val := by
      change P_U32.val ≤ _ at h; rwa [emitted_P_U32_val] at h
    have hsub := u32_sub_no_wrap (U32.wrapping_add a b) P_U32 h
    rw [emitted_P_U32_val, hv] at hsub
    refine ⟨by unfold CanonM31; omega, ?_⟩
    unfold absM31
    rw [hsub, Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, Nat.cast_add]
  · have hlt : (U32.wrapping_add a b).val < p := by
      have : ¬ P_U32.val ≤ (U32.wrapping_add a b).val := h
      rw [emitted_P_U32_val] at this; omega
    exact ⟨hlt, by unfold absM31; rw [hv, Nat.cast_add]⟩

private theorem minus_ok (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (minus a b) ∧ absM31 (minus a b) = absM31 a - absM31 b := by
  unfold CanonM31 at *
  unfold minus absM31
  split
  · rename_i h
    rw [u32_sub_no_wrap _ _ h, Nat.cast_sub (show b.val ≤ a.val from h)]
    exact ⟨by omega, rfl⟩
  · rename_i h
    have hl : a.val < b.val := lt_of_not_ge h
    have he := u32_sub_no_wrap P_U32 b (by rw [emitted_P_U32_val]; omega)
    rw [emitted_P_U32_val] at he
    rw [u32_add_no_wrap _ _ (by rw [he]; have : p = 2147483647 := rfl; omega), he,
      Nat.cast_add, Nat.cast_sub hb.le, ZMod.natCast_self, zero_sub, sub_eq_add_neg]
    exact ⟨by omega, rfl⟩

private theorem add_step (x y z : Quintic) (i j : Usize) (h : i.val < 5) (e : j.val = i.val + 1) :
    Quintic.add_loop x y z i = Quintic.add_loop x y
      (Aeneas.Std.Array.set z i (plus (limb x i.val) (limb y i.val))) j := by
  have lt : i < 5#usize := h
  have eq : Usize.wrapping_add i 1#usize = j :=
    UScalar.val_eq_imp _ _ ((next_val i 5#usize lt).trans e.symm)
  unfold Quintic.add_loop; rw [loop]
  simp only [Quintic.add_loop.body, lt, ↓reduceIte, read_at _ _ h, bind_ok, bind_lift, eq, plus]
  split <;> simp only [bind_ok, write_at _ _ _ h]

private theorem add_done (x y z : Quintic) : Quintic.add_loop x y z 5#usize = Result.ok z := by
  unfold Quintic.add_loop; rw [loop]
  have h : ¬ (5#usize < 5#usize) := lt_irrefl _
  simp only [Quintic.add_loop.body, h, ↓reduceIte, bind_ok]

theorem f_add (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.add x y = Result.ok z ∧ CanonF z ∧ absF z = absF x + absF y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  obtain ⟨c0, e0⟩ := plus_ok _ _ x0 y0
  obtain ⟨c1, e1⟩ := plus_ok _ _ x1 y1
  obtain ⟨c2, e2⟩ := plus_ok _ _ x2 y2
  obtain ⟨c3, e3⟩ := plus_ok _ _ x3 y3
  obtain ⟨c4, e4⟩ := plus_ok _ _ x4 y4
  have hadd : Quintic.add x y = Result.ok (five
      (plus (limb x 0) (limb y 0)) (plus (limb x 1) (limb y 1))
      (plus (limb x 2) (limb y 2)) (plus (limb x 3) (limb y 3))
      (plus (limb x 4) (limb y 4))) := by
    unfold Quintic.add; dsimp only
    simp only [add_step _ _ _ 0#usize 1#usize (by simp) (by simp),
      add_step _ _ _ 1#usize 2#usize (by simp) (by simp),
      add_step _ _ _ 2#usize 3#usize (by simp) (by simp),
      add_step _ _ _ 3#usize 4#usize (by simp) (by simp),
      add_step _ _ _ 4#usize 5#usize (by simp) (by simp)]
    rw [add_done, bind_ok, write_all]; simp only [UScalar.ofNatCore_val_eq]
  refine ⟨_, hadd, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  change eval5 (absM31 (plus (limb x 0) (limb y 0))) (absM31 (plus (limb x 1) (limb y 1)))
    (absM31 (plus (limb x 2) (limb y 2))) (absM31 (plus (limb x 3) (limb y 3)))
    (absM31 (plus (limb x 4) (limb y 4))) = _
  rw [e0, e1, e2, e3, e4, eval5_add]; rfl

private theorem sub_step (x y z : Quintic) (i j : Usize) (h : i.val < 5) (e : j.val = i.val + 1) :
    Quintic.sub_loop x y z i = Quintic.sub_loop x y
      (Aeneas.Std.Array.set z i (minus (limb x i.val) (limb y i.val))) j := by
  have lt : i < 5#usize := h
  have eq : Usize.wrapping_add i 1#usize = j :=
    UScalar.val_eq_imp _ _ ((next_val i 5#usize lt).trans e.symm)
  unfold Quintic.sub_loop; rw [loop]
  simp only [Quintic.sub_loop.body, lt, ↓reduceIte, read_at _ _ h, bind_ok, bind_lift, eq, minus]
  split <;> simp only [bind_ok, write_at _ _ _ h]

private theorem sub_done (x y z : Quintic) : Quintic.sub_loop x y z 5#usize = Result.ok z := by
  unfold Quintic.sub_loop; rw [loop]
  have h : ¬ (5#usize < 5#usize) := lt_irrefl _
  simp only [Quintic.sub_loop.body, h, ↓reduceIte, bind_ok]

theorem f_sub (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.sub x y = Result.ok z ∧ CanonF z ∧ absF z = absF x - absF y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  obtain ⟨c0, e0⟩ := minus_ok _ _ x0 y0
  obtain ⟨c1, e1⟩ := minus_ok _ _ x1 y1
  obtain ⟨c2, e2⟩ := minus_ok _ _ x2 y2
  obtain ⟨c3, e3⟩ := minus_ok _ _ x3 y3
  obtain ⟨c4, e4⟩ := minus_ok _ _ x4 y4
  have hsub : Quintic.sub x y = Result.ok (five
      (minus (limb x 0) (limb y 0)) (minus (limb x 1) (limb y 1))
      (minus (limb x 2) (limb y 2)) (minus (limb x 3) (limb y 3))
      (minus (limb x 4) (limb y 4))) := by
    unfold Quintic.sub; dsimp only
    simp only [sub_step _ _ _ 0#usize 1#usize (by simp) (by simp),
      sub_step _ _ _ 1#usize 2#usize (by simp) (by simp),
      sub_step _ _ _ 2#usize 3#usize (by simp) (by simp),
      sub_step _ _ _ 3#usize 4#usize (by simp) (by simp),
      sub_step _ _ _ 4#usize 5#usize (by simp) (by simp)]
    rw [sub_done, bind_ok, write_all]; simp only [UScalar.ofNatCore_val_eq]
  refine ⟨_, hsub, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  change eval5 (absM31 (minus (limb x 0) (limb y 0))) (absM31 (minus (limb x 1) (limb y 1)))
    (absM31 (minus (limb x 2) (limb y 2))) (absM31 (minus (limb x 3) (limb y 3)))
    (absM31 (minus (limb x 4) (limb y 4))) = _
  rw [e0, e1, e2, e3, e4, eval5_sub]; rfl

/-! ### Quintic `mul_m31` and `mul` -/

def Fits (v : U64) (n : ℕ) (a : M) := v.val ≤ n ∧ (v.val : M) = a
private abbrev cap := 137438953408
private abbrev wide (a b : U32) := U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)

theorem product_fit {a b : U32} (ha : CanonM31 a) (hb : CanonM31 b) :
    Fits (wide a b) 4611686009837453316 (absM31 a * absM31 b) := by
  rw [Fits, wide, u32_wide_product_no_wrap, Nat.cast_mul]
  exact ⟨canonical_limb_product_bound _ _ ha hb, rfl⟩

theorem sum_fit {x y : U64} {n m : ℕ} {a b : M} (hx : Fits x n a) (hy : Fits y m b)
    (h : n + m < 18446744073709551616) : Fits (U64.wrapping_add x y) (n + m) (a + b) := by
  have hb := Nat.add_le_add hx.1 hy.1
  rw [Fits, u64_add_no_wrap _ _ (lt_of_le_of_lt hb h), Nat.cast_add, hx.2, hy.2]
  exact ⟨hb, rfl⟩

theorem fold_fit {x : U64} {n : ℕ} {a : M} (hx : Fits x n a) :
    Fits (fold64 x) 10737418238 a := by
  rw [Fits, fold_val, mersenneFold_residue, hx.2]
  exact ⟨mersenneFold_u64_bound _ (by have := U64.le_max x; omega), rfl⟩

theorem six_fit {x : U64} {a : M} (hx : Fits x 10737418238 a) :
    Fits (U64.wrapping_mul 6#u64 x) 64424509428 (6 * a) := by
  have h := hx.1; have e : (6#u64).val = 6 := rfl
  rw [Fits, u64_mul_no_wrap _ _ (by rw [e]; omega), e, Nat.cast_mul, hx.2, Nat.cast_ofNat]
  exact ⟨by omega, rfl⟩

theorem widen {x : U64} {a : M} {n : ℕ} (hx : Fits x n a) (h : n ≤ cap) :
    Fits x cap a := ⟨le_trans hx.1 h, hx.2⟩

theorem reduce_fit {x : U64} {a : M} {n : ℕ} (hx : Fits x n a)
    (h : n ≤ 4611686009837453316) :
    ∃ z, red1 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = a := by
  obtain ⟨z, e, c, r⟩ := red1_refines x (le_trans hx.1 h)
  exact ⟨z, e, c, r.trans hx.2⟩

private theorem root5 : (AdjoinRoot.root V2.Sound.quintic) ^ 5 =
    AdjoinRoot.root V2.Sound.quintic + 6 := by
  have h : Polynomial.aeval (AdjoinRoot.root V2.Sound.quintic) V2.Sound.quintic = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have e : ∀ t : F, Polynomial.aeval t V2.Sound.quintic = t ^ 5 - t - 6 := fun t => by
    simp only [V2.Sound.quintic, map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
  rw [e] at h; exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)

theorem eval5_mul (a b c d e f g h i j : M) :
    let s := b * j + c * i + d * h + e * g
    let t := c * j + d * i + e * h
    let u := d * j + e * i
    let v := e * j
    eval5 (a * f + 6 * s) (a * g + b * f + s + 6 * t) (a * h + b * g + c * f + t + 6 * u)
      (a * i + b * h + c * g + d * f + u + 6 * v) (a * j + b * i + c * h + d * g + e * f + v) =
      eval5 a b c d e * eval5 f g h i j := by
  simp only [eval5, map_add, map_mul, map_ofNat]
  generalize hx : AdjoinRoot.root V2.Sound.quintic = x
  have eq := root5; rw [hx] at eq
  let l := algebraMap M F
  linear_combination -(l b * l j + l c * l i + l d * l h + l e * l g +
    (l c * l j + l d * l i + l e * l h) * x +
    (l d * l j + l e * l i) * x ^ 2 + l e * l j * x ^ 3) * eq

theorem abs_five (a b c d e : U32) :
    absF (five a b c d e) = eval5 (absM31 a) (absM31 b) (absM31 c) (absM31 d) (absM31 e) := rfl

theorem f_mul_m31 (x : Quintic) (y : M31) (hx : CanonF x) (hy : CanonM31 y) :
    ∃ z, Quintic.mul_m31 x y = Result.ok z ∧ CanonF z ∧
      absF z = absF x * algebraMap M F (absM31 y) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨z0, e0, c0, r0⟩ := reduce_fit (product_fit x0 hy) le_rfl
  obtain ⟨z1, e1, c1, r1⟩ := reduce_fit (product_fit x1 hy) le_rfl
  obtain ⟨z2, e2, c2, r2⟩ := reduce_fit (product_fit x2 hy) le_rfl
  obtain ⟨z3, e3, c3, r3⟩ := reduce_fit (product_fit x3 hy) le_rfl
  obtain ⟨z4, e4, c4, r4⟩ := reduce_fit (product_fit x4 hy) le_rfl
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · simp only [wide] at e0 e1 e2 e3 e4
    simp only [Quintic.mul_m31, idx0, idx1, idx2, idx3, idx4, bind_ok, bind_lift,
      e0, e1, e2, e3, e4, five]
  · rw [abs_five, r0, r1, r2, r3, r4]
    simp only [absF, eval5, map_mul]; ring

private def Raw (x : Array U64 5#usize) (a : F) : Prop :=
  ∃ b c d e f : M, Fits (limb x 0) cap b ∧ Fits (limb x 1) cap c ∧
    Fits (limb x 2) cap d ∧ Fits (limb x 3) cap e ∧ Fits (limb x 4) cap f ∧
    eval5 b c d e f = a

private theorem raw_intro {a b c d e : M} {u v w x y : U64} {z : F}
    (hu : Fits u cap a) (hv : Fits v cap b) (hw : Fits w cap c)
    (hx : Fits x cap d) (hy : Fits y cap e) (eq : eval5 a b c d e = z) :
    Raw (five u v w x y) z :=
  ⟨a, b, c, d, e, hu, hv, hw, hx, hy, eq⟩

private theorem raw_product (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.mul_raw x y = Result.ok z ∧ Raw z (absF x * absF y) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have c0 := fold_fit (product_fit x0 y0)
  have c1 := fold_fit (sum_fit (product_fit x0 y1) (product_fit x1 y0) (by decide))
  have c2 := fold_fit (sum_fit (sum_fit (product_fit x0 y2) (product_fit x1 y1) (by decide)) (product_fit x2 y0) (by decide))
  have c3 := fold_fit (sum_fit (sum_fit (sum_fit (product_fit x0 y3) (product_fit x1 y2) (by decide)) (product_fit x2 y1) (by decide)) (product_fit x3 y0) (by decide))
  have c4 := fold_fit (sum_fit (fold_fit (sum_fit (sum_fit (sum_fit (product_fit x0 y4) (product_fit x1 y3) (by decide)) (product_fit x2 y2) (by decide)) (product_fit x3 y1) (by decide))) (product_fit x4 y0) (by decide))
  have c5 := fold_fit (sum_fit (sum_fit (sum_fit (product_fit x1 y4) (product_fit x2 y3) (by decide)) (product_fit x3 y2) (by decide)) (product_fit x4 y1) (by decide))
  have c6 := fold_fit (sum_fit (sum_fit (product_fit x2 y4) (product_fit x3 y3) (by decide)) (product_fit x4 y2) (by decide))
  have c7 := fold_fit (sum_fit (product_fit x3 y4) (product_fit x4 y3) (by decide))
  have c8 := fold_fit (product_fit x4 y4)
  have r0 := widen (sum_fit c0 (six_fit c5) (by decide)) (by decide)
  have r1 := widen (sum_fit (sum_fit c1 c5 (by decide)) (six_fit c6) (by decide)) (by decide)
  have r2 := widen (sum_fit (sum_fit c2 c6 (by decide)) (six_fit c7) (by decide)) (by decide)
  have r3 := widen (sum_fit (sum_fit c3 c7 (by decide)) (six_fit c8) (by decide)) (by decide)
  have r4 := widen (sum_fit c4 c8 (by decide)) (by decide)
  have h := raw_intro r0 r1 r2 r3 r4 (eval5_mul _ _ _ _ _ _ _ _ _ _)
  refine ⟨_, ?_, h⟩
  simp only [Quintic.mul_raw, idx0, idx1, idx2, idx3, idx4, bind_ok, bind_lift, fold_eq, wide, five]

theorem f_mul (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.mul x y = Result.ok z ∧ CanonF z ∧ absF z = absF x * absF y := by
  obtain ⟨r, er, a, b, c, d, e, h0, h1, h2, h3, h4, eq⟩ := raw_product x y hx hy
  obtain ⟨z0, e0, k0, m0⟩ := reduce_fit h0 (by decide)
  obtain ⟨z1, e1, k1, m1⟩ := reduce_fit h1 (by decide)
  obtain ⟨z2, e2, k2, m2⟩ := reduce_fit h2 (by decide)
  obtain ⟨z3, e3, k3, m3⟩ := reduce_fit h3 (by decide)
  obtain ⟨z4, e4, k4, m4⟩ := reduce_fit h4 (by decide)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨k0, k1, k2, k3, k4⟩, ?_⟩
  · simp only [Quintic.mul, er, idx0, idx1, idx2, idx3, idx4, e0, e1, e2, e3, e4, bind_ok, five]
  · rw [abs_five, m0, m1, m2, m3, m4, eq]

/-! ### Zero test and `Quintic.try_inv` via Frobenius norm -/

private theorem basis_value {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f) ^ i.val := by
  subst n
  let b := AdjoinRoot.powerBasis h
  have eq : b.dim = f.natDegree := AdjoinRoot.powerBasis_dim h
  let e := finCongr eq
  change b.basis.equivFun.symm (fun i => x (e i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]; rfl

private theorem basis5 (x : Fin 5 → M) :
    Payload.quinticBasis.symm x = eval5 (x 0) (x 1) (x 2) (x 3) (x 4) := by
  rw [Payload.quinticBasis, basis_value]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
    pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold eval5; simp only [← add_assoc]; rfl

private theorem coordinates (x : Quintic) :
    Payload.quinticBasis (absF x) = fun i => absM31 (limb x i.val) := by
  apply Payload.quinticBasis.symm.injective
  rw [Equiv.symm_apply_apply, basis5]; rfl

private theorem all_eq_u32 (xs ys : List U32) (h : xs.length = ys.length) :
    (List.allM (fun (x, y) => do
      let b ← core.cmp.PartialEqU32.ne x y
      Result.ok (decide (¬ b = true))) (List.zip xs ys)) =
    Result.ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have e := ih ys (by simpa using h)
      by_cases eq : a = b
      · subst b; simp [liftFun2] at e ⊢; exact e
      · have ne : a.val ≠ b.val := fun v => eq (UScalar.val_eq_imp _ _ v)
        simp [liftFun2, eq, ne]; rfl

theorem f_zero_test (x : Quintic) :
    Quintic.Insts.CoreCmpPartialEqQuintic.eq x Quintic.ZERO =
      Result.ok (decide (x.val = Quintic.ZERO.val)) := by
  unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
  have h : x.val.length = Quintic.ZERO.val.length := by rw [x.property, Quintic.ZERO.property]
  rw [ite_eq_left (show x.length = Quintic.ZERO.length from h)]
  exact all_eq_u32 _ _ h

theorem f_zero_iff (x : Quintic) (hx : CanonF x) :
    x.val = Quintic.ZERO.val ↔ absF x = 0 := by
  constructor
  · intro h; rw [show x = Quintic.ZERO from Aeneas.Std.Array.ext _ _ h, quintic_zero_abs]
  intro h
  have l (i : Fin 5) (hi : CanonM31 (limb x i.val)) : limb x i.val = 0#u32 := by
    have e := congrFun ((coordinates x).symm.trans
      ((congrArg Payload.quinticBasis (h.trans quintic_zero_abs.symm)).trans
        (coordinates Quintic.ZERO))) i
    have hz : limb Quintic.ZERO i.val = 0#u32 := by rw [Quintic.ZERO]; fin_cases i <;> rfl
    rw [hz] at e
    apply UScalar.val_eq_imp
    have u := congrArg ZMod.val e
    rw [absM31, absM31, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi] at u
    exact u
  obtain ⟨a, b, c, d, e⟩ := hx
  have h0 : limb x 0 = 0#u32 := l 0 a
  have h1 : limb x 1 = 0#u32 := l 1 b
  have h2 : limb x 2 = 0#u32 := l 2 c
  have h3 : limb x 3 = 0#u32 := l 3 d
  have h4 : limb x 4 = 0#u32 := l 4 e
  rw [← expand_five x, h0, h1, h2, h3, h4, Quintic.ZERO]; rfl

theorem f_ne_zero (x : Quintic) (hx : CanonF x) :
    core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic x Quintic.ZERO =
      Result.ok (decide (absF x ≠ 0)) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    Quintic.Insts.CoreCmpPartialEqQuintic
  dsimp only
  rw [f_zero_test x]
  by_cases h : absF x = 0
  · simp [h, (f_zero_iff x hx).mpr h, Bind.bind]
  · have hne : x.val ≠ Quintic.ZERO.val := mt (f_zero_iff x hx).mp h
    simp [h, hne, Bind.bind]

/-! ### Frobenius tables and `inv_f` / `Quintic.try_inv` -/

open V2.Sound.Certificate in
private theorem rootPowers {K : Type} [Field K] [CharP K p] (x : K) (hx : x ^ 5 = x + 6) :
    x ^ (2 ^ 31 : ℕ) = val x ⟨1479562402, 1051477782, 821439466, 1434984012, 274035591⟩ ∧
    x ^ (2 ^ 32 : ℕ) = val x ⟨1234839538, 1992581654, 1753685157, 802879846, 352792069⟩ ∧
    x ^ (2 ^ 62 : ℕ) = val x ⟨6904711, 143867748, 1735085756, 2059304456, 1083810662⟩ := by
  have h0 := start x
  have h1 := square x hx ⟨0, 0, 1, 0, 0⟩ h0 (by decide)
  have h2 := square x hx ⟨0, 0, 0, 0, 1⟩ h1 (by decide)
  have h3 := square x hx ⟨0, 0, 0, 6, 1⟩ h2 (by decide)
  have h4 := square x hx ⟨0, 216, 108, 18, 1⟩ h3 (by decide)
  have h5 := square x hx ⟨25920, 7560, 47412, 46698, 19441⟩ h4 (by decide)
  have h6 := square x hx ⟨1086793421, 1341721589, 253568908, 778669341, 44778131⟩ h5 (by decide)
  have h7 := square x hx ⟨1847675577, 414018861, 1147570392, 479845564, 1597538627⟩ h6 (by decide)
  have h8 := square x hx ⟨181813996, 1297326116, 2062239826, 148696452, 334701830⟩ h7 (by decide)
  have h9 := square x hx ⟨1139625706, 1440392939, 1698283243, 868193774, 1426094058⟩ h8 (by decide)
  have h10 := square x hx ⟨1543042259, 1660526762, 614873208, 1021809958, 1410174392⟩ h9 (by decide)
  have h11 := square x hx ⟨1687621767, 1551519130, 1225770975, 532419091, 1993304367⟩ h10 (by decide)
  have h12 := square x hx ⟨1885092831, 865871436, 886704937, 46978856, 211109537⟩ h11 (by decide)
  have h13 := square x hx ⟨469008949, 69609913, 1042223014, 1179870664, 1026987590⟩ h12 (by decide)
  have h14 := square x hx ⟨1790715818, 311963307, 618678984, 968147559, 2093727182⟩ h13 (by decide)
  have h15 := square x hx ⟨1651972671, 1038807354, 1848030804, 838667043, 1327217820⟩ h14 (by decide)
  have h16 := square x hx ⟨1935617890, 666941093, 1149745863, 397322665, 587577914⟩ h15 (by decide)
  have h17 := square x hx ⟨589967619, 802098985, 672561328, 484880770, 2109015189⟩ h16 (by decide)
  have h18 := square x hx ⟨381179345, 139242601, 1349059541, 367191906, 1785272857⟩ h17 (by decide)
  have h19 := square x hx ⟨506189394, 538453912, 2146536816, 1625069349, 1336521345⟩ h18 (by decide)
  have h20 := square x hx ⟨1194649621, 1862780511, 1052156133, 1666347275, 1356032791⟩ h19 (by decide)
  have h21 := square x hx ⟨1197726661, 989818077, 82489614, 813953998, 842625272⟩ h20 (by decide)
  have h22 := square x hx ⟨2035326751, 1403993776, 1981544284, 1869894856, 443014056⟩ h21 (by decide)
  have h23 := square x hx ⟨2118444851, 365675962, 86273937, 1871419373, 1942135978⟩ h22 (by decide)
  have h24 := square x hx ⟨1229275350, 259506500, 397120612, 1086012424, 1607586949⟩ h23 (by decide)
  have h25 := square x hx ⟨938356536, 1977896595, 1040866540, 1491733173, 919960810⟩ h24 (by decide)
  have h26 := square x hx ⟨490434662, 358749407, 1238119699, 1281046750, 2144947775⟩ h25 (by decide)
  have h27 := square x hx ⟨1665867237, 614677251, 1053512261, 366972185, 1352372726⟩ h26 (by decide)
  have h28 := square x hx ⟨1220691918, 1179304016, 2073633855, 1871361550, 835111557⟩ h27 (by decide)
  have h29 := square x hx ⟨1358145315, 1398533080, 412984112, 405388748, 1105566469⟩ h28 (by decide)
  have h30 := square x hx ⟨1184821840, 139113174, 1893621854, 980561702, 161895819⟩ h29 (by decide)
  have h31 := square x hx ⟨1479562402, 1051477782, 821439466, 1434984012, 274035591⟩ h30 (by decide)
  have h32 := square x hx ⟨1234839538, 1992581654, 1753685157, 802879846, 352792069⟩ h31 (by decide)
  have h33 := square x hx ⟨637217790, 1930058562, 13137481, 318982408, 1744154310⟩ h32 (by decide)
  have h34 := square x hx ⟨1847519935, 1014543147, 390587670, 1200843512, 1611876522⟩ h33 (by decide)
  have h35 := square x hx ⟨236724339, 619022238, 385561899, 771768657, 1600917959⟩ h34 (by decide)
  have h36 := square x hx ⟨2094329188, 1419484168, 905507436, 309009170, 1988256841⟩ h35 (by decide)
  have h37 := square x hx ⟨266510618, 58629382, 1971052034, 1680917744, 1009376983⟩ h36 (by decide)
  have h38 := square x hx ⟨1472438120, 1651317454, 1791186081, 738126039, 2051928174⟩ h37 (by decide)
  have h39 := square x hx ⟨1514197614, 1121980429, 1991080110, 1831280745, 649424379⟩ h38 (by decide)
  have h40 := square x hx ⟨573693500, 1662104359, 1190702646, 2022722971, 1379948007⟩ h39 (by decide)
  have h41 := square x hx ⟨1907753196, 601989922, 421142171, 1206150148, 1894727116⟩ h40 (by decide)
  have h42 := square x hx ⟨798752265, 1984604759, 1600118570, 532661542, 1387772456⟩ h41 (by decide)
  have h43 := square x hx ⟨1324170729, 74533728, 955408594, 575152812, 468284625⟩ h42 (by decide)
  have h44 := square x hx ⟨1295461084, 1892314383, 607814297, 1286931740, 1937669348⟩ h43 (by decide)
  have h45 := square x hx ⟨696321494, 1422194704, 1963838849, 966144014, 174669974⟩ h44 (by decide)
  have h46 := square x hx ⟨608929334, 2007844105, 980467693, 1055223704, 223278578⟩ h45 (by decide)
  have h47 := square x hx ⟨2004339800, 1776759678, 1815850177, 1665051897, 210586418⟩ h46 (by decide)
  have h48 := square x hx ⟨570581093, 1916078411, 293703100, 1584717182, 1821284002⟩ h47 (by decide)
  have h49 := square x hx ⟨1799417200, 723713102, 1588934521, 359722910, 2101101327⟩ h48 (by decide)
  have h50 := square x hx ⟨371539486, 62294768, 1860889769, 846847542, 2106849632⟩ h49 (by decide)
  have h51 := square x hx ⟨821474070, 2087258735, 808408750, 1520086321, 1320058646⟩ h50 (by decide)
  have h52 := square x hx ⟨348508942, 1832425131, 28827569, 1091936934, 82480646⟩ h51 (by decide)
  have h53 := square x hx ⟨802900304, 21135233, 539979397, 1725690121, 239788291⟩ h52 (by decide)
  have h54 := square x hx ⟨21243391, 368362142, 1122918390, 1502617885, 1076601672⟩ h53 (by decide)
  have h55 := square x hx ⟨632661391, 1705851469, 1708955509, 1698888524, 849495717⟩ h54 (by decide)
  have h56 := square x hx ⟨1471061027, 888956169, 159726875, 962643274, 1231133856⟩ h55 (by decide)
  have h57 := square x hx ⟨20866781, 1929480937, 830419632, 182480862, 298193257⟩ h56 (by decide)
  have h58 := square x hx ⟨2092121249, 1573235675, 578472011, 1153171214, 526169250⟩ h57 (by decide)
  have h59 := square x hx ⟨176867370, 1248797266, 787419509, 317541636, 480345568⟩ h58 (by decide)
  have h60 := square x hx ⟨70551965, 593827865, 561230049, 498851570, 448826780⟩ h59 (by decide)
  have h61 := square x hx ⟨1488400440, 2041756819, 577967769, 2024208286, 1573654735⟩ h60 (by decide)
  have h62 := square x hx ⟨6904711, 143867748, 1735085756, 2059304456, 1083810662⟩ h61 (by decide)
  exact ⟨h31, h32, h62⟩

scoped instance charF : CharP F p :=
  charP_of_injective_algebraMap (algebraMap M F).injective p

private abbrev FrobRow := Array U64 5#usize
private abbrev FrobMat := Array FrobRow 4#usize
private def fcol (m : FrobMat) (i : ℕ) : FrobRow := m.val[i]?.getD (Array.repeat 5#usize 0#u64)
private def fvec (r : FrobRow) : V2.Sound.Certificate.Vec :=
  ⟨(limb r 0).val, (limb r 1).val, (limb r 2).val, (limb r 3).val, (limb r 4).val⟩
private def fsmall (r : FrobRow) : Prop :=
  (limb r 0).val < p ∧ (limb r 1).val < p ∧ (limb r 2).val < p ∧ (limb r 3).val < p ∧ (limb r 4).val < p
private def fgood (m : FrobMat) : Prop :=
  fsmall (fcol m 0) ∧ fsmall (fcol m 1) ∧ fsmall (fcol m 2) ∧ fsmall (fcol m 3)
private def rt : F := AdjoinRoot.root V2.Sound.quintic

private theorem rt_ne : rt ≠ 0 := by
  have eq : rt ^ 5 = rt + 6 := root5
  intro h; rw [h, zero_pow (by decide : 5 ≠ 0), zero_add] at eq
  have hk : (0 : M) = 6 := (algebraMap M F).injective (by rw [map_zero, map_ofNat]; exact eq)
  exact (by decide : (0 : M) ≠ 6) hk

private def PowersOf (m : FrobMat) (n : ℕ) :=
  V2.Sound.Certificate.val rt (fvec (fcol m 0)) = rt ^ n ∧
  V2.Sound.Certificate.val rt (fvec (fcol m 1)) = (rt ^ n) ^ 2 ∧
  V2.Sound.Certificate.val rt (fvec (fcol m 2)) = (rt ^ n) ^ 3 ∧
  V2.Sound.Certificate.val rt (fvec (fcol m 3)) = (rt ^ n) ^ 4

private theorem ftable_cols (m : FrobMat) (n : ℕ)
    (h : V2.Sound.Certificate.val rt (fvec (fcol m 0)) = rt ^ n)
    (h1 : V2.Sound.Certificate.mul (fvec (fcol m 0)) (fvec (fcol m 0)) = fvec (fcol m 1))
    (h2 : V2.Sound.Certificate.mul (fvec (fcol m 1)) (fvec (fcol m 0)) = fvec (fcol m 2))
    (h3 : V2.Sound.Certificate.mul (fvec (fcol m 2)) (fvec (fcol m 0)) = fvec (fcol m 3)) :
    PowersOf m n := by
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [← h1, V2.Sound.Certificate.product rt root5, h, pow_two]
  · rw [← h2, V2.Sound.Certificate.product rt root5, ← h1, V2.Sound.Certificate.product rt root5,
      h, pow_succ _ 2, pow_two]
  · rw [← h3, V2.Sound.Certificate.product rt root5, ← h2, V2.Sound.Certificate.product rt root5,
      ← h1, V2.Sound.Certificate.product rt root5, h, pow_succ _ 3, pow_succ _ 2, pow_two]

private theorem table1 : fgood FROB1 ∧ PowersOf FROB1 p := by
  have ind : V2.Sound.Certificate.val rt V2.Sound.Certificate.indet = rt := by
    simpa only [pow_zero, pow_one] using (V2.Sound.Certificate.start rt).symm
  have c1 : V2.Sound.Certificate.val rt (fvec (fcol FROB1 0)) = rt ^ p := by
    have eq : V2.Sound.Certificate.mul (fvec (fcol FROB1 0)) V2.Sound.Certificate.indet =
        ⟨1479562402, 1051477782, 821439466, 1434984012, 274035591⟩ := by
      unfold FROB1; decide
    apply mul_right_cancel₀ rt_ne
    rw [← pow_succ, show p + 1 = 2 ^ 31 by decide, (rootPowers rt root5).1,
      ← eq, V2.Sound.Certificate.product rt root5, ind]
  refine ⟨by unfold fgood fsmall FROB1; decide, ftable_cols _ _ c1 ?_ ?_ ?_⟩
  all_goals unfold FROB1; decide

private theorem table2 : fgood FROB2 ∧ PowersOf FROB2 (p ^ 2) := by
  have ind : V2.Sound.Certificate.val rt V2.Sound.Certificate.indet = rt := by
    simpa only [pow_zero, pow_one] using (V2.Sound.Certificate.start rt).symm
  have c2 : V2.Sound.Certificate.val rt (fvec (fcol FROB2 0)) = rt ^ (p ^ 2 : ℕ) := by
    have eq : V2.Sound.Certificate.mul (fvec (fcol FROB2 0))
        ⟨1234839538, 1992581654, 1753685157, 802879846, 352792069⟩ =
        V2.Sound.Certificate.mul ⟨6904711, 143867748, 1735085756, 2059304456, 1083810662⟩
          V2.Sound.Certificate.indet := by
      unfold FROB2; decide
    obtain ⟨_, u, v⟩ := rootPowers rt root5
    apply mul_right_cancel₀ (pow_ne_zero (2 ^ 32 : ℕ) rt_ne)
    rw [← pow_add, show p ^ 2 + 2 ^ 32 = 2 ^ 62 + 1 by decide, pow_succ rt (2 ^ 62), u, v,
      ← V2.Sound.Certificate.product rt root5, eq, V2.Sound.Certificate.product rt root5, ind]
  refine ⟨by unfold fgood fsmall FROB2; decide, ftable_cols _ _ c2 ?_ ?_ ?_⟩
  all_goals unfold FROB2; decide

private theorem frob_power (x : Quintic) (m : FrobMat) (k : ℕ)
    (hx : CanonF x) (hm : fgood m) (ht : PowersOf m (p ^ k)) :
    ∃ z, frob_apply x m = Result.ok z ∧ CanonF z ∧ absF z = absF x ^ (p ^ k) := by
  have dot_product : ∀ {a : U32} {b : U64}, CanonM31 a → b.val < p →
      Fits (U64.wrapping_mul (UScalar.cast .U64 a) b) 4611686009837453316 (absM31 a * (b.val : M)) := by
    intro a b ha hb
    have h := canonical_limb_product_bound _ _ ha hb
    rw [Fits, u64_mul_no_wrap _ _ (by rw [U32.cast_U64_val_eq]; omega),
      U32.cast_U64_val_eq, Nat.cast_mul]; exact ⟨h, rfl⟩
  have constant_fit : ∀ {a : U32}, CanonM31 a → Fits (UScalar.cast .U64 a) p (absM31 a) := fun ha =>
    ⟨by rw [U32.cast_U64_val_eq]; exact Nat.le_of_lt ha, by rw [U32.cast_U64_val_eq]; rfl⟩
  have col0 : Array.index_usize m 0#usize = Result.ok (fcol m 0) := by
    simp [Array.index_usize, fcol]
  have col1 : Array.index_usize m 1#usize = Result.ok (fcol m 1) := by
    simp [Array.index_usize, fcol]
  have col2 : Array.index_usize m 2#usize = Result.ok (fcol m 2) := by
    simp [Array.index_usize, fcol]
  have col3 : Array.index_usize m 3#usize = Result.ok (fcol m 3) := by
    simp [Array.index_usize, fcol]
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨⟨a0, a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩, ⟨c0, c1, c2, c3, c4⟩, ⟨d0, d1, d2, d3, d4⟩⟩ := hm
  have s0 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a0) (dot_product x2 b0) (by decide)) (dot_product x3 c0) (by decide)) (dot_product x4 d0) (by decide))
  have s1 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a1) (dot_product x2 b1) (by decide)) (dot_product x3 c1) (by decide)) (dot_product x4 d1) (by decide))
  have s2 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a2) (dot_product x2 b2) (by decide)) (dot_product x3 c2) (by decide)) (dot_product x4 d2) (by decide))
  have s3 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a3) (dot_product x2 b3) (by decide)) (dot_product x3 c3) (by decide)) (dot_product x4 d3) (by decide))
  have s4 := fold_fit (sum_fit (sum_fit (sum_fit (dot_product x1 a4) (dot_product x2 b4) (by decide)) (dot_product x3 c4) (by decide)) (dot_product x4 d4) (by decide))
  obtain ⟨z0, e0, k0, r0⟩ := reduce_fit (sum_fit (constant_fit x0) s0 (by decide)) (by decide)
  obtain ⟨z1, e1, k1, r1⟩ := reduce_fit s1 (by decide)
  obtain ⟨z2, e2, k2, r2⟩ := reduce_fit s2 (by decide)
  obtain ⟨z3, e3, k3, r3⟩ := reduce_fit s3 (by decide)
  obtain ⟨z4, e4, k4, r4⟩ := reduce_fit s4 (by decide)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨k0, k1, k2, k3, k4⟩, ?_⟩
  · simp only [frob_apply, idx0, idx1, idx2, idx3, idx4, col0, col1, col2, col3,
      bind_lift, bind_ok, fold_eq, e0, e1, e2, e3, e4, five]
  · obtain ⟨ha, hb, hd, hf⟩ := ht
    have fixed (u : M) : (algebraMap M F u) ^ (p ^ k) = algebraMap M F u := by
      rw [← map_pow]; have h := FiniteField.pow_card_pow k u; rw [ZMod.card] at h; rw [h]
    rw [abs_five, r0, r1, r2, r3, r4]
    have hmat : eval5 (absM31 (limb x 0) + (absM31 (limb x 1) * ↑(limb (fcol m 0) 0).val +
        absM31 (limb x 2) * ↑(limb (fcol m 1) 0).val + absM31 (limb x 3) * ↑(limb (fcol m 2) 0).val +
        absM31 (limb x 4) * ↑(limb (fcol m 3) 0).val))
      (absM31 (limb x 1) * ↑(limb (fcol m 0) 1).val + absM31 (limb x 2) * ↑(limb (fcol m 1) 1).val +
        absM31 (limb x 3) * ↑(limb (fcol m 2) 1).val + absM31 (limb x 4) * ↑(limb (fcol m 3) 1).val)
      (absM31 (limb x 1) * ↑(limb (fcol m 0) 2).val + absM31 (limb x 2) * ↑(limb (fcol m 1) 2).val +
        absM31 (limb x 3) * ↑(limb (fcol m 2) 2).val + absM31 (limb x 4) * ↑(limb (fcol m 3) 2).val)
      (absM31 (limb x 1) * ↑(limb (fcol m 0) 3).val + absM31 (limb x 2) * ↑(limb (fcol m 1) 3).val +
        absM31 (limb x 3) * ↑(limb (fcol m 2) 3).val + absM31 (limb x 4) * ↑(limb (fcol m 3) 3).val)
      (absM31 (limb x 1) * ↑(limb (fcol m 0) 4).val + absM31 (limb x 2) * ↑(limb (fcol m 1) 4).val +
        absM31 (limb x 3) * ↑(limb (fcol m 2) 4).val + absM31 (limb x 4) * ↑(limb (fcol m 3) 4).val) =
      algebraMap M F (absM31 (limb x 0)) +
        algebraMap M F (absM31 (limb x 1)) * V2.Sound.Certificate.val rt (fvec (fcol m 0)) +
        algebraMap M F (absM31 (limb x 2)) * V2.Sound.Certificate.val rt (fvec (fcol m 1)) +
        algebraMap M F (absM31 (limb x 3)) * V2.Sound.Certificate.val rt (fvec (fcol m 2)) +
        algebraMap M F (absM31 (limb x 4)) * V2.Sound.Certificate.val rt (fvec (fcol m 3)) := by
      simp only [eval5, map_add, map_mul, map_natCast, V2.Sound.Certificate.val, fvec, rt]; ring
    rw [hmat, ha, hb, hd, hf, absF, eval5]
    simp only [add_pow_char_pow, mul_pow, fixed, rt]
    rw [pow_right_comm _ 2, pow_right_comm _ 3, pow_right_comm _ 4]

private def adjoint (x : F) : F :=
  let a := x ^ p * x ^ (p ^ 2 : ℕ)
  a * a ^ (p ^ 2 : ℕ)

private theorem norm_base (x : F) : ∃ a : M, algebraMap M F a = x * adjoint x := by
  have hfix : (x * adjoint x) ^ p = x * adjoint x := by
    have : Finite F := Nat.finite_of_card_ne_zero (by rw [card_f]; exact pow_ne_zero _ prime_p.ne_zero)
    let _ := Fintype.ofFinite F
    have hx : x ^ (p ^ 5 : ℕ) = x := by
      rw [← card_f, Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
    have ha : adjoint x = x ^ p * x ^ (p ^ 2 : ℕ) * (x ^ (p ^ 3 : ℕ) * x ^ (p ^ 4 : ℕ)) := by
      unfold adjoint; dsimp only
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ' p 2, ← pow_add p 2 2]
    rw [ha, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_succ, ← pow_succ, ← pow_succ, ← pow_two p, hx]; ring
  have h := (Subfield.mem_bot_iff_pow_eq_self F p).mpr hfix
  obtain ⟨k, e⟩ := (mem_bot_iff_intCast p F).mp h
  exact ⟨k, by rw [map_intCast, e]⟩

private theorem constant_coord (a b c d e : M) :
    Payload.quinticBasis (eval5 a b c d e) 0 = a := by
  let v : Fin 5 → M := ![a, b, c, d, e]
  have h : Payload.quinticBasis.symm v = eval5 a b c d e := basis5 v
  rw [← h, Equiv.apply_symm_apply]; rfl

theorem f_try_inv (x : Quintic) (hx : CanonF x) :
    ∃ r, Quintic.try_inv x = Result.ok r ∧
      r.map absF = (if absF x = 0 then none else some (absF x)⁻¹) ∧
      ∀ z, r = some z → CanonF z := by
  unfold Quintic.try_inv
  by_cases h : absF x = 0
  · refine ⟨none, ?_, by simp [h], by simp⟩
    simp only [inv_f, f_zero_test, (f_zero_iff x hx).mpr h, decide_true, bind_ok, ↓reduceIte]
  obtain ⟨u, eu, cu, ru⟩ := frob_power x FROB1 1 hx table1.1 (by rw [pow_one]; exact table1.2)
  obtain ⟨v, ev, cv, rv⟩ := frob_power x FROB2 2 hx table2.1 table2.2
  obtain ⟨a, ea, ca, ra⟩ := f_mul u v cu cv
  obtain ⟨b, eb, cb, rb⟩ := frob_power a FROB2 2 ca table2.1 table2.2
  obtain ⟨y, ey, cy, ry⟩ := f_mul a b ca cb
  have adj : absF y = adjoint (absF x) := by rw [ry, rb, ra, ru, rv, pow_one]; rfl
  have ⟨x0, x1, x2, x3, x4⟩ := hx
  have ⟨y0, y1, y2, y3, y4⟩ := cy
  have nu := fold_fit (product_fit x0 y0)
  have nv := fold_fit (sum_fit (sum_fit (sum_fit (product_fit x1 y4) (product_fit x2 y3) (by decide))
    (product_fit x3 y2) (by decide)) (product_fit x4 y1) (by decide))
  obtain ⟨n, en, cn, rn⟩ := reduce_fit (sum_fit nu (six_fit nv) (by decide)) (by decide)
  obtain ⟨base_a, hbase⟩ := norm_base (absF x)
  have rn' : algebraMap M F (absM31 n) = absF x * adjoint (absF x) := by
    rw [← hbase]; congr 1
    have hbc : Payload.quinticBasis (algebraMap M F base_a) 0 = base_a := by
      simpa only [eval5, map_zero, zero_mul, add_zero] using constant_coord base_a 0 0 0 0
    rw [rn, ← hbc, hbase, ← adj, absF, absF, ← eval5_mul, constant_coord]
  obtain ⟨m, em, cm, rm⟩ := m31_inverse n cn
  obtain ⟨z, ez, cz, rz⟩ := f_mul_m31 y m cy cm
  refine ⟨some z, ?_, ?_, by simpa using cz⟩
  · have ne := mt (f_zero_iff x hx).mp h
    simp only [wide] at en
    simp only [inv_f, f_zero_test, ne, decide_false, Bool.false_eq_true, ↓reduceIte,
      bind_ok, bind_lift, eu, ev, ea, eb, ey, idx0, idx1, idx2, idx3, idx4, fold_eq, en, em, ez]
  · rw [ite_eq_right h, Option.map_some, rz, rm, map_inv₀, rn', adj, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel₀ (show adjoint (absF x) ≠ 0 by
        unfold adjoint
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h))
          (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h)))), one_mul]


/-! ### Bridge to `V2Model.Faerie.canonical` and `V2Model.Faerie.decode` -/

theorem canonF_iff_canonical (x : Quintic) :
    CanonF x ↔ V2Model.Faerie.canonical x := by
  have h5 := expand_five x
  constructor
  · intro ⟨h0, h1, h2, h3, h4⟩ u hu
    rw [← h5] at hu
    simp only [five, Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro hc
    have hmem : ∀ i < 5, limb x i ∈ x.val := fun i hi => by
      have hlen : i < x.val.length := by rw [x.property]; exact hi
      unfold limb
      rw [List.getElem?_eq_getElem hlen, Option.getD_some]
      exact List.getElem_mem hlen
    exact ⟨hc _ (hmem 0 (by decide)), hc _ (hmem 1 (by decide)), hc _ (hmem 2 (by decide)),
      hc _ (hmem 3 (by decide)), hc _ (hmem 4 (by decide))⟩

theorem absF_eq_decode (x : Quintic) :
    absF x = V2Model.Faerie.decode x := rfl


#print axioms f_from_m31
#print axioms f_add
#print axioms f_sub
#print axioms f_mul_m31
#print axioms f_mul
#print axioms f_ne_zero
#print axioms f_try_inv
#print axioms canonF_iff_canonical
#print axioms absF_eq_decode
end
end V2Model.Model5.FGArith
