import MerkleTreeRefine
import Priv3.Priv.P11.Leaves

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_core.field
open AspisV2Prover.speed_kernels.m31_simd
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 2048

/-! ## Circle Group Order, `f^[d]` Symmetries & `M31x4` SIMD (`CircleOrderAndSimd`)

Proves:
1. Exact 8-bit bit-reversal specification (`U8ReverseBitsExactSpec`) and bit-reversal block-addition
   identities (`domain_rev21_block_add`, `bitRev32_shr11_rev21`, `domain_rev_add_two_pow_shift`).
2. Circle generator order via a 30-step linear squaring chain: `power (2^30) = (-1, 0)` and
   `power (2^31) = (1, 0)`, yielding the exact circle-FFT twiddle negation and invariance identities
   (`sqMap_iter_fibreX0_flip_self`, `sqMap_iter_fibreX0_invariant`, `sqMap_iter_fibreX0_div_pow`).
3. Refinements of `speed_kernels.m31_simd.M31x4` (`zero`, `from_array`, `add`, `sub`, `mul_scalar`,
   `store_le_16`, `store_le_8`) and `speed_kernels.phi_inverse_m31x4` to `Online.valueAt` and
   `Online.octet`.
-/

/-! ### 1. Exact 8-bit bit-reversal extern & bit-reversal arithmetic -/

def bitRev8 (x : ℕ) : ℕ := V2.ZK3.Honest.Trial.Domain.rev 8 x

theorem bitRev8_lt (x : ℕ) : bitRev8 x < 256 := domain_rev_lt 8 x

/-- Exact specification of `core::num::u8::reverse_bits` (`FunsExternal.lean:117`). -/
def U8ReverseBitsExactSpec : Prop :=
  ∀ x : U8, core.num.U8.reverse_bits x =
    Result.ok (UScalar.ofNatCore (ty := .U8) (bitRev8 x.val) (bitRev8_lt x.val))

theorem domain_rev_zero (n : ℕ) : V2.ZK3.Honest.Trial.Domain.rev n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [V2.ZK3.Honest.Trial.Domain.rev, ih]

theorem domain_rev_mul_two (n u : ℕ) :
    V2.ZK3.Honest.Trial.Domain.rev (n + 1) (2 * u) = V2.ZK3.Honest.Trial.Domain.rev n u := by
  rw [V2.ZK3.Honest.Trial.Domain.rev]
  simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]

theorem domain_rev_mul_two_add_one (n u : ℕ) :
    V2.ZK3.Honest.Trial.Domain.rev (n + 1) (2 * u + 1) =
      2 ^ n + V2.ZK3.Honest.Trial.Domain.rev n u := by
  rw [V2.ZK3.Honest.Trial.Domain.rev]
  have hmod : (2 * u + 1) % 2 = 1 := by omega
  have hdiv : (2 * u + 1) / 2 = u := by omega
  rw [hmod, hdiv, one_mul]

theorem domain_rev_small (n m u : ℕ) (hu : u < 2 ^ n) :
    V2.ZK3.Honest.Trial.Domain.rev (n + m) u =
      V2.ZK3.Honest.Trial.Domain.rev n u * 2 ^ m := by
  rw [V2.ZK3.Honest.Trial.Domain.revAdd n m u, Nat.div_eq_of_lt hu, domain_rev_zero, add_zero]

private theorem domain_rev_mul_pow (k m q : ℕ) :
    V2.ZK3.Honest.Trial.Domain.rev (k + m) (2 ^ k * q) =
      V2.ZK3.Honest.Trial.Domain.rev m q := by
  rw [V2.ZK3.Honest.Trial.Domain.revAdd k m (2 ^ k * q),
      ← V2.ZK3.Honest.Trial.Domain.revMod k (2 ^ k * q), Nat.mul_mod_right, domain_rev_zero,
      zero_mul, zero_add, Nat.mul_div_right _ (Nat.two_pow_pos k)]

theorem domain_rev21_block_add (b start lo : ℕ) (hb : b ≤ 11)
    (hdvd : 2 ^ b ∣ start) (hlo : lo < 2 ^ b) :
    V2.ZK3.Honest.Trial.Domain.rev 21 (start + lo) =
      V2.ZK3.Honest.Trial.Domain.rev 11 lo * 1024 +
        V2.ZK3.Honest.Trial.Domain.rev 21 start := by
  obtain ⟨q, rfl⟩ := hdvd
  set m := 21 - b
  set m11 := 11 - b
  have hm : b + m = 21 := by omega
  have hm11 : b + m11 = 11 := by omega
  have hdiv : (2 ^ b * q + lo) / 2 ^ b = q := by
    rw [Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hlo, add_zero]
  have hmod : (2 ^ b * q + lo) % 2 ^ b = lo := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
  have hrev_start : V2.ZK3.Honest.Trial.Domain.rev 21 (2 ^ b * q) =
      V2.ZK3.Honest.Trial.Domain.rev m q := by
    rw [← hm]; exact domain_rev_mul_pow b m q
  have hrev_lo : V2.ZK3.Honest.Trial.Domain.rev 11 lo * 1024 =
      V2.ZK3.Honest.Trial.Domain.rev b lo * 2 ^ m := by
    rw [← hm11, domain_rev_small b m11 lo hlo, mul_assoc]
    apply congrArg (V2.ZK3.Honest.Trial.Domain.rev b lo * ·)
    have h1024 : (1024 : ℕ) = 2 ^ 10 := by norm_num
    rw [h1024, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hrev_sum : V2.ZK3.Honest.Trial.Domain.rev 21 (2 ^ b * q + lo) =
      V2.ZK3.Honest.Trial.Domain.rev b lo * 2 ^ m + V2.ZK3.Honest.Trial.Domain.rev m q := by
    rw [← hm, V2.ZK3.Honest.Trial.Domain.revAdd b m (2 ^ b * q + lo),
        ← V2.ZK3.Honest.Trial.Domain.revMod b (2 ^ b * q + lo), hmod, hdiv]
  rw [hrev_sum, hrev_start, hrev_lo]

theorem bitRev32_shr11_rev21 (x : ℕ) (hx : x < 2 ^ 21) :
    bitRev32 x / 2 ^ 11 = V2.ZK3.Honest.Trial.Domain.rev 21 x := by
  unfold bitRev32
  rw [show (32 : ℕ) = 21 + 11 from rfl, domain_rev_small 21 11 x hx,
      Nat.mul_div_cancel _ (Nat.two_pow_pos 11)]

theorem domain_rev_add_two_pow_shift (d j : ℕ) (hd : d < 21) :
    V2.ZK3.Honest.Trial.Domain.rev 21 (2 ^ d * (2 * j + 1)) =
      2 ^ (20 - d) + V2.ZK3.Honest.Trial.Domain.rev 21 (2 ^ d * (2 * j)) := by
  set m := 20 - d
  have hm : d + (m + 1) = 21 := by omega
  rw [← hm, domain_rev_mul_pow d (m + 1) (2 * j + 1), domain_rev_mul_pow d (m + 1) (2 * j),
      domain_rev_mul_two_add_one, domain_rev_mul_two]

/-! ### 2. Circle group order (30-step linear squaring chain) and `f^[d]` identities -/

/-- Circle squaring map `x ↦ 2 * x^2 - 1` on `M`. -/
def sqMap (x : M) : M := 2 * x ^ 2 - 1

/-- Base-line `x`-coordinate at fibre `u`: `sqMap (factored u).1`. -/
def fibreX0 (u : ℕ) : M := sqMap (V2.ZK3.Honest.Trial.Domain.factored u).1

private def ptSqN (p : V2.ZK3.Honest.Trial.Domain.Point) : ℕ → V2.ZK3.Honest.Trial.Domain.Point
  | 0 => p
  | n + 1 => let q := ptSqN p n; V2.ZK3.Honest.Trial.Domain.mul q q

private theorem ptSqN_eq_power (n : ℕ) :
    ptSqN V2.ZK3.Honest.Trial.Domain.g n = V2.ZK3.Honest.Trial.Domain.power (2 ^ n) := by
  induction n with
  | zero =>
    simp [ptSqN, V2.ZK3.Honest.Trial.Domain.power, V2.ZK3.Honest.Trial.Domain.mul]
  | succ n ih =>
    rw [ptSqN, ih, pow_succ, mul_two, V2.ZK3.Honest.Trial.Domain.powerAdd]

theorem power_two_pow_30 :
    V2.ZK3.Honest.Trial.Domain.power (2 ^ 30) = (-1, 0) := by
  rw [← ptSqN_eq_power 30]
  let g := V2.ZK3.Honest.Trial.Domain.g
  have h0 : ptSqN g 0 = (2, 1268011823) := rfl
  have h1 : ptSqN g 1 = (7, 777079998) := by rw [ptSqN, h0]; decide
  have h2 : ptSqN g 2 = (97, 141701737) := by rw [ptSqN, h1]; decide
  have h3 : ptSqN g 3 = (18817, 1720333214) := by rw [ptSqN, h2]; decide
  have h4 : ptSqN g 4 = (708158977, 683185920) := by rw [ptSqN, h3]; decide
  have h5 : ptSqN g 5 = (334835419, 1444967316) := by rw [ptSqN, h4]; decide
  have h6 : ptSqN g 6 = (2042371533, 1362265296) := by rw [ptSqN, h5]; decide
  have h7 : ptSqN g 7 = (212706801, 1223819887) := by rw [ptSqN, h6]; decide
  have h8 : ptSqN g 8 = (421007138, 256177860) := by rw [ptSqN, h7]; decide
  have h9 : ptSqN g 9 = (6346213, 905523693) := by rw [ptSqN, h8]; decide
  have h10 : ptSqN g 10 = (1022251061, 788094511) := by rw [ptSqN, h9]; decide
  have h11 : ptSqN g 11 = (1633461177, 574296567) := by rw [ptSqN, h10]; decide
  have h12 : ptSqN g 12 = (595037635, 2111542451) := by rw [ptSqN, h11]; decide
  have h13 : ptSqN g 13 = (1799120754, 343598868) := by rw [ptSqN, h12]; decide
  have h14 : ptSqN g 14 = (438833264, 1327019128) := by rw [ptSqN, h13]; decide
  have h15 : ptSqN g 15 = (1389168750, 838891026) := by rw [ptSqN, h14]; decide
  have h16 : ptSqN g 16 = (1543902459, 1632329423) := by rw [ptSqN, h15]; decide
  have h17 : ptSqN g 17 = (1330239767, 1446369578) := by rw [ptSqN, h16]; decide
  have h18 : ptSqN g 18 = (1420207432, 2023238517) := by rw [ptSqN, h17]; decide
  have h19 : ptSqN g 19 = (2015554631, 1088093947) := by rw [ptSqN, h18]; decide
  have h20 : ptSqN g 20 = (996212859, 1140996376) := by rw [ptSqN, h19]; decide
  have h21 : ptSqN g 21 = (1434706457, 1835793811) := by rw [ptSqN, h20]; decide
  have h22 : ptSqN g 22 = (13610297, 1064696601) := by rw [ptSqN, h21]; decide
  have h23 : ptSqN g 23 = (785043271, 1260750973) := by rw [ptSqN, h22]; decide
  have h24 : ptSqN g 24 = (838195206, 1774253895) := by rw [ptSqN, h23]; decide
  have h25 : ptSqN g 25 = (579625837, 1690787918) := by rw [ptSqN, h24]; decide
  have h26 : ptSqN g 26 = (1179735656, 1241207368) := by rw [ptSqN, h25]; decide
  have h27 : ptSqN g 27 = (590768354, 978592373) := by rw [ptSqN, h26]; decide
  have h28 : ptSqN g 28 = (32768, 2147450879) := by rw [ptSqN, h27]; decide
  have h29 : ptSqN g 29 = (0, 2147483646) := by rw [ptSqN, h28]; decide
  have h30 : ptSqN g 30 = (2147483646, 0) := by rw [ptSqN, h29]; decide
  rw [h30]; decide

theorem power_two_pow_31 :
    V2.ZK3.Honest.Trial.Domain.power (2 ^ 31) = (1, 0) := by
  rw [show (31 : ℕ) = 30 + 1 from rfl, pow_succ, mul_two,
      V2.ZK3.Honest.Trial.Domain.powerAdd, power_two_pow_30]
  simp [V2.ZK3.Honest.Trial.Domain.mul]

theorem power_add_two_pow_30 (e : ℕ) :
    V2.ZK3.Honest.Trial.Domain.power (e + 2 ^ 30) =
      (-(V2.ZK3.Honest.Trial.Domain.power e).1, -(V2.ZK3.Honest.Trial.Domain.power e).2) := by
  rw [V2.ZK3.Honest.Trial.Domain.powerAdd, power_two_pow_30]
  simp [V2.ZK3.Honest.Trial.Domain.mul]

theorem power_add_two_pow_31 (e : ℕ) :
    V2.ZK3.Honest.Trial.Domain.power (e + 2 ^ 31) = V2.ZK3.Honest.Trial.Domain.power e := by
  rw [V2.ZK3.Honest.Trial.Domain.powerAdd, power_two_pow_31]
  simp [V2.ZK3.Honest.Trial.Domain.mul]

theorem power_add_mul_two_pow_31 (e k : ℕ) :
    V2.ZK3.Honest.Trial.Domain.power (e + k * 2 ^ 31) = V2.ZK3.Honest.Trial.Domain.power e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, power_add_two_pow_31, ih]

theorem sqMap_power_fst (e : ℕ) :
    sqMap (V2.ZK3.Honest.Trial.Domain.power e).1 =
      (V2.ZK3.Honest.Trial.Domain.power (2 * e)).1 := by
  rw [sqMap, two_mul e, V2.ZK3.Honest.Trial.Domain.powerAdd]
  simp only [V2.ZK3.Honest.Trial.Domain.mul]
  have h := V2.ZK3.Honest.Trial.Domain.onCircle e
  unfold V2.ZK3.Honest.Trial.Domain.unit at h
  linear_combination h

theorem sqMap_iter_power_fst (d e : ℕ) :
    sqMap^[d] (V2.ZK3.Honest.Trial.Domain.power e).1 =
      (V2.ZK3.Honest.Trial.Domain.power (2 ^ d * e)).1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, sqMap_power_fst, pow_succ', mul_assoc]

theorem fibreX0_eq_power (u : ℕ) :
    fibreX0 u =
      (V2.ZK3.Honest.Trial.Domain.power (256 + 1024 * V2.ZK3.Honest.Trial.Domain.rev 21 u)).1 := by
  rw [fibreX0, V2.ZK3.Honest.Trial.Domain.tables, V2.ZK3.Honest.Trial.Domain.direct, sqMap_power_fst]
  apply congrArg (fun e => (V2.ZK3.Honest.Trial.Domain.power e).1); ring

theorem sqMap_iter_fibreX0 (d u : ℕ) :
    sqMap^[d] (fibreX0 u) =
      (V2.ZK3.Honest.Trial.Domain.power
        (2 ^ d * (256 + 1024 * V2.ZK3.Honest.Trial.Domain.rev 21 u))).1 := by
  rw [fibreX0_eq_power, sqMap_iter_power_fst]

theorem sqMap_iter_fibreX0_flip_self (d j : ℕ) (hd : d < 8) :
    sqMap^[d] (fibreX0 (2 ^ d * (2 * j + 1))) =
      -(sqMap^[d] (fibreX0 (2 ^ d * (2 * j)))) := by
  rw [sqMap_iter_fibreX0, sqMap_iter_fibreX0, domain_rev_add_two_pow_shift d j (by omega)]
  have h30 : 2 ^ d * (1024 * 2 ^ (20 - d)) = 2 ^ 30 := by
    have h10 : (1024 : ℕ) = 2 ^ 10 := by norm_num
    rw [h10, ← pow_add, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hexp :
      2 ^ d * (256 + 1024 * (2 ^ (20 - d) + V2.ZK3.Honest.Trial.Domain.rev 21 (2 ^ d * (2 * j)))) =
      2 ^ d * (256 + 1024 * V2.ZK3.Honest.Trial.Domain.rev 21 (2 ^ d * (2 * j))) + 2 ^ 30 := by
    rw [← h30]; ring
  rw [hexp, power_add_two_pow_30]

theorem sqMap_iter_fibreX0_invariant (d k j : ℕ) (hd : d < k) (hk : k < 8) :
    sqMap^[k] (fibreX0 (2 ^ d * (2 * j + 1))) =
      sqMap^[k] (fibreX0 (2 ^ d * (2 * j))) := by
  rw [sqMap_iter_fibreX0, sqMap_iter_fibreX0, domain_rev_add_two_pow_shift d j (by omega)]
  have h31 : 2 ^ k * (1024 * 2 ^ (20 - d)) = 2 ^ (k - d - 1) * 2 ^ 31 := by
    have h10 : (1024 : ℕ) = 2 ^ 10 := by norm_num
    rw [h10, ← pow_add, ← pow_add, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hexp :
      2 ^ k * (256 + 1024 * (2 ^ (20 - d) + V2.ZK3.Honest.Trial.Domain.rev 21 (2 ^ d * (2 * j)))) =
      2 ^ k * (256 + 1024 * V2.ZK3.Honest.Trial.Domain.rev 21 (2 ^ d * (2 * j))) +
        2 ^ (k - d - 1) * 2 ^ 31 := by
    rw [← h31]; ring
  rw [hexp, power_add_mul_two_pow_31]

theorem sqMap_iter_fibreX0_div_pow (k u : ℕ) (hk : k < 8) :
    sqMap^[k] (fibreX0 u) = sqMap^[k] (fibreX0 (2 ^ k * (u / 2 ^ k))) := by
  rw [sqMap_iter_fibreX0, sqMap_iter_fibreX0]
  set m := 21 - k
  have hm : k + m = 21 := by omega
  have hrev1 : V2.ZK3.Honest.Trial.Domain.rev 21 u =
      V2.ZK3.Honest.Trial.Domain.rev k u * 2 ^ m +
        V2.ZK3.Honest.Trial.Domain.rev m (u / 2 ^ k) := by
    rw [← hm]; exact V2.ZK3.Honest.Trial.Domain.revAdd k m u
  have hrev2 : V2.ZK3.Honest.Trial.Domain.rev 21 (2 ^ k * (u / 2 ^ k)) =
      V2.ZK3.Honest.Trial.Domain.rev m (u / 2 ^ k) := by
    rw [← hm]; exact domain_rev_mul_pow k m (u / 2 ^ k)
  rw [hrev1, hrev2]
  have h31 : 2 ^ k * (1024 * 2 ^ m) = 2 ^ 31 := by
    have h10 : (1024 : ℕ) = 2 ^ 10 := by norm_num
    rw [h10, ← pow_add, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hexp :
      2 ^ k * (256 + 1024 * (V2.ZK3.Honest.Trial.Domain.rev k u * 2 ^ m +
        V2.ZK3.Honest.Trial.Domain.rev m (u / 2 ^ k))) =
      2 ^ k * (256 + 1024 * V2.ZK3.Honest.Trial.Domain.rev m (u / 2 ^ k)) +
        V2.ZK3.Honest.Trial.Domain.rev k u * 2 ^ 31 := by
    rw [← h31]; ring
  rw [hexp, power_add_mul_two_pow_31]

/-! ### 3. `M31x4` SIMD refinements and `phi_inverse_m31x4` -/

/-- Canonical 4-lane `M31x4` vector: every lane is `< p`. -/
def CanonM31x4 (v : M31x4) : Prop :=
  ∀ j : Fin 4, CanonM31 (v.val[j.val]'(by rw [v.property]; exact j.isLt))

/-- Field abstraction of lane `j` of an `M31x4`. -/
def absM31x4 (v : M31x4) (j : Fin 4) : M :=
  absM31 (v.val[j.val]'(by rw [v.property]; exact j.isLt))

private theorem p_m31_val : speed_kernels.P_M31.val = p := by
  unfold speed_kernels.P_M31 p; decide

private theorem u32_size_val : UScalar.size .U32 = 2 ^ 32 := by
  rw [UScalar.size_def]; rfl

theorem m31x4_zero_refines :
    ∃ z : M31x4, M31x4.zero = Result.ok z ∧ CanonM31x4 z ∧ ∀ j, absM31x4 z j = 0 := by
  refine ⟨Array.repeat 4#usize 0#u32, rfl, ?_, ?_⟩
  · intro j; fin_cases j <;> (unfold CanonM31 p; decide)
  · intro j; fin_cases j <;> rfl

theorem m31x4_from_array_refines (a : Array U32 4#usize)
    (ha : ∀ j : Fin 4, CanonM31 (a.val[j.val]'(by rw [a.property]; exact j.isLt))) :
    M31x4.from_array a = Result.ok a ∧ CanonM31x4 a ∧
      ∀ j : Fin 4, absM31x4 a j = absM31 (a.val[j.val]'(by rw [a.property]; exact j.isLt)) :=
  ⟨rfl, ha, fun _ => rfl⟩

private theorem u32_min_val (a b : U32) :
    (core.cmp.impls.OrdU32.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdU32.min
  by_cases h : b < a
  · have hlt : b.val < a.val := h
    rw [ite_eq_left h, min_eq_right (le_of_lt hlt)]
  · have hge : a.val ≤ b.val := by
      have : ¬ b.val < a.val := h; omega
    rw [ite_eq_right h, min_eq_left hge]

private theorem m31_simd_add_lane (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    let s := core.num.U32.wrapping_add a b
    let d := core.num.U32.wrapping_sub s speed_kernels.P_M31
    let r := core.cmp.impls.OrdU32.min s d
    CanonM31 r ∧ absM31 r = absM31 a + absM31 b := by
  dsimp only
  have hp : p = 2147483647 := rfl
  have ha' : a.val < p := ha
  have hb' : b.val < p := hb
  have hpv : speed_kernels.P_M31.val = p := p_m31_val
  have hs_val : (core.num.U32.wrapping_add a b).val = a.val + b.val := by
    change (U32.wrapping_add a b).val = _
    rw [U32.wrapping_add_val_eq, u32_size_val]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hlt : a.val + b.val < p
  · have hd_val : (core.num.U32.wrapping_sub (core.num.U32.wrapping_add a b) speed_kernels.P_M31).val =
        a.val + b.val + 2 ^ 32 - p := by
      change (U32.wrapping_sub (core.num.U32.wrapping_add a b) speed_kernels.P_M31).val = _
      rw [U32.wrapping_sub_val_eq, u32_size_val, hs_val, hpv]
      have : a.val + b.val + (2 ^ 32 - p) = a.val + b.val + 2 ^ 32 - p := by omega
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hmin : (core.cmp.impls.OrdU32.min (core.num.U32.wrapping_add a b)
        (core.num.U32.wrapping_sub (core.num.U32.wrapping_add a b) speed_kernels.P_M31)).val =
        a.val + b.val := by
      rw [u32_min_val, hs_val, hd_val]; omega
    refine ⟨by unfold CanonM31; rw [hmin]; exact hlt, ?_⟩
    unfold absM31; rw [hmin, Nat.cast_add]
  · have hd_val : (core.num.U32.wrapping_sub (core.num.U32.wrapping_add a b) speed_kernels.P_M31).val =
        a.val + b.val - p := by
      change (U32.wrapping_sub (core.num.U32.wrapping_add a b) speed_kernels.P_M31).val = _
      rw [u32_sub_no_wrap _ _ (by rw [hs_val, hpv]; omega), hs_val, hpv]
    have hmin : (core.cmp.impls.OrdU32.min (core.num.U32.wrapping_add a b)
        (core.num.U32.wrapping_sub (core.num.U32.wrapping_add a b) speed_kernels.P_M31)).val =
        a.val + b.val - p := by
      rw [u32_min_val, hs_val, hd_val]; omega
    refine ⟨by unfold CanonM31; rw [hmin]; omega, ?_⟩
    unfold absM31; rw [hmin, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, sub_zero]

private theorem m31_simd_sub_lane (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    let d := core.num.U32.wrapping_sub a b
    let s := core.num.U32.wrapping_add d speed_kernels.P_M31
    let r := core.cmp.impls.OrdU32.min d s
    CanonM31 r ∧ absM31 r = absM31 a - absM31 b := by
  dsimp only
  have hp : p = 2147483647 := rfl
  have ha' : a.val < p := ha
  have hb' : b.val < p := hb
  have hpv : speed_kernels.P_M31.val = p := p_m31_val
  by_cases hge : b.val ≤ a.val
  · have hd_val : (core.num.U32.wrapping_sub a b).val = a.val - b.val := by
      change (U32.wrapping_sub a b).val = _; exact u32_sub_no_wrap a b hge
    have hs_val : (core.num.U32.wrapping_add (core.num.U32.wrapping_sub a b) speed_kernels.P_M31).val =
        a.val - b.val + p := by
      change (U32.wrapping_add (core.num.U32.wrapping_sub a b) speed_kernels.P_M31).val = _
      rw [U32.wrapping_add_val_eq, u32_size_val, hd_val, hpv]
      exact Nat.mod_eq_of_lt (by omega)
    have hmin : (core.cmp.impls.OrdU32.min (core.num.U32.wrapping_sub a b)
        (core.num.U32.wrapping_add (core.num.U32.wrapping_sub a b) speed_kernels.P_M31)).val =
        a.val - b.val := by
      rw [u32_min_val, hd_val, hs_val]; omega
    refine ⟨by unfold CanonM31; rw [hmin]; omega, ?_⟩
    unfold absM31; rw [hmin, Nat.cast_sub hge]
  · have hd_val : (core.num.U32.wrapping_sub a b).val = a.val + 2 ^ 32 - b.val := by
      change (U32.wrapping_sub a b).val = _
      rw [U32.wrapping_sub_val_eq, u32_size_val]
      have : a.val + (2 ^ 32 - b.val) = a.val + 2 ^ 32 - b.val := by omega
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hs_val : (core.num.U32.wrapping_add (core.num.U32.wrapping_sub a b) speed_kernels.P_M31).val =
        a.val + p - b.val := by
      change (U32.wrapping_add (core.num.U32.wrapping_sub a b) speed_kernels.P_M31).val = _
      rw [U32.wrapping_add_val_eq, u32_size_val, hd_val, hpv]
      have he : a.val + 2 ^ 32 - b.val + p = (a.val + p - b.val) + 2 ^ 32 := by omega
      rw [he, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have hmin : (core.cmp.impls.OrdU32.min (core.num.U32.wrapping_sub a b)
        (core.num.U32.wrapping_add (core.num.U32.wrapping_sub a b) speed_kernels.P_M31)).val =
        a.val + p - b.val := by
      rw [u32_min_val, hd_val, hs_val]; omega
    refine ⟨by unfold CanonM31; rw [hmin]; omega, ?_⟩
    unfold absM31
    rw [hmin, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem m31_simd_mul_lane (a s : U32) (ha : CanonM31 a) (hs : CanonM31 s) :
    let prod := U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 s)
    let sum := UScalar.cast .U32 (U64.wrapping_add
      (prod &&& UScalar.cast .U64 speed_kernels.P_M31) (U64.wrapping_shr prod 31#u32))
    let r := core.cmp.impls.OrdU32.min sum (core.num.U32.wrapping_sub sum speed_kernels.P_M31)
    CanonM31 r ∧ absM31 r = absM31 a * absM31 s := by
  dsimp only
  have hp : p = 2147483647 := rfl
  have ha' : a.val < p := ha
  have hs' : s.val < p := hs
  have hpv : speed_kernels.P_M31.val = p := p_m31_val
  have hp64 : UScalar.cast .U64 speed_kernels.P_M31 = 2147483647#u64 := by
    unfold speed_kernels.P_M31; decide
  have ha64 : (UScalar.cast .U64 a).val = a.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change a.val < 2 ^ 64; omega)
  have hs64 : (UScalar.cast .U64 s).val = s.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change s.val < 2 ^ 64; omega)
  let prod := U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 s)
  have hprod_lt : (UScalar.cast .U64 a).val * (UScalar.cast .U64 s).val < 2 ^ 64 := by
    rw [ha64, hs64]
    calc a.val * s.val < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' (by omega) (by omega)
      _ < 2 ^ 64 := by norm_num
  have hprod_val : prod.val = a.val * s.val := by
    rw [u64_mul_no_wrap _ _ hprod_lt, ha64, hs64]
  have hprod_ub : prod.val < p * p := by
    rw [hprod_val]; exact Nat.mul_lt_mul'' ha' hs'
  have hlo : (prod &&& UScalar.cast .U64 speed_kernels.P_M31).val = prod.val % 2 ^ 31 := by
    rw [hp64]; exact u64_and_mask_p prod
  have hhi : (U64.wrapping_shr prod 31#u32).val = prod.val / 2 ^ 31 := u64_shr_31 prod
  have hhi_lt : prod.val / 2 ^ 31 < p := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 31)]
    have hle : p * p ≤ p * 2 ^ 31 := Nat.mul_le_mul_left p (by omega)
    exact lt_of_lt_of_le hprod_ub hle
  have hadd64 : (U64.wrapping_add (prod &&& UScalar.cast .U64 speed_kernels.P_M31)
      (U64.wrapping_shr prod 31#u32)).val = prod.val % 2 ^ 31 + prod.val / 2 ^ 31 := by
    rw [u64_add_no_wrap _ _ (by rw [hlo, hhi]; omega), hlo, hhi]
  let sum := UScalar.cast .U32 (U64.wrapping_add
    (prod &&& UScalar.cast .U64 speed_kernels.P_M31) (U64.wrapping_shr prod 31#u32))
  have hsum_val : sum.val = prod.val % 2 ^ 31 + prod.val / 2 ^ 31 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      change _ < 2 ^ 32; rw [hadd64]; omega), hadd64]
  have hsum_lt2p : sum.val < 2 * p := by rw [hsum_val]; omega
  have h2pow31 : ((2 ^ 31 : ℕ) : M) = 1 := by decide
  have hsum_mod : (sum.val : M) = absM31 a * absM31 s := by
    have hdiv := Nat.div_add_mod prod.val (2 ^ 31)
    have hcast : ((2 ^ 31 * (prod.val / 2 ^ 31) + prod.val % 2 ^ 31 : ℕ) : M) = (prod.val : M) := by
      rw [hdiv]
    rw [hsum_val, Nat.cast_add, add_comm]
    have h1 : ((prod.val / 2 ^ 31 : ℕ) : M) + ((prod.val % 2 ^ 31 : ℕ) : M) = (prod.val : M) := by
      rw [Nat.cast_add, Nat.cast_mul, h2pow31, one_mul] at hcast
      exact hcast
    rw [h1, hprod_val, Nat.cast_mul]; rfl
  by_cases hlt : sum.val < p
  · have hd_val : (core.num.U32.wrapping_sub sum speed_kernels.P_M31).val =
        sum.val + 2 ^ 32 - p := by
      change (U32.wrapping_sub sum speed_kernels.P_M31).val = _
      rw [U32.wrapping_sub_val_eq, u32_size_val, hpv]
      have : sum.val + (2 ^ 32 - p) = sum.val + 2 ^ 32 - p := by omega
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hmin : (core.cmp.impls.OrdU32.min sum (core.num.U32.wrapping_sub sum speed_kernels.P_M31)).val =
        sum.val := by
      rw [u32_min_val, hd_val]; omega
    refine ⟨by unfold CanonM31; rw [hmin]; exact hlt, ?_⟩
    change ((core.cmp.impls.OrdU32.min sum (core.num.U32.wrapping_sub sum speed_kernels.P_M31)).val : M) = absM31 a * absM31 s
    rw [hmin, hsum_mod]
  · have hd_val : (core.num.U32.wrapping_sub sum speed_kernels.P_M31).val = sum.val - p := by
      change (U32.wrapping_sub sum speed_kernels.P_M31).val = _
      rw [u32_sub_no_wrap _ _ (by rw [hpv]; omega), hpv]
    have hmin : (core.cmp.impls.OrdU32.min sum (core.num.U32.wrapping_sub sum speed_kernels.P_M31)).val =
        sum.val - p := by
      rw [u32_min_val, hd_val]; omega
    refine ⟨by unfold CanonM31; rw [hmin]; omega, ?_⟩
    change ((core.cmp.impls.OrdU32.min sum (core.num.U32.wrapping_sub sum speed_kernels.P_M31)).val : M) = absM31 a * absM31 s
    rw [hmin, Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, hsum_mod]

theorem array_index_usize_eq {T : Type} {n : Usize} (a : Array T n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

theorem array_update_eq {T : Type} {n : Usize} (a : Array T n) (i : Usize) (v : T) (hi : i.val < a.val.length) :
    ∃ a' : Array T n, Array.update a i v = Result.ok a' ∧ a'.val = a.val.set i.val v := by
  refine ⟨Aeneas.Std.Array.set a i v, ?_, by simp⟩
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi]

theorem m31x4_add_refines (x y : M31x4) (hx : CanonM31x4 x) (hy : CanonM31x4 y) :
    ∃ z : M31x4, M31x4.add x y = Result.ok z ∧ CanonM31x4 z ∧
      ∀ j : Fin 4, absM31x4 z j = absM31x4 x j + absM31x4 y j := by
  have hloop : ∀ (k : ℕ) (i : Usize) (_ : i.val + k = 4) (out : Array U32 4#usize)
      (_ : ∀ (j : Fin 4), j.val < i.val →
        CanonM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) ∧
        absM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) = absM31x4 x j + absM31x4 y j),
      ∃ z : M31x4, M31x4.add_loop { start := i, «end» := 4#usize } x y out = Result.ok z ∧
        CanonM31x4 z ∧ ∀ j : Fin 4, absM31x4 z j = absM31x4 x j + absM31x4 y j := by
    intro k; induction k with
    | zero =>
      intro i hi out hinv
      have hieq : i = 4#usize := UScalar.val_eq_imp _ _ (by change i.val = 4; omega)
      subst hieq
      refine ⟨out, ?_, fun j => (hinv j j.isLt).1, fun j => (hinv j j.isLt).2⟩
      conv_lhs => unfold M31x4.add_loop; rw [loop]
      have hbody : M31x4.add_loop.body { start := 4#usize, «end» := 4#usize } x y out =
          Result.ok (ControlFlow.done out) := by
        unfold M31x4.add_loop.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro i hi out hinv
      have hilt : i.val < 4 := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := usize_step_next_lt_w i 4#usize (by change i.val < 4; omega) (by decide)
      let xi := x.val[i.val]'(by rw [x.property]; exact hilt)
      let yi := y.val[i.val]'(by rw [y.property]; exact hilt)
      have hxi : Array.index_usize x i = Result.ok xi := array_index_usize_eq x i (by rw [x.property]; exact hilt)
      have hyi : Array.index_usize y i = Result.ok yi := array_index_usize_eq y i (by rw [y.property]; exact hilt)
      let s := core.num.U32.wrapping_add xi yi
      let r := core.cmp.impls.OrdU32.min s (core.num.U32.wrapping_sub s speed_kernels.P_M31)
      obtain ⟨hrc, hra⟩ := m31_simd_add_lane xi yi (hx ⟨i.val, hilt⟩) (hy ⟨i.val, hilt⟩)
      obtain ⟨out1, hout1, hout1_val⟩ := array_update_eq out i r (by rw [out.property]; exact hilt)
      have hinv1 : ∀ (j : Fin 4), j.val < i1.val →
          CanonM31 (out1.val[j.val]'(by rw [out1.property]; exact j.isLt)) ∧
          absM31 (out1.val[j.val]'(by rw [out1.property]; exact j.isLt)) = absM31x4 x j + absM31x4 y j := by
        intro j hj
        have hj' : j.val < i.val + 1 := hj
        by_cases heq : j.val = i.val
        · have hel : out1.val[j.val]'(by rw [out1.property]; exact j.isLt) = r := by
            simp only [hout1_val, heq]
            exact List.getElem_set_self (by rw [List.length_set, out.property]; exact hilt)
          have hjf : j = ⟨i.val, hilt⟩ := Fin.ext heq
          rw [hel, hjf]; exact ⟨hrc, hra⟩
        · have hel : out1.val[j.val]'(by rw [out1.property]; exact j.isLt) =
              out.val[j.val]'(by rw [out.property]; exact j.isLt) := by
            simp only [hout1_val]
            exact List.getElem_set_ne (by omega) (by rw [List.length_set, out.property]; exact j.isLt)
          rw [hel]; exact hinv j (by omega)
      obtain ⟨z, hz, hzc, hza⟩ := ih i1 (by change i.val + 1 + k = 4; omega) out1 hinv1
      refine ⟨z, ?_, hzc, hza⟩
      have hbody : M31x4.add_loop.body { start := i, «end» := 4#usize } x y out =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := 4#usize }, x, y, out1)) := by
        unfold M31x4.add_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hxi, bind_ok, hyi, bind_ok]
        simp only [bind_lift]; rw [hout1, bind_ok]
      conv_lhs => unfold M31x4.add_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hz
  obtain ⟨z, hz, hzc, hza⟩ := hloop 4 0#usize (by change 0 + 4 = 4; rfl) (Array.repeat 4#usize 0#u32)
    (fun j hj => by change j.val < 0 at hj; omega)
  refine ⟨z, ?_, hzc, hza⟩
  unfold M31x4.add; dsimp only; rw [hz, bind_ok]

theorem m31x4_sub_refines (x y : M31x4) (hx : CanonM31x4 x) (hy : CanonM31x4 y) :
    ∃ z : M31x4, M31x4.sub x y = Result.ok z ∧ CanonM31x4 z ∧
      ∀ j : Fin 4, absM31x4 z j = absM31x4 x j - absM31x4 y j := by
  have hloop : ∀ (k : ℕ) (i : Usize) (_ : i.val + k = 4) (out : Array U32 4#usize)
      (_ : ∀ (j : Fin 4), j.val < i.val →
        CanonM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) ∧
        absM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) = absM31x4 x j - absM31x4 y j),
      ∃ z : M31x4, M31x4.sub_loop { start := i, «end» := 4#usize } x y out = Result.ok z ∧
        CanonM31x4 z ∧ ∀ j : Fin 4, absM31x4 z j = absM31x4 x j - absM31x4 y j := by
    intro k; induction k with
    | zero =>
      intro i hi out hinv
      have hieq : i = 4#usize := UScalar.val_eq_imp _ _ (by change i.val = 4; omega)
      subst hieq
      refine ⟨out, ?_, fun j => (hinv j j.isLt).1, fun j => (hinv j j.isLt).2⟩
      conv_lhs => unfold M31x4.sub_loop; rw [loop]
      have hbody : M31x4.sub_loop.body { start := 4#usize, «end» := 4#usize } x y out =
          Result.ok (ControlFlow.done out) := by
        unfold M31x4.sub_loop.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro i hi out hinv
      have hilt : i.val < 4 := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := usize_step_next_lt_w i 4#usize (by change i.val < 4; omega) (by decide)
      let xi := x.val[i.val]'(by rw [x.property]; exact hilt)
      let yi := y.val[i.val]'(by rw [y.property]; exact hilt)
      have hxi : Array.index_usize x i = Result.ok xi := array_index_usize_eq x i (by rw [x.property]; exact hilt)
      have hyi : Array.index_usize y i = Result.ok yi := array_index_usize_eq y i (by rw [y.property]; exact hilt)
      let d := core.num.U32.wrapping_sub xi yi
      let r := core.cmp.impls.OrdU32.min d (core.num.U32.wrapping_add d speed_kernels.P_M31)
      obtain ⟨hrc, hra⟩ := m31_simd_sub_lane xi yi (hx ⟨i.val, hilt⟩) (hy ⟨i.val, hilt⟩)
      obtain ⟨out1, hout1, hout1_val⟩ := array_update_eq out i r (by rw [out.property]; exact hilt)
      have hinv1 : ∀ (j : Fin 4), j.val < i1.val →
          CanonM31 (out1.val[j.val]'(by rw [out1.property]; exact j.isLt)) ∧
          absM31 (out1.val[j.val]'(by rw [out1.property]; exact j.isLt)) = absM31x4 x j - absM31x4 y j := by
        intro j hj
        have hj' : j.val < i.val + 1 := hj
        by_cases heq : j.val = i.val
        · have hel : out1.val[j.val]'(by rw [out1.property]; exact j.isLt) = r := by
            simp only [hout1_val, heq]
            exact List.getElem_set_self (by rw [List.length_set, out.property]; exact hilt)
          have hjf : j = ⟨i.val, hilt⟩ := Fin.ext heq
          rw [hel, hjf]; exact ⟨hrc, hra⟩
        · have hel : out1.val[j.val]'(by rw [out1.property]; exact j.isLt) =
              out.val[j.val]'(by rw [out.property]; exact j.isLt) := by
            simp only [hout1_val]
            exact List.getElem_set_ne (by omega) (by rw [List.length_set, out.property]; exact j.isLt)
          rw [hel]; exact hinv j (by omega)
      obtain ⟨z, hz, hzc, hza⟩ := ih i1 (by change i.val + 1 + k = 4; omega) out1 hinv1
      refine ⟨z, ?_, hzc, hza⟩
      have hbody : M31x4.sub_loop.body { start := i, «end» := 4#usize } x y out =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := 4#usize }, x, y, out1)) := by
        unfold M31x4.sub_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hxi, bind_ok, hyi, bind_ok]
        simp only [bind_lift]; rw [hout1, bind_ok]
      conv_lhs => unfold M31x4.sub_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hz
  obtain ⟨z, hz, hzc, hza⟩ := hloop 4 0#usize (by change 0 + 4 = 4; rfl) (Array.repeat 4#usize 0#u32)
    (fun j hj => by change j.val < 0 at hj; omega)
  refine ⟨z, ?_, hzc, hza⟩
  unfold M31x4.sub; dsimp only; rw [hz, bind_ok]

theorem m31x4_mul_scalar_refines (x : M31x4) (s : U32) (hx : CanonM31x4 x) (hs : CanonM31 s) :
    ∃ z : M31x4, M31x4.mul_scalar x s = Result.ok z ∧ CanonM31x4 z ∧
      ∀ j : Fin 4, absM31x4 z j = absM31x4 x j * absM31 s := by
  let s64 := UScalar.cast .U64 s
  have hloop : ∀ (k : ℕ) (i : Usize) (_ : i.val + k = 4) (out : Array U32 4#usize)
      (_ : ∀ (j : Fin 4), j.val < i.val →
        CanonM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) ∧
        absM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) = absM31x4 x j * absM31 s),
      ∃ z : M31x4, M31x4.mul_scalar_loop { start := i, «end» := 4#usize } x out s64 = Result.ok z ∧
        CanonM31x4 z ∧ ∀ j : Fin 4, absM31x4 z j = absM31x4 x j * absM31 s := by
    intro k; induction k with
    | zero =>
      intro i hi out hinv
      have hieq : i = 4#usize := UScalar.val_eq_imp _ _ (by change i.val = 4; omega)
      subst hieq
      refine ⟨out, ?_, fun j => (hinv j j.isLt).1, fun j => (hinv j j.isLt).2⟩
      conv_lhs => unfold M31x4.mul_scalar_loop; rw [loop]
      have hbody : M31x4.mul_scalar_loop.body s64 { start := 4#usize, «end» := 4#usize } x out =
          Result.ok (ControlFlow.done out) := by
        unfold M31x4.mul_scalar_loop.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro i hi out hinv
      have hilt : i.val < 4 := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_w _ (by omega))
      have hnext := usize_step_next_lt_w i 4#usize (by change i.val < 4; omega) (by decide)
      let xi := x.val[i.val]'(by rw [x.property]; exact hilt)
      have hxi : Array.index_usize x i = Result.ok xi := array_index_usize_eq x i (by rw [x.property]; exact hilt)
      let prod := U64.wrapping_mul (UScalar.cast .U64 xi) s64
      let sum := UScalar.cast .U32 (U64.wrapping_add
        (prod &&& UScalar.cast .U64 speed_kernels.P_M31) (U64.wrapping_shr prod 31#u32))
      let r := core.cmp.impls.OrdU32.min sum (core.num.U32.wrapping_sub sum speed_kernels.P_M31)
      obtain ⟨hrc, hra⟩ := m31_simd_mul_lane xi s (hx ⟨i.val, hilt⟩) hs
      obtain ⟨out1, hout1, hout1_val⟩ := array_update_eq out i r (by rw [out.property]; exact hilt)
      have hinv1 : ∀ (j : Fin 4), j.val < i1.val →
          CanonM31 (out1.val[j.val]'(by rw [out1.property]; exact j.isLt)) ∧
          absM31 (out1.val[j.val]'(by rw [out1.property]; exact j.isLt)) = absM31x4 x j * absM31 s := by
        intro j hj
        have hj' : j.val < i.val + 1 := hj
        by_cases heq : j.val = i.val
        · have hel : out1.val[j.val]'(by rw [out1.property]; exact j.isLt) = r := by
            simp only [hout1_val, heq]
            exact List.getElem_set_self (by rw [List.length_set, out.property]; exact hilt)
          have hjf : j = ⟨i.val, hilt⟩ := Fin.ext heq
          rw [hel, hjf]; exact ⟨hrc, hra⟩
        · have hel : out1.val[j.val]'(by rw [out1.property]; exact j.isLt) =
              out.val[j.val]'(by rw [out.property]; exact j.isLt) := by
            simp only [hout1_val]
            exact List.getElem_set_ne (by omega) (by rw [List.length_set, out.property]; exact j.isLt)
          rw [hel]; exact hinv j (by omega)
      obtain ⟨z, hz, hzc, hza⟩ := ih i1 (by change i.val + 1 + k = 4; omega) out1 hinv1
      refine ⟨z, ?_, hzc, hza⟩
      have hbody : M31x4.mul_scalar_loop.body s64 { start := i, «end» := 4#usize } x out =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := 4#usize }, x, out1)) := by
        unfold M31x4.mul_scalar_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hxi, bind_ok]
        simp only [bind_lift]; rw [hout1, bind_ok]
      conv_lhs => unfold M31x4.mul_scalar_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hz
  obtain ⟨z, hz, hzc, hza⟩ := hloop 4 0#usize (by change 0 + 4 = 4; rfl) (Array.repeat 4#usize 0#u32)
    (fun j hj => by change j.val < 0 at hj; omega)
  refine ⟨z, ?_, hzc, hza⟩
  unfold M31x4.mul_scalar; dsimp only; simp only [bind_lift]; rw [hz, bind_ok]

/-- `phi_inverse_m31x4` computes the exact 4-point fibre evaluation matching `Online.valueAt`. -/
theorem phi_inverse_m31x4_refines (x y : M31) (hx : CanonM31 x) (hy : CanonM31 y)
    (h : Array M31x4 4#usize)
    (hh : ∀ s : Fin 4, CanonM31x4 (h.val[s.val]'(by rw [h.property]; exact s.isLt))) :
    ∃ vals : Array M31x4 4#usize,
      speed_kernels.phi_inverse_m31x4 x y h = Result.ok vals ∧
      (∀ s : Fin 4, CanonM31x4 (vals.val[s.val]'(by rw [vals.property]; exact s.isLt))) ∧
      (∀ (s l : Fin 4),
        let h0 := absM31x4 (h.val[0]'(by rw [h.property]; decide)) l
        let h1 := absM31x4 (h.val[1]'(by rw [h.property]; decide)) l
        let h2 := absM31x4 (h.val[2]'(by rw [h.property]; decide)) l
        let h3 := absM31x4 (h.val[3]'(by rw [h.property]; decide)) l
        let v := absM31 y * h1
        let w := absM31 x * h2
        let z := absM31 x * absM31 y * h3
        absM31x4 (vals.val[s.val]'(by rw [vals.property]; exact s.isLt)) l =
          if s.val = 0 then h0 + v + w + z
          else if s.val = 1 then h0 - v + w - z
          else if s.val = 2 then h0 - v - w + z
          else h0 + v - w - z) := by
  let h0v := h.val[0]'(by rw [h.property]; decide)
  let h1v := h.val[1]'(by rw [h.property]; decide)
  let h2v := h.val[2]'(by rw [h.property]; decide)
  let h3v := h.val[3]'(by rw [h.property]; decide)
  have hh0 : Array.index_usize h 0#usize = Result.ok h0v := array_index_usize_eq h 0#usize (by rw [h.property]; decide)
  have hh1 : Array.index_usize h 1#usize = Result.ok h1v := array_index_usize_eq h 1#usize (by rw [h.property]; decide)
  have hh2 : Array.index_usize h 2#usize = Result.ok h2v := array_index_usize_eq h 2#usize (by rw [h.property]; decide)
  have hh3 : Array.index_usize h 3#usize = Result.ok h3v := array_index_usize_eq h 3#usize (by rw [h.property]; decide)
  obtain ⟨m, hm, cm, am⟩ := m31_mul_refines x y hx hy
  obtain ⟨av, ha, ca, aa⟩ := m31x4_mul_scalar_refines h1v y (hh 1) hy
  obtain ⟨bv, hb, cb, ab⟩ := m31x4_mul_scalar_refines h2v x (hh 2) hx
  obtain ⟨cv, hc, cc, ac⟩ := m31x4_mul_scalar_refines h3v m (hh 3) cm
  obtain ⟨p0, hp0, cp0, ap0⟩ := m31x4_add_refines h0v bv (hh 0) cb
  obtain ⟨p1, hp1, cp1, ap1⟩ := m31x4_sub_refines h0v bv (hh 0) cb
  obtain ⟨q0, hq0, cq0, aq0⟩ := m31x4_add_refines av cv ca cc
  obtain ⟨q1, hq1, cq1, aq1⟩ := m31x4_sub_refines av cv ca cc
  obtain ⟨v0, hv0, cv0, av0⟩ := m31x4_add_refines p0 q0 cp0 cq0
  obtain ⟨v1, hv1, cv1, av1⟩ := m31x4_sub_refines p0 q0 cp0 cq0
  obtain ⟨v2, hv2, cv2, av2⟩ := m31x4_sub_refines p1 q1 cp1 cq1
  obtain ⟨v3, hv3, cv3, av3⟩ := m31x4_add_refines p1 q1 cp1 cq1
  refine ⟨Array.make 4#usize [v0, v1, v2, v3], ?_, ?_, ?_⟩
  · unfold speed_kernels.phi_inverse_m31x4
    rw [hm, bind_ok, hh1, bind_ok, ha, bind_ok, hh2, bind_ok, hb, bind_ok,
        hh3, bind_ok, hc, bind_ok, hh0, bind_ok, hp0, bind_ok, hp1, bind_ok,
        hq0, bind_ok, hq1, bind_ok, hv0, bind_ok, hv1, bind_ok, hv2, bind_ok, hv3, bind_ok]
  · intro s; fin_cases s
    · exact cv0
    · exact cv1
    · exact cv2
    · exact cv3
  · intro s l; dsimp only
    fin_cases s
    · change absM31x4 v0 l = _; rw [av0, ap0, aq0, aa, ab, ac, am]; simp only [↓reduceIte]; ring
    · change absM31x4 v1 l = _; rw [av1, ap0, aq0, aa, ab, ac, am]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; ring
    · change absM31x4 v2 l = _; rw [av2, ap1, aq1, aa, ab, ac, am]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; ring
    · change absM31x4 v3 l = _; rw [av3, ap1, aq1, aa, ab, ac, am]; simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; ring

theorem slice_copy_u8_range (dst : Slice U8) (lo hi : Usize) (src : Slice U8)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ dst.val.length) (hlen : src.val.length = hi.val - lo.val) :
    ∃ (s : Slice U8) (b : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) dst
        { start := lo, «end» := hi } = Result.ok (s, b) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = Result.ok src ∧
      (b src).val = dst.val.take lo.val ++ src.val ++ dst.val.drop hi.val := by
  have hle : src.val.length ≤ dst.val.length - lo.val := by omega
  have heq : lo.val + src.val.length = hi.val := by omega
  simp [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, Slice.len, Slice.length, List.slice, h1, h2, hlen]
  simp [List.setSlice!, List.append_assoc, hle, heq]; omega

private theorem u32_to_le_bytes_getElem_octet (x : U32) (hx : CanonM31 x) (r : ℕ) (hr : r < 4) :
    ((core.num.U32.to_le_bytes x).val[r]'(by rw [(core.num.U32.to_le_bytes x).property]; exact hr)).val.toUInt8 =
      V2.ZK3.Campaign.Seeded.Online.octet (absM31 x) r := by
  have hwb := congrArg (·[r]?) (word_bytes x)
  have hlen : r < (core.num.U32.to_le_bytes x).val.length := by
    rw [(core.num.U32.to_le_bytes x).property]; exact hr
  have hlhs : (ProverRefine2.bytes (core.num.U32.to_le_bytes x).val)[r]? =
      some ((core.num.U32.to_le_bytes x).val[r]'hlen).val.toUInt8 := by
    simp only [ProverRefine2.bytes, List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some]
    rfl
  rw [hlhs] at hwb
  have hxval : (absM31 x).val = x.val := by
    unfold absM31; exact ZMod.val_natCast_of_lt hx
  unfold V2.ZK3.Campaign.Seeded.Online.octet
  rw [hxval]
  interval_cases r <;> simpa [le32] using hwb

private theorem octet_mod4 (a : M) (k : ℕ) :
    V2.ZK3.Campaign.Seeded.Online.octet a k =
      V2.ZK3.Campaign.Seeded.Online.octet a (k % 4) := by
  unfold V2.ZK3.Campaign.Seeded.Online.octet; simp

theorem getElem_splice_in {T : Type} (l s : List T) (lo hi k : ℕ)
    (hle : lo ≤ hi) (hhi : hi ≤ l.length) (hs : s.length = hi - lo)
    (hk1 : lo ≤ k) (hk2 : k < hi) :
    (l.take lo ++ s ++ l.drop hi)[k]'(by
      simp only [List.length_append, List.length_take, List.length_drop]; omega) =
      s[k - lo]'(by omega) := by
  have h1 : (l.take lo).length = lo := by rw [List.length_take]; omega
  rw [List.getElem_append_left (by rw [List.length_append, h1]; omega),
      List.getElem_append_right (by omega)]
  simp only [h1]

theorem getElem_splice_out {T : Type} (l s : List T) (lo hi k : ℕ)
    (hle : lo ≤ hi) (hhi : hi ≤ l.length) (hs : s.length = hi - lo)
    (hk : k < l.length) (hout : k < lo ∨ hi ≤ k) :
    (l.take lo ++ s ++ l.drop hi)[k]'(by
      simp only [List.length_append, List.length_take, List.length_drop]; omega) = l[k]'hk := by
  have h1 : (l.take lo).length = lo := by rw [List.length_take]; omega
  have h2 : (l.take lo ++ s).length = hi := by rw [List.length_append, h1]; omega
  rcases hout with hlt | hge
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_take]
  · rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; omega

/-- `M31x4.store_le_16` writes the 4 canonical limbs in little-endian (`le32` / `Online.octet`). -/
theorem m31x4_store_le_16_refines (v : M31x4) (hv : CanonM31x4 v)
    (dst : Slice U8) (hd : dst.val.length = 16) :
    ∃ dst' : Slice U8,
      M31x4.store_le_16 v dst = Result.ok dst' ∧
      ∃ hd' : dst'.val.length = 16,
      ∀ (k : ℕ) (hk : k < 16),
        (dst'.val[k]'(by omega)).val.toUInt8 =
          V2.ZK3.Campaign.Seeded.Online.octet (absM31x4 v ⟨k / 4, by omega⟩) k := by
  let x0 := v.val[0]'(by rw [v.property]; decide)
  let x1 := v.val[1]'(by rw [v.property]; decide)
  let x2 := v.val[2]'(by rw [v.property]; decide)
  let x3 := v.val[3]'(by rw [v.property]; decide)
  have hx0 : Array.index_usize v 0#usize = Result.ok x0 := array_index_usize_eq v 0#usize (by rw [v.property]; decide)
  have hx1 : Array.index_usize v 1#usize = Result.ok x1 := array_index_usize_eq v 1#usize (by rw [v.property]; decide)
  have hx2 : Array.index_usize v 2#usize = Result.ok x2 := array_index_usize_eq v 2#usize (by rw [v.property]; decide)
  have hx3 : Array.index_usize v 3#usize = Result.ok x3 := array_index_usize_eq v 3#usize (by rw [v.property]; decide)
  let b0 := core.num.U32.to_le_bytes x0
  let b1 := core.num.U32.to_le_bytes x1
  let b2 := core.num.U32.to_le_bytes x2
  let b3 := core.num.U32.to_le_bytes x3
  have h0l : b0.val.length = 4 := b0.property
  have h1l : b1.val.length = 4 := b1.property
  have h2l : b2.val.length = 4 := b2.property
  have h3l : b3.val.length = 4 := b3.property
  obtain ⟨s0, back0, hm0, hc0, hv0⟩ := slice_copy_u8_range dst 0#usize 4#usize (Array.to_slice b0)
    (by decide) (by change 4 ≤ _; omega) (by simp [Array.to_slice, h0l])
  let d1 := back0 (Array.to_slice b0)
  have hv0' : d1.val = dst.val.take 0 ++ b0.val ++ dst.val.drop 4 := by
    simpa [d1, Array.to_slice] using hv0
  have hd1l : d1.val.length = 16 := by simp [hv0', List.length_drop, h0l, hd]
  obtain ⟨s1, back1, hm1, hc1, hv1⟩ := slice_copy_u8_range d1 4#usize 8#usize (Array.to_slice b1)
    (by decide) (by change 8 ≤ _; omega) (by simp [Array.to_slice, h1l])
  let d2 := back1 (Array.to_slice b1)
  have hv1' : d2.val = d1.val.take 4 ++ b1.val ++ d1.val.drop 8 := by
    simpa [d2, Array.to_slice] using hv1
  have hd2l : d2.val.length = 16 := by simp [hv1', List.length_take, List.length_drop, h1l, hd1l]
  obtain ⟨s2, back2, hm2, hc2, hv2⟩ := slice_copy_u8_range d2 8#usize 12#usize (Array.to_slice b2)
    (by decide) (by change 12 ≤ _; omega) (by simp [Array.to_slice, h2l])
  let d3 := back2 (Array.to_slice b2)
  have hv2' : d3.val = d2.val.take 8 ++ b2.val ++ d2.val.drop 12 := by
    simpa [d3, Array.to_slice] using hv2
  have hd3l : d3.val.length = 16 := by simp [hv2', List.length_take, List.length_drop, h2l, hd2l]
  obtain ⟨s3, back3, hm3, hc3, hv3⟩ := slice_copy_u8_range d3 12#usize 16#usize (Array.to_slice b3)
    (by decide) (by change 16 ≤ _; omega) (by simp [Array.to_slice, h3l])
  let d4 := back3 (Array.to_slice b3)
  have hv3' : d4.val = d3.val.take 12 ++ b3.val ++ d3.val.drop 16 := by
    simpa [d4, Array.to_slice] using hv3
  have hd4l : d4.val.length = 16 := by simp [hv3', List.length_take, h3l, hd3l]
  refine ⟨d4, ?_, hd4l, ?_⟩
  · unfold M31x4.store_le_16
    dsimp only [d1, d2, d3, d4] at hm1 hm2 hm3 hc1 hc2 hc3 ⊢
    rw [hm0, prod_bind_ok, hx0, bind_ok, bind_lift, bind_lift, hc0, bind_ok]
    rw [hm1, prod_bind_ok, hx1, bind_ok, bind_lift, bind_lift, hc1, bind_ok]
    rw [hm2, prod_bind_ok, hx2, bind_ok, bind_lift, bind_lift, hc2, bind_ok]
    rw [hm3, prod_bind_ok, hx3, bind_ok, bind_lift, bind_lift, hc3, bind_ok]
  · intro k hk
    rw [octet_mod4]
    by_cases h12 : 12 ≤ k
    · have hk_eq : d4.val[k]'(by omega) = b3.val[k - 12]'(by omega) := by
        simp only [hv3']; exact getElem_splice_in d3.val b3.val 12 16 k (by decide) (by omega) h3l h12 hk
      have hdiv : (⟨k / 4, by omega⟩ : Fin 4) = 3 := Fin.ext (by change k / 4 = 3; omega)
      rw [hk_eq, hdiv, show k % 4 = k - 12 by omega]
      exact u32_to_le_bytes_getElem_octet x3 (hv 3) (k - 12) (by omega)
    · have hd43 : d4.val[k]'(by omega) = d3.val[k]'(by omega) := by
        simp only [hv3']; exact getElem_splice_out d3.val b3.val 12 16 k (by decide) (by omega) h3l (by omega) (Or.inl (by omega))
      rw [hd43]
      by_cases h8 : 8 ≤ k
      · have hk_eq : d3.val[k]'(by omega) = b2.val[k - 8]'(by omega) := by
          simp only [hv2']; exact getElem_splice_in d2.val b2.val 8 12 k (by decide) (by omega) h2l h8 (by omega)
        have hdiv : (⟨k / 4, by omega⟩ : Fin 4) = 2 := Fin.ext (by change k / 4 = 2; omega)
        rw [hk_eq, hdiv, show k % 4 = k - 8 by omega]
        exact u32_to_le_bytes_getElem_octet x2 (hv 2) (k - 8) (by omega)
      · have hd32 : d3.val[k]'(by omega) = d2.val[k]'(by omega) := by
          simp only [hv2']; exact getElem_splice_out d2.val b2.val 8 12 k (by decide) (by omega) h2l (by omega) (Or.inl (by omega))
        rw [hd32]
        by_cases h4 : 4 ≤ k
        · have hk_eq : d2.val[k]'(by omega) = b1.val[k - 4]'(by omega) := by
            simp only [hv1']; exact getElem_splice_in d1.val b1.val 4 8 k (by decide) (by omega) h1l h4 (by omega)
          have hdiv : (⟨k / 4, by omega⟩ : Fin 4) = 1 := Fin.ext (by change k / 4 = 1; omega)
          rw [hk_eq, hdiv, show k % 4 = k - 4 by omega]
          exact u32_to_le_bytes_getElem_octet x1 (hv 1) (k - 4) (by omega)
        · have hd21 : d2.val[k]'(by omega) = d1.val[k]'(by omega) := by
            simp only [hv1']; exact getElem_splice_out d1.val b1.val 4 8 k (by decide) (by omega) h1l (by omega) (Or.inl (by omega))
          have hk_eq : d1.val[k]'(by omega) = b0.val[k]'(by omega) := by
            simp only [hv0']
            have := getElem_splice_in dst.val b0.val 0 4 k (by decide) (by omega) h0l (Nat.zero_le _) (by omega)
            simpa only [Nat.sub_zero] using this
          have hdiv : (⟨k / 4, by omega⟩ : Fin 4) = 0 := Fin.ext (by change k / 4 = 0; omega)
          rw [hd21, hk_eq, hdiv, show k % 4 = k by omega]
          exact u32_to_le_bytes_getElem_octet x0 (hv 0) k (by omega)

/-- `M31x4.store_le_8` writes the first 2 canonical limbs in little-endian (`le32` / `Online.octet`). -/
theorem m31x4_store_le_8_refines (v : M31x4) (hv : CanonM31x4 v)
    (dst : Slice U8) (hd : dst.val.length = 8) :
    ∃ dst' : Slice U8,
      M31x4.store_le_8 v dst = Result.ok dst' ∧
      ∃ hd' : dst'.val.length = 8,
      ∀ (k : ℕ) (hk : k < 8),
        (dst'.val[k]'(by omega)).val.toUInt8 =
          V2.ZK3.Campaign.Seeded.Online.octet (absM31x4 v ⟨k / 4, by omega⟩) k := by
  let x0 := v.val[0]'(by rw [v.property]; decide)
  let x1 := v.val[1]'(by rw [v.property]; decide)
  have hx0 : Array.index_usize v 0#usize = Result.ok x0 := array_index_usize_eq v 0#usize (by rw [v.property]; decide)
  have hx1 : Array.index_usize v 1#usize = Result.ok x1 := array_index_usize_eq v 1#usize (by rw [v.property]; decide)
  let b0 := core.num.U32.to_le_bytes x0
  let b1 := core.num.U32.to_le_bytes x1
  have h0l : b0.val.length = 4 := b0.property
  have h1l : b1.val.length = 4 := b1.property
  obtain ⟨s0, back0, hm0, hc0, hv0⟩ := slice_copy_u8_range dst 0#usize 4#usize (Array.to_slice b0)
    (by decide) (by change 4 ≤ _; omega) (by simp [Array.to_slice, h0l])
  let d1 := back0 (Array.to_slice b0)
  have hv0' : d1.val = dst.val.take 0 ++ b0.val ++ dst.val.drop 4 := by
    simpa [d1, Array.to_slice] using hv0
  have hd1l : d1.val.length = 8 := by simp [hv0', List.length_drop, h0l, hd]
  obtain ⟨s1, back1, hm1, hc1, hv1⟩ := slice_copy_u8_range d1 4#usize 8#usize (Array.to_slice b1)
    (by decide) (by change 8 ≤ _; omega) (by simp [Array.to_slice, h1l])
  let d2 := back1 (Array.to_slice b1)
  have hv1' : d2.val = d1.val.take 4 ++ b1.val ++ d1.val.drop 8 := by
    simpa [d2, Array.to_slice] using hv1
  have hd2l : d2.val.length = 8 := by simp [hv1', List.length_take, h1l, hd1l]
  refine ⟨d2, ?_, hd2l, ?_⟩
  · unfold M31x4.store_le_8
    dsimp only [d1, d2] at hm1 hc1 ⊢
    rw [hm0, prod_bind_ok, hx0, bind_ok, bind_lift, bind_lift, hc0, bind_ok]
    rw [hm1, prod_bind_ok, hx1, bind_ok, bind_lift, bind_lift, hc1, bind_ok]
  · intro k hk
    rw [octet_mod4]
    by_cases h4 : 4 ≤ k
    · have hk_eq : d2.val[k]'(by omega) = b1.val[k - 4]'(by omega) := by
        simp only [hv1']; exact getElem_splice_in d1.val b1.val 4 8 k (by decide) (by omega) h1l h4 hk
      have hdiv : (⟨k / 4, by omega⟩ : Fin 4) = 1 := Fin.ext (by change k / 4 = 1; omega)
      rw [hk_eq, hdiv, show k % 4 = k - 4 by omega]
      exact u32_to_le_bytes_getElem_octet x1 (hv 1) (k - 4) (by omega)
    · have hd21 : d2.val[k]'(by omega) = d1.val[k]'(by omega) := by
        simp only [hv1']; exact getElem_splice_out d1.val b1.val 4 8 k (by decide) (by omega) h1l (by omega) (Or.inl (by omega))
      have hk_eq : d1.val[k]'(by omega) = b0.val[k]'(by omega) := by
        simp only [hv0']
        have := getElem_splice_in dst.val b0.val 0 4 k (by decide) (by omega) h0l (Nat.zero_le _) (by omega)
        simpa only [Nat.sub_zero] using this
      have hdiv : (⟨k / 4, by omega⟩ : Fin 4) = 0 := Fin.ext (by change k / 4 = 0; omega)
      rw [hd21, hk_eq, hdiv, show k % 4 = k by omega]
      exact u32_to_le_bytes_getElem_octet x0 (hv 0) k (by omega)

#print axioms domain_rev21_block_add
#print axioms power_two_pow_30
#print axioms sqMap_iter_fibreX0_flip_self
#print axioms sqMap_iter_fibreX0_invariant
#print axioms sqMap_iter_fibreX0_div_pow
#print axioms m31x4_add_refines
#print axioms m31x4_sub_refines
#print axioms m31x4_mul_scalar_refines
#print axioms phi_inverse_m31x4_refines
#print axioms m31x4_store_le_16_refines
#print axioms m31x4_store_le_8_refines

end
end V2.ProverRefine4
