import GuardModelInstance
import GuardModelPublicTrace
import GuardModelWitnessOpening
import R2LCompileShape
import QPCBinding

/-! Discharges ALL SIX guard obligations of `privacy_one_spend_final_quick_eps` and
`source_issued_guards_NonDegenerate_imply_specPassT` on the real compiled payment layout
(`g := Compile.publicTemplate Compile.unissuedPublic`, `queryPoint := Native.queryPoint`,
`foldPoint := Compile.nativeFoldPoint`), unconditionally for every challenge `ch`:

1. `Embedding`: `g.embedding = algebraMap QM31 WideE` (`rfl`).
2. `NodeEmbedding`: `c.node n = algebraMap M31 WideE (nativeLineNode n)` (symbolic).
3. `LastInactive`: `GuardModel.inactive c 1023` (via `public_lastInactive` + `template_terminal_shape`).
4. `GeometryBase`: `TypedSpecPivot.geoBase qmBase c` (via `witness_geoBase_of_coordinates` + `Native.queryPoint_mem`).
5. `Geometry`: `SpecAttemptPivot.geo (physicalRow 0) c` (all 12 conjuncts proved symbolically from
   `orderOf w = 2^31` via 30 iterated squarings of `w = ⟨2, 1268011823⟩` in `CM31`).
6. `ModelBinding`: `rfl` when `traceGuard` and `guard4` are instantiated to the model's
   `decide (GuardModel.traceGuard (sourceIssued ...))` and `decide (GuardModel.guard4Fixed (sourceIssued ...))`.

Zero kernel reduction of large concrete terms; zero `sorry`; zero `native_decide`; zero new axioms. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace PTOP.QuickObligations

open FieldInstance54
open PTOP.GuardModel PTOP.R2L.Compile PTOP.Satisfier
open PVSim.Causal

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- The real compiled-payment public template (`publicTemplate raw` is independent of `raw`
after `sourceIssued`). -/
def realTemplate (raw : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22) :
    PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges :=
  publicTemplate raw

/-- Base-field `M31` line nodes for `interpolationNode`. -/
def nativeLineNode (n : Nat) : M31 :=
  2 * (Native.circlePower n).re * (Native.circlePower n).re - 1

theorem base_eq_qmBase : PTOP.Satisfier.base = PTOP.GuardModel.qmBase := by
  ext x
  exact (FieldInstanceVb.mem_baseF x).trans Iff.rfl

/-! ### Circle-group generator arithmetic in `CM31` (30 iterated squarings) -/

def circleGen : CM31 := ⟨2, 1268011823⟩

def sqCM31 (x : CM31) : CM31 := x * x

theorem sqCM31_iterate (x : CM31) : ∀ k : Nat, sqCM31^[k] x = x ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', sqCM31_iterate x k, sqCM31, pow_succ, pow_mul, sq]

theorem circleGen_norm : circleGen.re * circleGen.re + circleGen.im * circleGen.im = 1 := by
  decide

theorem circleGen_pow7 : circleGen ^ (2 ^ 7) = sqCM31^[7] circleGen :=
  (sqCM31_iterate circleGen 7).symm

theorem circleGen_pow28 : circleGen ^ (2 ^ 28) = ⟨32768, 2147450879⟩ := by
  have h1 : sqCM31^[7] circleGen = ⟨212706801, 1223819887⟩ := by decide
  have h2 : sqCM31^[7] ⟨212706801, 1223819887⟩ = ⟨438833264, 1327019128⟩ := by decide
  have h3 : sqCM31^[7] ⟨438833264, 1327019128⟩ = ⟨1434706457, 1835793811⟩ := by decide
  have h4 : sqCM31^[7] ⟨1434706457, 1835793811⟩ = ⟨32768, 2147450879⟩ := by decide
  rw [← sqCM31_iterate]
  change sqCM31^[7 + (7 + (7 + 7))] circleGen = _
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    h1, h2, h3, h4]

theorem circleGen_pow29 : circleGen ^ (2 ^ 29) = ⟨0, -1⟩ := by
  have h : 2 ^ 29 = 2 ^ 28 + 2 ^ 28 := by norm_num
  rw [h, pow_add, circleGen_pow28]
  decide

theorem circleGen_pow30 : circleGen ^ (2 ^ 30) = -1 := by
  have h : 2 ^ 30 = 2 ^ 29 + 2 ^ 29 := by norm_num
  rw [h, pow_add, circleGen_pow29]
  decide

theorem circleGen_pow31 : circleGen ^ (2 ^ 31) = 1 := by
  have h : 2 ^ 31 = 2 ^ 30 + 2 ^ 30 := by norm_num
  rw [h, pow_add, circleGen_pow30]
  ring

theorem cm31_re_mul (a b : CM31) : (a * b).re = a.re * b.re - a.im * b.im := by
  simp [QuadraticAlgebra.re_mul, sub_eq_add_neg]

theorem cm31_im_mul (a b : CM31) : (a * b).im = a.re * b.im + a.im * b.re := by
  simp [QuadraticAlgebra.im_mul]

theorem cm31_mul_norm (a b : CM31)
    (ha : a.re * a.re + a.im * a.im = 1) (hb : b.re * b.re + b.im * b.im = 1) :
    (a * b).re * (a * b).re + (a * b).im * (a * b).im = 1 := by
  rw [cm31_re_mul, cm31_im_mul]
  linear_combination (b.re * b.re + b.im * b.im) * ha + hb

theorem circleGen_pow_norm (e : Nat) :
    (circleGen ^ e).re * (circleGen ^ e).re + (circleGen ^ e).im * (circleGen ^ e).im = 1 := by
  induction e with
  | zero =>
    simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ e ih =>
    rw [pow_succ]
    exact cm31_mul_norm _ _ ih circleGen_norm

theorem circlePower_eq_pow (n : Nat) :
    Native.circlePower n = circleGen ^ (1024 + 4096 * Native.rev18 n) := rfl

attribute [local irreducible] Native.circlePower

theorem circlePower_norm (n : Nat) :
    (Native.circlePower n).re * (Native.circlePower n).re +
      (Native.circlePower n).im * (Native.circlePower n).im = 1 := by
  rw [circlePower_eq_pow]
  exact circleGen_pow_norm _

theorem sq_re_of_norm (u : CM31) (hu : u.re * u.re + u.im * u.im = 1) :
    (u * u).re = 2 * u.re * u.re - 1 := by
  rw [cm31_re_mul]
  linear_combination -hu

theorem testBit_eq_mod (m j : Nat) : m.testBit j = decide ((m / 2 ^ j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.land_comm, Nat.and_one_is_mod]
  cases h : (m / 2 ^ j) % 2 with
  | zero => rfl
  | succ r =>
    have hr : r = 0 := by have := Nat.mod_lt (m / 2 ^ j) (by decide : 0 < 2); omega
    subst hr; rfl

theorem rev18_coset (k : Nat) (s : Fin 4) :
    Native.rev18 (4 * k + s.val) =
      Native.rev18 (4 * k) + (if s.val % 2 = 1 then 2 ^ 17 else 0) + (if s.val / 2 = 1 then 2 ^ 16 else 0) := by
  unfold Native.rev18
  have hbit : ∀ i : Fin 18,
      (4 * k + s.val).testBit i.val =
        if i.val = 0 then decide (s.val % 2 = 1)
        else if i.val = 1 then decide (s.val / 2 = 1)
        else (4 * k).testBit i.val := by
    intro i
    have hs : s.val < 4 := s.isLt
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      rw [testBit_eq_mod]
      simp only [pow_zero, Nat.div_one, ↓reduceIte, show (4 * k + s.val) % 2 = s.val % 2 by omega]
    | succ iv =>
      cases iv with
      | zero =>
        rw [testBit_eq_mod]
        simp only [Nat.reduceAdd, pow_one, one_ne_zero, ↓reduceIte,
          show (4 * k + s.val) / 2 % 2 = s.val / 2 by omega]
      | succ iv' =>
        rw [testBit_eq_mod, testBit_eq_mod]
        have hne0 : iv' + 2 ≠ 0 := by omega
        have hne1 : iv' + 2 ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceIte]
        have h4 : 2 ^ (iv' + 2) = 4 * 2 ^ iv' := by ring
        have hd : (4 * k + s.val) / 2 ^ (iv' + 2) = (4 * k) / 2 ^ (iv' + 2) := by
          rw [h4, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have h1 : (4 * k + s.val) / 4 = k := by omega
          have h2 : (4 * k) / 4 = k := by omega
          rw [h1, h2]
        rw [hd]
  let i0 : Fin 18 := ⟨0, by omega⟩
  let i1 : Fin 18 := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := by decide
  have h0_zero : (4 * k).testBit 0 = false := by
    rw [testBit_eq_mod, show (4 * k) / 2 ^ 0 % 2 = 0 by omega]; decide
  have h1_zero : (4 * k).testBit 1 = false := by
    rw [testBit_eq_mod]
    have : (4 * k) / 2 % 2 = 0 := by omega
    simp [this]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩)]
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩)]
  have hrest :
      ∑ i ∈ (Finset.univ.erase i0).erase i1,
        (if (4 * k + s.val).testBit i.val = true then 2 ^ (17 - i.val) else 0) =
      ∑ i ∈ (Finset.univ.erase i0).erase i1,
        (if (4 * k).testBit i.val = true then 2 ^ (17 - i.val) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
    have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    rw [hbit i, if_neg hv0, if_neg hv1]
  rw [hrest, hbit i0, hbit i1]
  change (if decide (s.val % 2 = 1) = true then 2 ^ 17 else 0) +
      ((if decide (s.val / 2 = 1) = true then 2 ^ 16 else 0) + _) =
    ((if (4 * k).testBit 0 = true then 2 ^ 17 else 0) +
      ((if (4 * k).testBit 1 = true then 2 ^ 16 else 0) + _)) +
      (if s.val % 2 = 1 then 2 ^ 17 else 0) + (if s.val / 2 = 1 then 2 ^ 16 else 0)
  rw [h0_zero, h1_zero]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, decide_eq_true_eq]
  omega

theorem circlePower_coset (k : Nat) (s : Fin 4) :
    let u := Native.circlePower (4 * k)
    (Native.circlePower (4 * k + s.val)) ^ 2 =
      match s.val with
      | 0 => u ^ 2
      | 1 => -(u ^ 2)
      | 2 => u ^ 2 * ⟨0, -1⟩
      | _ => u ^ 2 * ⟨0, 1⟩ := by
  intro u
  have hrev := rev18_coset k s
  fin_cases s
  · simp [u]
  · have hrev1 : Native.rev18 (4 * k + 1) = Native.rev18 (4 * k) + 2 ^ 17 := by
      simpa using hrev
    have he : 1024 + 4096 * Native.rev18 (4 * k + 1) = (1024 + 4096 * Native.rev18 (4 * k)) + 2 ^ 29 := by
      omega
    change (Native.circlePower (4 * k + 1)) ^ 2 = -(u ^ 2)
    rw [circlePower_eq_pow, he, pow_add, mul_pow, ← circlePower_eq_pow]
    have hp : (circleGen ^ (2 ^ 29)) ^ 2 = (-1 : CM31) := by
      rw [circleGen_pow29]; decide
    rw [hp]; ring
  · have hrev2 : Native.rev18 (4 * k + 2) = Native.rev18 (4 * k) + 2 ^ 16 := by
      simpa using hrev
    have he : 1024 + 4096 * Native.rev18 (4 * k + 2) = (1024 + 4096 * Native.rev18 (4 * k)) + 2 ^ 28 := by
      omega
    change (Native.circlePower (4 * k + 2)) ^ 2 = u ^ 2 * ⟨0, -1⟩
    rw [circlePower_eq_pow, he, pow_add, mul_pow, ← circlePower_eq_pow]
    have hp : (circleGen ^ (2 ^ 28)) ^ 2 = (⟨0, -1⟩ : CM31) := by
      rw [circleGen_pow28]; decide
    rw [hp]
  · have hrev3 : Native.rev18 (4 * k + 3) = Native.rev18 (4 * k) + 2 ^ 17 + 2 ^ 16 := by
      simpa using hrev
    have he : 1024 + 4096 * Native.rev18 (4 * k + 3) =
        (1024 + 4096 * Native.rev18 (4 * k)) + 2 ^ 29 + 2 ^ 28 := by
      omega
    change (Native.circlePower (4 * k + 3)) ^ 2 = u ^ 2 * ⟨0, 1⟩
    rw [circlePower_eq_pow, he, pow_add, pow_add, mul_pow, mul_pow, ← circlePower_eq_pow]
    have hp1 : (circleGen ^ (2 ^ 29)) ^ 2 = (-1 : CM31) := by rw [circleGen_pow29]; decide
    have hp2 : (circleGen ^ (2 ^ 28)) ^ 2 = (⟨0, -1⟩ : CM31) := by rw [circleGen_pow28]; decide
    rw [hp1, hp2]
    have hm : (-1 : CM31) * ⟨0, -1⟩ = ⟨0, 1⟩ := by decide
    rw [mul_assoc, hm]

theorem nativeLineNode_eq_sq_re (n : Nat) :
    nativeLineNode n = ((Native.circlePower n) ^ 2).re := by
  unfold nativeLineNode
  rw [sq, sq_re_of_norm _ (circlePower_norm n)]

theorem nativeLineNode_coset (k : Nat) (s : Fin 4) :
    nativeLineNode (4 * k + s.val) =
      (![nativeLineNode (4 * k), -nativeLineNode (4 * k),
         -nativeLineNode (4 * k + 3), nativeLineNode (4 * k + 3)] : PTOP.ProtocolRecords.Vec M31 4) s := by
  have h3 := circlePower_coset k ⟨3, by omega⟩
  have hs := circlePower_coset k s
  set u := Native.circlePower (4 * k)
  have h3re : nativeLineNode (4 * k + 3) = -(u ^ 2).im := by
    rw [nativeLineNode_eq_sq_re, h3]
    change (u ^ 2 * (⟨0, 1⟩ : CM31)).re = -(u ^ 2).im
    rw [cm31_re_mul]
    ring
  fin_cases s
  · rfl
  · simp only [Matrix.cons_val_one, Matrix.head_cons]
    rw [nativeLineNode_eq_sq_re, hs, nativeLineNode_eq_sq_re]
    rfl
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [nativeLineNode_eq_sq_re, hs, h3re]
    change (u ^ 2 * (⟨0, -1⟩ : CM31)).re = - -(u ^ 2).im
    rw [cm31_re_mul]
    ring
  · rfl

theorem nativeLineNode_circle (k : Nat) :
    nativeLineNode (4 * k) * nativeLineNode (4 * k) +
      nativeLineNode (4 * k + 3) * nativeLineNode (4 * k + 3) = 1 := by
  set u := Native.circlePower (4 * k)
  have hnorm : (u ^ 2).re * (u ^ 2).re + (u ^ 2).im * (u ^ 2).im = 1 := by
    rw [sq]; exact cm31_mul_norm u u (circlePower_norm (4 * k)) (circlePower_norm (4 * k))
  have h0 : nativeLineNode (4 * k) = (u ^ 2).re := nativeLineNode_eq_sq_re (4 * k)
  have h3 : nativeLineNode (4 * k + 3) = -(u ^ 2).im := by
    rw [nativeLineNode_eq_sq_re, circlePower_coset k ⟨3, by omega⟩]
    change (u ^ 2 * (⟨0, 1⟩ : CM31)).re = -(u ^ 2).im
    rw [cm31_re_mul]
    ring
  rw [h0, h3]
  linear_combination hnorm

/-- Non-vanishing of `circleGen ^ m` when `2^31 ∤ m`: `circleGen` has exact order `2^31`. -/
theorem circleGen_pow_ne_one_of_not_dvd {m : Nat} (hm : ¬ (2 ^ 31 ∣ m)) :
    circleGen ^ m ≠ 1 := by
  intro h1
  have hne : (-1 : CM31) ≠ 1 := by
    intro heq
    have hre := congrArg QuadraticAlgebra.re heq
    simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at hre
    exact (by decide : (-1 : M31) ≠ 1) hre
  have hord : orderOf circleGen = 2 ^ 31 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 30)
    · rw [circleGen_pow30]; exact hne
    · exact circleGen_pow31
  have hdvd : orderOf circleGen ∣ m := orderOf_dvd_of_pow_eq_one h1
  rw [hord] at hdvd
  exact hm hdvd

theorem circlePower_re_ne_zero (n : Nat) : (Native.circlePower n).re ≠ 0 := by
  intro hre
  have hnorm := circlePower_norm n
  rw [hre, zero_mul, zero_add] at hnorm
  have hsq : (Native.circlePower n) ^ 2 = -1 := by
    ext
    · rw [sq, cm31_re_mul, hre]; simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one]
      linear_combination -hnorm
    · rw [sq, cm31_im_mul, hre]; simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one]; ring
  have h4 : (Native.circlePower n) ^ 4 = 1 := by
    have : (Native.circlePower n) ^ 4 = ((Native.circlePower n) ^ 2) ^ 2 := by ring
    rw [this, hsq]; ring
  rw [circlePower_eq_pow, ← pow_mul] at h4
  exact circleGen_pow_ne_one_of_not_dvd (by rintro ⟨t, ht⟩; omega) h4

theorem circlePower_im_ne_zero (n : Nat) : (Native.circlePower n).im ≠ 0 := by
  intro him
  have hnorm := circlePower_norm n
  rw [him, zero_mul, add_zero] at hnorm
  have hsq : (Native.circlePower n) ^ 2 = 1 := by
    ext
    · rw [sq, cm31_re_mul, him]; simp only [QuadraticAlgebra.re_one]; linear_combination hnorm
    · rw [sq, cm31_im_mul, him]; simp only [QuadraticAlgebra.im_one]; ring
  rw [circlePower_eq_pow, ← pow_mul] at hsq
  exact circleGen_pow_ne_one_of_not_dvd (by rintro ⟨t, ht⟩; omega) hsq

theorem nativeLineNode_ne_zero (n : Nat) : nativeLineNode n ≠ 0 := by
  intro h0
  rw [nativeLineNode_eq_sq_re] at h0
  have hnorm : ((Native.circlePower n) ^ 2).re * ((Native.circlePower n) ^ 2).re +
      ((Native.circlePower n) ^ 2).im * ((Native.circlePower n) ^ 2).im = 1 := by
    rw [sq]; exact cm31_mul_norm _ _ (circlePower_norm n) (circlePower_norm n)
  rw [h0, zero_mul, zero_add] at hnorm
  have h4 : ((Native.circlePower n) ^ 2) ^ 2 = -1 := by
    ext
    · rw [sq, cm31_re_mul, h0]; simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one]
      linear_combination -hnorm
    · rw [sq, cm31_im_mul, h0]; simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one]; ring
  have h8 : (Native.circlePower n) ^ 8 = 1 := by
    have : (Native.circlePower n) ^ 8 = (((Native.circlePower n) ^ 2) ^ 2) ^ 2 := by ring
    rw [this, h4]; ring
  rw [circlePower_eq_pow, ← pow_mul] at h8
  exact circleGen_pow_ne_one_of_not_dvd (by rintro ⟨t, ht⟩; omega) h8

theorem cheb_nativeLineNode_ne_zero (n : Nat) :
    2 * nativeLineNode n * nativeLineNode n - 1 ≠ 0 := by
  intro h0
  set v := (Native.circlePower n) ^ 2
  have hv_norm : v.re * v.re + v.im * v.im = 1 := by
    dsimp [v]; rw [sq]; exact cm31_mul_norm _ _ (circlePower_norm n) (circlePower_norm n)
  have hv2_re : (v * v).re = 0 := by
    rw [sq_re_of_norm v hv_norm, ← nativeLineNode_eq_sq_re n]
    exact h0
  have hv2_norm : (v * v).re * (v * v).re + (v * v).im * (v * v).im = 1 :=
    cm31_mul_norm v v hv_norm hv_norm
  rw [hv2_re, zero_mul, zero_add] at hv2_norm
  have hv4 : (v * v) ^ 2 = -1 := by
    ext
    · rw [sq, cm31_re_mul, hv2_re]; simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one]
      linear_combination -hv2_norm
    · rw [sq, cm31_im_mul, hv2_re]; simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one]; ring
  have h16 : (Native.circlePower n) ^ 16 = 1 := by
    have : (Native.circlePower n) ^ 16 = ((v * v) ^ 2) ^ 2 := by dsimp [v]; ring
    rw [this, hv4]; ring
  rw [circlePower_eq_pow, ← pow_mul] at h16
  exact circleGen_pow_ne_one_of_not_dvd (by rintro ⟨t, ht⟩; omega) h16

/-! ### All Six Guard Obligations on the Real Compiled Layout -/

variable (raw : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 QM31) (ext : _root_.Equiv E5 WideE)

/-- Obligation 5 (`Embedding`): holds by `rfl` on `realTemplate raw`. -/
theorem quick_embedding :
    (realTemplate raw).embedding = algebraMap QM31 WideE := rfl

/-- Obligation 2 (`NodeEmbedding`): holds unconditionally for every challenge `ch` and `n`. -/
theorem quick_node_embedding (ch : PublicChallenges7) (n : Nat) :
    (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch).node n =
      algebraMap M31 WideE (nativeLineNode n) := by
  let q : QM31 := (Native.queryPoint n).1
  have hq : q = algebraMap M31 QM31 (Native.circlePower n).re := rfl
  change algebraMap QM31 WideE (2 * q * q - 1) =
    algebraMap QM31 WideE (algebraMap M31 QM31 (nativeLineNode n))
  rw [hq]
  apply congrArg (algebraMap QM31 WideE)
  unfold nativeLineNode
  simp only [map_sub, map_mul, map_ofNat, map_one]

/-- Obligation 6 (`LastInactive`): holds unconditionally for every challenge `ch`. -/
theorem quick_last_inactive (ch : PublicChallenges7) :
    PTOP.GuardModel.inactive
      (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch) 1023 := by
  have hts : PTOP.TraceReadsP.TerminalShape (physicalRow 0) (installSourceLayout (realTemplate raw)) := by
    have ht := template_terminal_shape raw
    exact ⟨⟨⟨ht.lastInactive⟩, ht.shiftedPoint⟩, ht.inactiveCopy⟩
  exact public_lastInactive (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch hts

/-- Obligation 4 (`GeometryBase`): holds unconditionally for every challenge `ch`
(no `< 2^18` bound needed). -/
theorem quick_geometry_base (ch : PublicChallenges7) :
    PTOP.TypedSpecPivot.geoBase qmBase
      (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch) := by
  apply witness_geoBase_of_coordinates qmBase
  · intro i
    rw [← base_eq_qmBase]
    exact (Native.queryPoint_mem _).1
  · intro i
    rw [← base_eq_qmBase]
    exact (Native.queryPoint_mem _).2

/-- Obligation 3 (`Geometry`): all 12 conjuncts of `SpecAttemptPivot.geo` hold
unconditionally for every challenge `ch`. -/
theorem quick_geometry (ch : PublicChallenges7) :
    PTOP.SpecAttemptPivot.geo (physicalRow 0)
      (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch) := by
  set c := sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch
  have hnode : ∀ n, c.node n = algebraMap M31 WideE (nativeLineNode n) :=
    quick_node_embedding raw rep ext ch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (template_family raw).pv_notin
  · intro i s
    have hlx : c.lx i = algebraMap M31 WideE (nativeLineNode (4 * (c.queries i / 4))) := hnode _
    have hly : c.ly i = algebraMap M31 WideE (nativeLineNode (4 * (c.queries i / 4) + 3)) := hnode _
    have hcos := congrArg (algebraMap M31 WideE) (nativeLineNode_coset (c.queries i / 4) s)
    rw [hnode]
    fin_cases s
    · simpa [hlx] using hcos
    · simpa [hlx, map_neg] using hcos
    · simpa [hly, map_neg] using hcos
    · simpa [hly] using hcos
  · intro i
    change PTOP.FoldCoset.cheb (wideEmbedding (Native.queryPoint (c.queries i)).1) =
      interpolationNode (c.queries i)
    simp only [PTOP.FoldCoset.cheb, interpolationNode, map_sub, map_mul, map_ofNat, map_one]
  · intro i
    change c.node (4 * (c.queries i / 4)) * c.node (4 * (c.queries i / 4)) +
      c.node (4 * (c.queries i / 4) + 3) * c.node (4 * (c.queries i / 4) + 3) = 1
    rw [hnode, hnode, ← map_mul, ← map_mul, ← map_add, nativeLineNode_circle, map_one]
  · intro i
    change algebraMap M31 WideE (Native.circlePower (c.queries i)).re ≠ 0
    exact (map_ne_zero (algebraMap M31 WideE)).mpr (circlePower_re_ne_zero _)
  · intro i
    change algebraMap M31 WideE (Native.circlePower (c.queries i)).im ≠ 0
    exact (map_ne_zero (algebraMap M31 WideE)).mpr (circlePower_im_ne_zero _)
  · intro i
    change c.node (4 * (c.queries i / 4)) ≠ 0
    rw [hnode]
    exact (map_ne_zero (algebraMap M31 WideE)).mpr (nativeLineNode_ne_zero _)
  · intro i
    change c.node (4 * (c.queries i / 4) + 3) ≠ 0
    rw [hnode]
    exact (map_ne_zero (algebraMap M31 WideE)).mpr (nativeLineNode_ne_zero _)
  · intro i
    change PTOP.FoldCoset.cheb (c.node (4 * (c.queries i / 4))) ≠ 0
    rw [hnode]
    simp only [PTOP.FoldCoset.cheb]
    have hmap : 2 * algebraMap M31 WideE (nativeLineNode (4 * (c.queries i / 4))) *
        algebraMap M31 WideE (nativeLineNode (4 * (c.queries i / 4))) - 1 =
        algebraMap M31 WideE (2 * nativeLineNode (4 * (c.queries i / 4)) *
          nativeLineNode (4 * (c.queries i / 4)) - 1) := by
      simp only [map_sub, map_mul, map_ofNat, map_one]
    rw [hmap]
    exact (map_ne_zero (algebraMap M31 WideE)).mpr (cheb_nativeLineNode_ne_zero _)
  · have h2 : (2 : M31) ≠ 0 := by decide
    simpa only [map_ofNat] using (map_ne_zero (algebraMap M31 WideE)).mpr h2
  · have h4 : (4 : M31) ≠ 0 := by decide
    simpa only [map_ofNat] using (map_ne_zero (algebraMap M31 WideE)).mpr h4
  · exact sourceNodes_injective

/-- Obligation 1 (`ModelBinding`) on the model side: `rfl` when `traceGuard` and `guard4`
are set to the model's `GuardModel.traceGuard` and `GuardModel.guard4Fixed` predicates. -/
theorem quick_model_binding {C D : Type} (s : CallInputs21 C D)
    (htg : ∀ ch, s.traceGuard ch = decide (PTOP.GuardModel.traceGuard
      (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch)))
    (hg4 : ∀ ch, s.guard4 ch = decide (guard4Fixed
      (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch))) :
    PTOP.QPC.ModelBinding (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint s :=
  ⟨htg, hg4⟩

/-- Combined theorem: all 6 guard obligations discharged on `realTemplate raw`!
For every challenge `ch`, the model's `traceGuard`, `guard4Fixed`, and `NonDegenerate`
imply `specPassT` on `installSourceLayout (realTemplate raw)` with ZERO remaining
public-record or geometry obligations. -/
theorem real_layout_guards_NonDegenerate_imply_specPassT (ch : PublicChallenges7)
    (hnd : PTOP.GuardModel.NonDegenerate
      (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch))
    (htg : PTOP.GuardModel.traceGuard
      (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch))
    (hg4 : PTOP.GuardModel.guard4Fixed
      (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch)) :
    PTOP.TypedSpecPivot.specPassT (physicalRow 0) qmBase
      (PTOP.ConcreteSources.aSource qmBase 10)
      (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) (installSourceLayout (realTemplate raw)) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout (realTemplate raw)))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout (realTemplate raw))))
      (sourceIssued (realTemplate raw) rep ext Native.queryPoint nativeFoldPoint ch)
      (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) (installSourceLayout (realTemplate raw)) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout (realTemplate raw)))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout (realTemplate raw)))) :=
  source_issued_guards_NonDegenerate_imply_specPassT (realTemplate raw) rep ext
    Native.queryPoint nativeFoldPoint ch nativeLineNode
    (quick_node_embedding raw rep ext ch)
    (quick_geometry raw rep ext ch)
    (quick_geometry_base raw rep ext ch)
    (quick_embedding raw)
    (quick_last_inactive raw rep ext ch)
    hnd htg hg4

#print axioms quick_embedding
#print axioms quick_node_embedding
#print axioms quick_last_inactive
#print axioms quick_geometry_base
#print axioms quick_geometry
#print axioms real_layout_guards_NonDegenerate_imply_specPassT

end PTOP.QuickObligations
end
