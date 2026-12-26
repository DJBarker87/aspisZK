import d1replay.Field

/-!
# Symbolic evaluation of `orderedLastWeight` in `G10`

Evaluates `Cube.evaluate 6 (orderedLastWeight v2Geometry (Payment.Pin3.completeAir s v2Geometry)
Record.excluded w ord) r` via closed-form symbolic lemmas with zero kernel reduction on `Fin 1024`
or `G` (`AdjoinRoot`).
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.Geom V2.Sound.Concrete V2.Cost V2.Cost2 V2.Refine.Fwd8
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Helper: `Cube.evaluate` point masses -/

theorem cube_evaluate_ite_eq {K : Type} [Field K] (t : Tail) (c : K) (r : Fin 6 → K) :
    Cube.evaluate 6 (fun j : Tail => if j = t then c else 0) r =
      c * ∏ b : Fin 6, if t.val.testBit b.val then r b else 1 - r b := by
  let lo : Fin 6 → K := fun b => if t.val.testBit b.val then 0 else 1
  let hi : Fin 6 → K := fun b => if t.val.testBit b.val then 1 else 0
  have hfn : (fun j : Tail => if j = t then c else 0) =
      c • (fun j : Tail => ∏ b : Fin 6, if j.val.testBit b.val then hi b else lo b) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hjt : j = t
    · subst hjt
      rw [ite_eq_left rfl]
      have h1 : (∏ b : Fin 6, if j.val.testBit b.val then hi b else lo b) = 1 :=
        Finset.prod_eq_one fun b _ => by dsimp only [lo, hi]; cases j.val.testBit b.val <;> simp
      rw [h1, mul_one]
    · rw [ite_eq_right hjt]
      have hne : j.val ≠ t.val := fun h => hjt (Fin.ext h)
      have hex : ∃ b : Fin 6, j.val.testBit b.val ≠ t.val.testBit b.val := by
        by_contra hall
        push Not at hall
        apply hne
        apply Nat.eq_of_testBit_eq
        intro b
        by_cases hb : b < 6
        · exact hall ⟨b, hb⟩
        · have hpow : 64 ≤ 2 ^ b := by
            change 2 ^ 6 ≤ 2 ^ b
            exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ b)
          have hj : j.val < 2 ^ b := lt_of_lt_of_le j.isLt hpow
          have ht : t.val < 2 ^ b := lt_of_lt_of_le t.isLt hpow
          rw [Nat.testBit_lt_two_pow hj, Nat.testBit_lt_two_pow ht]
      obtain ⟨b0, hb0⟩ := hex
      have h0 : (∏ b : Fin 6, if j.val.testBit b.val then hi b else lo b) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b0) (by
          dsimp only [lo, hi]
          cases hj : j.val.testBit b0.val <;> cases ht : t.val.testBit b0.val <;> simp_all)
      rw [h0, mul_zero]
  rw [hfn, cube_evaluate_smul]
  congr 1
  exact (cube_evaluate_prod lo hi r).trans (Finset.prod_congr rfl fun b _ => by
    dsimp only [lo, hi]
    cases t.val.testBit b.val <;> simp)

theorem dual_dual_ite_number {K : Type} [Field K] (k : ℕ) (hk : k < 1024) (c a0 a1 : K) :
    let t : Tail := ⟨k / 16, by omega⟩
    let lanePow (a : K) (l : ℕ) : K :=
      if l = 0 then 1 else if l = 1 then a ^ 3 else if l = 2 then a ^ 2 else a
    IOP.dual a1 (IOP.dual a0 (fun row : IOP.Row => if (Payment.number row).val = k then c else 0)) =
      fun j : Tail => if j = t then c * (lanePow a0 (k % 4) / 4) * (lanePow a1 (k / 4 % 4) / 4) else 0 := by
  intro t lanePow
  funext j
  simp only [IOP.dual]
  have hnum (j' : Tail) (a' b' : Lane) :
      (Payment.number ((j', a'), b')).val = b'.val + 4 * (a'.val + 4 * j'.val) := by
    simp [Payment.number, finProdFinEquiv]
  simp only [hnum]
  by_cases hjt : j = t
  · subst hjt
    rw [ite_eq_left rfl]
    have hrem : k = k % 4 + 4 * (k / 4 % 4 + 4 * t.val) := by dsimp only [t]; omega
    have hb0 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have ha0 : k / 4 % 4 = 0 ∨ k / 4 % 4 = 1 ∨ k / 4 % 4 = 2 ∨ k / 4 % 4 = 3 := by omega
    rcases ha0 with ha | ha | ha | ha <;> rcases hb0 with hb | hb | hb | hb <;>
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 from rfl,
        lanePow, ha, hb,
        show 0 + 4 * (0 + 4 * t.val) = k ↔ 0 = k % 4 ∧ 0 = k / 4 % 4 by omega,
        show 1 + 4 * (0 + 4 * t.val) = k ↔ 1 = k % 4 ∧ 0 = k / 4 % 4 by omega,
        show 2 + 4 * (0 + 4 * t.val) = k ↔ 2 = k % 4 ∧ 0 = k / 4 % 4 by omega,
        show 3 + 4 * (0 + 4 * t.val) = k ↔ 3 = k % 4 ∧ 0 = k / 4 % 4 by omega,
        show 0 + 4 * (1 + 4 * t.val) = k ↔ 0 = k % 4 ∧ 1 = k / 4 % 4 by omega,
        show 1 + 4 * (1 + 4 * t.val) = k ↔ 1 = k % 4 ∧ 1 = k / 4 % 4 by omega,
        show 2 + 4 * (1 + 4 * t.val) = k ↔ 2 = k % 4 ∧ 1 = k / 4 % 4 by omega,
        show 3 + 4 * (1 + 4 * t.val) = k ↔ 3 = k % 4 ∧ 1 = k / 4 % 4 by omega,
        show 0 + 4 * (2 + 4 * t.val) = k ↔ 0 = k % 4 ∧ 2 = k / 4 % 4 by omega,
        show 1 + 4 * (2 + 4 * t.val) = k ↔ 1 = k % 4 ∧ 2 = k / 4 % 4 by omega,
        show 2 + 4 * (2 + 4 * t.val) = k ↔ 2 = k % 4 ∧ 2 = k / 4 % 4 by omega,
        show 3 + 4 * (2 + 4 * t.val) = k ↔ 3 = k % 4 ∧ 2 = k / 4 % 4 by omega,
        show 0 + 4 * (3 + 4 * t.val) = k ↔ 0 = k % 4 ∧ 3 = k / 4 % 4 by omega,
        show 1 + 4 * (3 + 4 * t.val) = k ↔ 1 = k % 4 ∧ 3 = k / 4 % 4 by omega,
        show 2 + 4 * (3 + 4 * t.val) = k ↔ 2 = k % 4 ∧ 3 = k / 4 % 4 by omega,
        show 3 + 4 * (3 + 4 * t.val) = k ↔ 3 = k % 4 ∧ 3 = k / 4 % 4 by omega,
        eq_self, and_self, and_true, and_false, ↓reduceIte,
        show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
        show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;>
      ring
  · rw [ite_eq_right hjt]
    have hne : j.val ≠ k / 16 := fun h => hjt (Fin.ext h)
    have hfalse (a' b' : Lane) : ¬(b'.val + 4 * (a'.val + 4 * j.val) = k) := by
      have := a'.isLt; have := b'.isLt; omega
    simp only [hfalse 0 0, hfalse 0 1, hfalse 0 2, hfalse 0 3,
      hfalse 1 0, hfalse 1 1, hfalse 1 2, hfalse 1 3,
      hfalse 2 0, hfalse 2 1, hfalse 2 2, hfalse 2 3,
      hfalse 3 0, hfalse 3 1, hfalse 3 2, hfalse 3 3, ↓reduceIte]
    ring

/-! ### Computable `G10` evaluators for each term of `orderedLastWeight` -/

/-- `0` or `1` as `G10`. -/
def gOfBool (b : Bool) : G10 := if b then G10.one else G10.zero

theorem gOfBool_toG (b : Bool) : (gOfBool b).toG = if b then (1 : G) else 0 := by
  cases b <;> simp [gOfBool, G10.toG_one, G10.toG_zero]

/-- Inactive block dual contraction on `Tail`. -/
def inactiveBlockG10 (a0 a1 : G10) (t : Tail) : G10 :=
  let lane (a : ℕ) :=
    dual4G10 a0
      (gOfBool (Payment.Pin3.inactive (0 + 4 * (a + 4 * t.val))))
      (gOfBool (Payment.Pin3.inactive (1 + 4 * (a + 4 * t.val))))
      (gOfBool (Payment.Pin3.inactive (2 + 4 * (a + 4 * t.val))))
      (gOfBool (Payment.Pin3.inactive (3 + 4 * (a + 4 * t.val))))
  dual4G10 a1 (lane 0) (lane 1) (lane 2) (lane 3)

def inactiveEvalG10 (a0 a1 : G10) (r : Fin 6 → G10) : G10 :=
  cubeEvalG10 6 (inactiveBlockG10 a0 a1) r

theorem inactiveEvalG10_toG (a0 a1 : G10) (r : Fin 6 → G10) :
    Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row : IOP.Row => if Payment.Pin3.inactive (Payment.number row).val then (1 : G) else 0)))
      (fun i => (r i).toG) = (inactiveEvalG10 a0 a1 r).toG := by
  have hfun : IOP.dual a1.toG (IOP.dual a0.toG
        (fun row : IOP.Row => if Payment.Pin3.inactive (Payment.number row).val then (1 : G) else 0)) =
      fun t : Tail => (inactiveBlockG10 a0 a1 t).toG := by
    funext t
    simp only [IOP.dual, inactiveBlockG10, ← dual4G10_toG, gOfBool_toG]
    have hnum (a' b' : Lane) :
        (Payment.number ((t, a'), b')).val = b'.val + 4 * (a'.val + 4 * t.val) := by
      simp [Payment.number, finProdFinEquiv]
    simp only [hnum, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 from rfl]
  rw [hfun]
  exact cubeEvalG10_toG 6 (inactiveBlockG10 a0 a1) r

/-- Computable `V2.ZK.Concrete.shifted` in `F5`. -/
def shiftedF5 (x : Fin 10 → F5) (r_idx : ℕ) (i : Fin 10) : F5 :=
  let xi := x i
  let carry := (List.ofFn fun j : Fin 10 => if i < j then x j else F5.one).foldl fMul F5.one
  if r_idx = 0 then xi
  else if r_idx = 1 then fSub (fAdd xi carry) (fMul (fAdd xi xi) carry)
  else if i.val = 6 ∨ i.val = 7 then fSub F5.one xi
  else xi

private theorem foldl_fMul_toF (l : List F5) (init : F5) :
    (l.foldl fMul init).toF = init.toF * (l.map F5.toF).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, fMul_toF, List.map_cons, List.prod_cons]
    ring

theorem shiftedF5_toF (x : Fin 10 → F5) (r_idx : ℕ) (i : Fin 10) :
    (shiftedF5 x r_idx i).toF =
      V2.ZK.Concrete.shifted ⟨fun k => (x k).toF, 0, 0, 0, 0, 0, 0⟩ r_idx i := by
  unfold shiftedF5 V2.ZK.Concrete.shifted
  have hcarry :
      ((List.ofFn fun j : Fin 10 => if i < j then x j else F5.one).foldl fMul F5.one).toF =
        ∏ j : Fin 10, if i < j then (x j).toF else 1 := by
    rw [foldl_fMul_toF, F5.toF_one, one_mul, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    split <;> simp [F5.toF_one]
  split_ifs
  · rfl
  · rw [fSub_toF, fAdd_toF, fMul_toF, fAdd_toF, hcarry]; ring
  · rw [fSub_toF, F5.toF_one]
  · rfl

/-- Computable `G10` evaluator for semantic weight `r_idx ∈ {0, 1, 2}`. -/
def semWeightEvalG10 (x : Fin 10 → F5) (r_idx : ℕ) (a0 a1 : G10) (r : Fin 6 → G10) : G10 :=
  let u : Fin 10 → G10 := fun k => G10.ofF5 (shiftedF5 x r_idx k)
  let oneSub (k : Fin 10) : G10 := gSub G10.one (u k)
  let h0 := gMul (oneSub 3) (oneSub 2)
  let h1 := gMul (u 3) (oneSub 2)
  let h2 := gMul (oneSub 3) (u 2)
  let h3 := gMul (u 3) (u 2)
  let g0 := gMul (oneSub 1) (oneSub 0)
  let g1 := gMul (u 1) (oneSub 0)
  let g2 := gMul (oneSub 1) (u 0)
  let g3 := gMul (u 1) (u 0)
  let fac (k : Fin 6) (uIdx : Fin 10) : G10 :=
    gAdd (gMul (gSub G10.one (r k)) (oneSub uIdx)) (gMul (r k) (u uIdx))
  let prod6 :=
    gMul (gMul (gMul (gMul (gMul (fac 0 5) (fac 1 4)) (fac 2 9)) (fac 3 8)) (fac 4 7)) (fac 5 6)
  gMul (gMul (dual4G10 a0 h0 h1 h2 h3) (dual4G10 a1 g0 g1 g2 g3)) prod6

theorem semWeightEvalG10_toG (x : Fin 10 → F5) (r_idx : ℕ) (hr : r_idx < 3)
    (a0 a1 : G10) (r : Fin 6 → G10) :
    Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row : IOP.Row => eHom (V2.ZK.Concrete.weights
        ⟨fun k => (x k).toF, 0, 0, 0, 0, 0, 0⟩ r_idx (Payment.number row).val))))
      (fun i => (r i).toG) = (semWeightEvalG10 x r_idx a0 a1 r).toG := by
  have hfun : (fun row : IOP.Row => eHom (V2.ZK.Concrete.weights
        ⟨fun k => (x k).toF, 0, 0, 0, 0, 0, 0⟩ r_idx (Payment.number row).val)) =
      fun row : IOP.Row => ∏ i : Fin 10,
        if (V2.ZK.Concrete.row (Payment.number row).val).testBit (9 - i.val)
        then (G10.ofF5 (shiftedF5 x r_idx i)).toG
        else 1 - (G10.ofF5 (shiftedF5 x r_idx i)).toG := by
    funext row
    unfold V2.ZK.Concrete.weights
    rw [ite_eq_left hr, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [G10.toG_ofF5, shiftedF5_toF]
    split <;> simp [map_sub, map_one]
  rw [hfun, cube_eval_semWeight (fun k => (G10.ofF5 (shiftedF5 x r_idx k)).toG) a0.toG a1.toG (fun i => (r i).toG)]
  dsimp only [semWeightEvalG10]
  rw [Fin.prod_univ_six, gMul_toG, gMul_toG, ← dual4G10_toG, ← dual4G10_toG]
  simp only [gMul_toG, gAdd_toG, gSub_toG, G10.toG_one,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Lane).val = 3 from rfl,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl,
    show (0 : ℕ).testBit 0 = false by decide, show (0 : ℕ).testBit 1 = false by decide,
    show (1 : ℕ).testBit 0 = true by decide, show (1 : ℕ).testBit 1 = false by decide,
    show (2 : ℕ).testBit 0 = false by decide, show (2 : ℕ).testBit 1 = true by decide,
    show (3 : ℕ).testBit 0 = true by decide, show (3 : ℕ).testBit 1 = true by decide,
    ↓reduceIte, Bool.false_eq_true]

/-- Computable `G10` evaluator for mask weight `r_idx = 3`. -/
def laneDualG10 (a : G10) (l : ℕ) : G10 :=
  let a2 := gSq a
  let a3 := gMul a2 a
  gMulM inv4M (if l = 0 then G10.one else if l = 1 then a3 else if l = 2 then a2 else a)

theorem laneDualG10_toG (a : G10) (l : ℕ) :
    (laneDualG10 a l).toG =
      (if l = 0 then (1 : G) else if l = 1 then a.toG ^ 3 else if l = 2 then a.toG ^ 2 else a.toG) / 4 := by
  unfold laneDualG10
  rw [← g10_div_4]
  split_ifs
  · simp [G10.toG_one]
  · simp only [gMul_toG, gSq_toG]; ring
  · rw [gSq_toG]
  · rfl

def cubeBasisG10 (r : Fin 6 → G10) (t : ℕ) : G10 :=
  let bit (b : Fin 6) : G10 := if t.testBit b.val then r b else gSub G10.one (r b)
  gMul (gMul (gMul (gMul (gMul (bit 0) (bit 1)) (bit 2)) (bit 3)) (bit 4)) (bit 5)

theorem cubeBasisG10_toG (r : Fin 6 → G10) (t : ℕ) :
    (cubeBasisG10 r t).toG =
      ∏ b : Fin 6, if t.testBit b.val then (r b).toG else 1 - (r b).toG := by
  unfold cubeBasisG10
  rw [Fin.prod_univ_six]
  simp only [gMul_toG]
  have hbit (b : Fin 6) :
      (if t.testBit b.val then r b else gSub G10.one (r b)).toG =
        if t.testBit b.val then (r b).toG else 1 - (r b).toG := by
    split <;> simp [gSub_toG, G10.toG_one]
  simp only [hbit]

def fPow (x : F5) : ℕ → F5
  | 0 => F5.one
  | n + 1 => fMul (fPow x n) x

theorem fPow_toF (x : F5) : ∀ n : ℕ, (fPow x n).toF = x.toF ^ n
  | 0 => F5.toF_one
  | n + 1 => by rw [fPow, fMul_toF, fPow_toF x n, pow_succ]

def maskTermG10 (x : Fin 10 → F5) (a0 a1 : G10) (r : Fin 6 → G10) (i : Fin 10) (h : Fin 28) : G10 :=
  let k := V2.ZK.Concrete.maskIndex i.val h.val
  gMul (gMul (gMul (G10.ofF5 (fPow (x i) h.val)) (laneDualG10 a0 (k % 4)))
    (laneDualG10 a1 (k / 4 % 4))) (cubeBasisG10 r (k / 16))

def maskWeightEvalG10 (x : Fin 10 → F5) (a0 a1 : G10) (r : Fin 6 → G10) : G10 :=
  (List.ofFn fun i : Fin 10 =>
    (List.ofFn fun h : Fin 28 => maskTermG10 x a0 a1 r i h).foldl gAdd G10.zero).foldl gAdd G10.zero

private theorem foldl_gAdd_toG' (l : List G10) (init : G10) :
    (l.foldl gAdd init).toG = init.toG + (l.map G10.toG).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, gAdd_toG, List.map_cons, List.sum_cons]
    ring

theorem maskWeightEvalG10_toG (x : Fin 10 → F5) (a0 a1 : G10) (r : Fin 6 → G10) :
    Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row : IOP.Row => eHom (V2.ZK.Concrete.weights
        ⟨fun k => (x k).toF, 0, 0, 0, 0, 0, 0⟩ 3 (Payment.number row).val))))
      (fun i => (r i).toG) = (maskWeightEvalG10 x a0 a1 r).toG := by
  have hfun : (fun row : IOP.Row => eHom (V2.ZK.Concrete.weights
        ⟨fun k => (x k).toF, 0, 0, 0, 0, 0, 0⟩ 3 (Payment.number row).val)) =
      fun row : IOP.Row => ∑ i : Fin 10, ∑ h : Fin 28,
        if (Payment.number row).val = V2.ZK.Concrete.maskIndex i.val h.val
        then eHom ((x i).toF ^ h.val) else 0 := by
    funext row
    unfold V2.ZK.Concrete.weights
    simp only [show ¬(3 < 3) by decide, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
    by_cases heq : (Payment.number row).val = V2.ZK.Concrete.maskIndex i.val h.val
    · rw [ite_eq_left heq, ite_eq_left heq]
    · rw [ite_eq_right heq, ite_eq_right heq, map_zero]
  rw [hfun]
  have hd0 : IOP.dual a0.toG (fun row : IOP.Row => ∑ i : Fin 10, ∑ h : Fin 28,
        if (Payment.number row).val = V2.ZK.Concrete.maskIndex i.val h.val
        then eHom ((x i).toF ^ h.val) else 0) =
      fun p => ∑ i : Fin 10, ∑ h : Fin 28,
        IOP.dual a0.toG (fun row : IOP.Row =>
          if (Payment.number row).val = V2.ZK.Concrete.maskIndex i.val h.val
          then eHom ((x i).toF ^ h.val) else 0) p := by
    rw [dual_sum]
    funext p
    refine Finset.sum_congr rfl fun i _ => congrFun (dual_sum a0.toG _ _) p
  have hd1 : IOP.dual a1.toG (IOP.dual a0.toG (fun row : IOP.Row => ∑ i : Fin 10, ∑ h : Fin 28,
        if (Payment.number row).val = V2.ZK.Concrete.maskIndex i.val h.val
        then eHom ((x i).toF ^ h.val) else 0)) =
      fun t : Fin (2 ^ 6) => ∑ i : Fin 10, ∑ h : Fin 28,
        IOP.dual a1.toG (IOP.dual a0.toG (fun row : IOP.Row =>
          if (Payment.number row).val = V2.ZK.Concrete.maskIndex i.val h.val
          then eHom ((x i).toF ^ h.val) else 0)) t := by
    rw [hd0, dual_sum]
    funext t
    refine Finset.sum_congr rfl fun i _ => congrFun (dual_sum a1.toG _ _) t
  rw [hd1, cube_evaluate_sum]
  unfold maskWeightEvalG10
  rw [foldl_gAdd_toG', G10.toG_zero, zero_add, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cube_evaluate_sum, Function.comp_apply, foldl_gAdd_toG', G10.toG_zero, zero_add,
    List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hk : V2.ZK.Concrete.maskIndex i.val h.val < 1024 := by
    unfold V2.ZK.Concrete.maskIndex
    have hi := i.isLt; have hh := h.isLt
    split_ifs <;> omega
  rw [dual_dual_ite_number _ hk, cube_evaluate_ite_eq]
  rw [Function.comp_apply]
  dsimp only [maskTermG10]
  rw [gMul_toG, gMul_toG, gMul_toG, G10.toG_ofF5, fPow_toF, laneDualG10_toG, laneDualG10_toG,
    cubeBasisG10_toG]

/-- Computable `Dpoly` iteration in `G10`: `dIterG10 k x = (Dpoly G k).eval x`. -/
def dIterG10 : ℕ → G10 → G10
  | 0, x => x
  | k + 1, x => let y := dIterG10 k x; gSub (gAdd (gSq y) (gSq y)) G10.one

theorem dIterG10_toG (x : G10) :
    ∀ k : ℕ, (dIterG10 k x).toG = (Dpoly G k).eval x.toG
  | 0 => by simp [dIterG10, Dpoly]
  | k + 1 => by
    rw [dIterG10, Dpoly, dblPoly, eval_sub, eval_mul, eval_pow, eval_C, eval_one,
      gSub_toG, gAdd_toG, gSq_toG, G10.toG_one, dIterG10_toG x k]
    ring

/-- Computable `G10` evaluator for OOD weight at `t` with pre-checked `invDen` satisfying `(1 + t^2) * invDen = 1`. -/
def oodWeightEvalG10 (t invDen : F5) (a0 a1 : G10) (r : Fin 6 → G10) : G10 :=
  let t2 := fMul t t
  let x := G10.ofF5 (fMul (fSub F5.one t2) invDen)
  let y := G10.ofF5 (fMul (fAdd t t) invDen)
  let d1 := dIterG10 1 x
  let d2 := dIterG10 2 x
  let d3 := dIterG10 3 x
  let d4 := dIterG10 4 x
  let d5 := dIterG10 5 x
  let d6 := dIterG10 6 x
  let d7 := dIterG10 7 x
  let d8 := dIterG10 8 x
  let p0 := dual4G10 a0 G10.one y x (gMul x y)
  let p1 := dual4G10 a1 G10.one d1 d2 (gMul d1 d2)
  let fac (b : Fin 6) (d : G10) := gAdd (gSub G10.one (r b)) (gMul (r b) d)
  let prod6 :=
    gMul (gMul (gMul (gMul (gMul (fac 0 d3) (fac 1 d4)) (fac 2 d5)) (fac 3 d6)) (fac 4 d7)) (fac 5 d8)
  gMul (gMul p0 p1) prod6

theorem oodWeightEvalG10_toG (t invDen : F5) (hden : fMul (fAdd F5.one (fMul t t)) invDen = F5.one)
    (a0 a1 : G10) (r : Fin 6 → G10) :
    Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (Payment.oodWeight v2Geometry t.toF)))
      (fun i => (r i).toG) = (oodWeightEvalG10 t invDen a0 a1 r).toG := by
  have h1t2 : (1 + eHom t.toF ^ 2 : G) * eHom invDen.toF = 1 := by
    have h1 := congrArg (fun z : F5 => eHom z.toF) hden
    simp only [fMul_toF, fAdd_toF, F5.toF_one, map_mul, map_add, map_one, ← sq, map_pow] at h1
    exact h1
  have hne : (1 + eHom t.toF ^ 2 : G) ≠ 0 := left_ne_zero_of_mul_eq_one h1t2
  have hx : (1 - eHom t.toF ^ 2) / (1 + eHom t.toF ^ 2) =
      (G10.ofF5 (fMul (fSub F5.one (fMul t t)) invDen)).toG := by
    rw [div_eq_iff hne, G10.toG_ofF5, fMul_toF, fSub_toF, F5.toF_one, fMul_toF,
      map_mul, map_sub, map_one, map_mul, ← sq, mul_assoc, mul_comm (eHom invDen.toF),
      h1t2, mul_one]
  have hy : 2 * eHom t.toF / (1 + eHom t.toF ^ 2) =
      (G10.ofF5 (fMul (fAdd t t) invDen)).toG := by
    rw [div_eq_iff hne, G10.toG_ofF5, fMul_toF, fAdd_toF, map_mul, map_add,
      mul_assoc, mul_comm (eHom invDen.toF), h1t2, mul_one, two_mul]
  rw [cube_eval_oodWeight t.toF a0.toG a1.toG (fun i => (r i).toG)]
  dsimp only [oodWeightEvalG10]
  rw [hx, hy]
  set x := G10.ofF5 (fMul (fSub F5.one (fMul t t)) invDen)
  set y := G10.ofF5 (fMul (fAdd t t) invDen)
  have hd1 : 2 * x.toG ^ 2 - 1 = (dIterG10 1 x).toG := by
    rw [dIterG10_toG, Dpoly, Dpoly, dblPoly]; simp [eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  have hd2 : 2 * (2 * x.toG ^ 2 - 1) ^ 2 - 1 = (dIterG10 2 x).toG := by
    rw [hd1, dIterG10_toG x 2, Dpoly, dblPoly]
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_one, ← dIterG10_toG x 1]
  rw [hd2, hd1, Fin.prod_univ_six, gMul_toG, gMul_toG, ← dual4G10_toG, ← dual4G10_toG]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl,
    ← dIterG10_toG x 3, ← dIterG10_toG x 4, ← dIterG10_toG x 5,
    ← dIterG10_toG x 6, ← dIterG10_toG x 7, ← dIterG10_toG x 8,
    gMul_toG, gAdd_toG, gSub_toG, G10.toG_one]

/-- Computable `Dpoly` iteration in `M`. -/
def dIterM : ℕ → M → M
  | 0, z => z
  | k + 1, z => let y := dIterM k z; 2 * y * y - 1

theorem dIterM_toG (z : M) :
    ∀ k : ℕ, toG (dIterM k z) = (Dpoly G k).eval (toG z)
  | 0 => by simp [dIterM, Dpoly]
  | k + 1 => by
    rw [dIterM, Dpoly, dblPoly, eval_sub, eval_mul, eval_pow, eval_C, eval_one,
      map_sub, map_mul, map_mul, map_ofNat, map_one, dIterM_toG z k]
    ring

def queryWeightEvalG10 (z : M) (r : Fin 6 → G10) : G10 :=
  let fac (b : Fin 6) :=
    gAdd (gSub G10.one (r b)) (gMulM (dIterM b.val z) (r b))
  gMul (gMul (gMul (gMul (gMul (fac 0) (fac 1)) (fac 2)) (fac 3)) (fac 4)) (fac 5)

theorem queryWeightEvalG10_toG (s : Payment.Statement) (v : Line₂) (z : M)
    (hz : zNode v = z) (r : Fin 6 → G10) :
    Cube.evaluate 6 ((Payment.Pin3.completeAir s v2Geometry).queryWeight v) (fun i => (r i).toG) =
      (queryWeightEvalG10 z r).toG := by
  rw [cube_evaluate_queryWeight s v (fun i => (r i).toG), hz, Fin.prod_univ_six]
  unfold queryWeightEvalG10
  simp only [gMul_toG, gAdd_toG, gSub_toG, gMulM_toG, G10.toG_one, dIterM_toG]
  ring

def orderedQueryEvalG10 (z : Fin 21 → M) (rho : G10) (r : Fin 6 → G10) : G10 :=
  gEval (List.ofFn fun j : Fin 21 => queryWeightEvalG10 (z j) r) rho

private theorem cube_evaluate_sum_mul {K α : Type} [Field K] {n : ℕ} (s : Finset α)
    (c : α → K) (f : α → Fin (2 ^ n) → K) (r : Fin n → K) :
    Cube.evaluate n (fun i => ∑ a ∈ s, c a * f a i) r =
      ∑ a ∈ s, c a * Cube.evaluate n (f a) r := by
  rw [cube_evaluate_sum]
  refine Finset.sum_congr rfl fun a _ => cube_evaluate_smul (c a) (f a) r

theorem orderedQueryEvalG10_toG (s : Payment.Statement) (w : Coins v2Geometry Record.excluded)
    (ord : Fin 21 → Line₁) (z : Fin 21 → M) (rho : G10) (r : Fin 6 → G10)
    (hz : ∀ j : Fin 21, zNode (ord j).1 = z j)
    (hrho : v2Geometry.e (w .residual) = rho.toG) :
    Cube.evaluate 6 (orderedQuery v2Geometry (Payment.Pin3.completeAir s v2Geometry)
      Record.excluded w ord) (fun i => (r i).toG) = (orderedQueryEvalG10 z rho r).toG := by
  let qw : Fin 21 → Fin (2 ^ 6) → G := fun j => (Payment.Pin3.completeAir s v2Geometry).queryWeight (ord j).1
  have hfun : orderedQuery v2Geometry (Payment.Pin3.completeAir s v2Geometry) Record.excluded w ord =
      fun t : Fin (2 ^ 6) => ∑ j : Fin 21, rho.toG ^ j.val * qw j t := by
    funext t
    unfold orderedQuery orderedResidual
    rw [eval_ofFn_sum]
    change ∑ j : Fin 21, _ * (v2Geometry.e (w .residual)) ^ j.val = _
    rw [hrho]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hfun, cube_evaluate_sum_mul]
  unfold orderedQueryEvalG10
  rw [gEval_ofFn, eval_ofFn_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [qw]
  rw [queryWeightEvalG10_toG s (ord j).1 (z j) (hz j) r, mul_comm]

/-- Master computable evaluator for `Cube.evaluate 6 (orderedLastWeight ...) r`. -/
def orderedLastWeightEvalG10
    (x : Fin 10 → F5) (t0 t1 t2 inv0 inv1 inv2 : F5)
    (kappa a0 a1 rho fb : G10) (z : Fin 21 → M) (r : Fin 6 → G10) : G10 :=
  let c0 := inactiveEvalG10 a0 a1 r
  let c1 := semWeightEvalG10 x 0 a0 a1 r
  let c2 := semWeightEvalG10 x 1 a0 a1 r
  let c3 := semWeightEvalG10 x 2 a0 a1 r
  let c4 := maskWeightEvalG10 x a0 a1 r
  let c5 := oodWeightEvalG10 t0 inv0 a0 a1 r
  let c6 := oodWeightEvalG10 t1 inv1 a0 a1 r
  let c7 := oodWeightEvalG10 t2 inv2 a0 a1 r
  let foldedVal := gEval [c0, c1, c2, c3, c4, c5, c6, c7] kappa
  let queryVal := orderedQueryEvalG10 z rho r
  gAdd foldedVal (gMul fb queryVal)

theorem cube_eval_orderedLastWeight
    (s : Payment.Statement) (w : Coins v2Geometry Record.excluded) (ord : Fin 21 → Line₁)
    (x : Fin 10 → F5) (t0 t1 t2 inv0 inv1 inv2 : F5)
    (kappa a0 a1 rho fb : G10) (z : Fin 21 → M) (r : Fin 6 → G10)
    (hx : ∀ i : Fin 10, w .masked i = (x i).toF)
    (ht : points v2Geometry Record.excluded w = (t0.toF, t1.toF, t2.toF))
    (hinv0 : fMul (fAdd F5.one (fMul t0 t0)) inv0 = F5.one)
    (hinv1 : fMul (fAdd F5.one (fMul t1 t1)) inv1 = F5.one)
    (hinv2 : fMul (fAdd F5.one (fMul t2 t2)) inv2 = F5.one)
    (hkap : v2Geometry.e (w .kappa) = kappa.toG)
    (ha0 : (w .fold₀ : G) = a0.toG)
    (ha1 : (w .fold₁ : G) = a1.toG)
    (hrho : v2Geometry.e (w .residual) = rho.toG)
    (hfb : v2Geometry.e (w .finalBatch) = fb.toG)
    (hz : ∀ j : Fin 21, zNode (ord j).1 = z j) :
    Cube.evaluate 6 (orderedLastWeight v2Geometry (Payment.Pin3.completeAir s v2Geometry)
      Record.excluded w ord) (fun i => (r i).toG) =
      (orderedLastWeightEvalG10 x t0 t1 t2 inv0 inv1 inv2 kappa a0 a1 rho fb z r).toG := by
  unfold orderedLastWeight orderedLastWeightEvalG10
  rw [cube_evaluate_add, cube_evaluate_smul, hfb,
    orderedQueryEvalG10_toG s w ord z rho r hz hrho, gAdd_toG, gMul_toG]
  congr 1
  unfold IOP.folded IOP.weights IOP.combined
  rw [ha0, ha1]
  let xw : Fin 10 → F := w .masked
  let tw : Triple F := points v2Geometry Record.excluded w
  let vec : Fin 8 → IOP.Row → G := fun k row =>
    Fin.cons (α := fun _ => G) ((Payment.Pin3.completeAir s v2Geometry).inactive row)
      (fun j => (Payment.Pin3.completeAir s v2Geometry).weight xw tw j row) k
  have hpts : (fun row : IOP.Row =>
      (Polynomial.ofFn 8 (Fin.cons
        ((Payment.Pin3.completeAir s v2Geometry).inactive row)
        (fun j => (Payment.Pin3.completeAir s v2Geometry).weight xw tw j row))).eval (v2Geometry.e (w .kappa))) =
      fun row : IOP.Row => ∑ k : Fin 8, (kappa.toG ^ k.val) • vec k row := by
    funext row
    rw [eval_ofFn_sum, hkap]
    refine Finset.sum_congr rfl fun k _ => by simp [vec, smul_eq_mul, mul_comm]
  change Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (fun row : IOP.Row =>
      (Polynomial.ofFn 8 (Fin.cons
        ((Payment.Pin3.completeAir s v2Geometry).inactive row)
        (fun j => (Payment.Pin3.completeAir s v2Geometry).weight xw tw j row))).eval (v2Geometry.e (w .kappa)))))
    (fun i => (r i).toG) = _
  rw [hpts]
  let dvec : Fin 8 → Fin (2 ^ 6) → G := fun k => IOP.dual a1.toG (IOP.dual a0.toG (vec k))
  have hd : IOP.dual a1.toG (IOP.dual a0.toG (fun row : IOP.Row => ∑ k : Fin 8, (kappa.toG ^ k.val) • vec k row)) =
      fun t : Fin (2 ^ 6) => ∑ k : Fin 8, kappa.toG ^ k.val * dvec k t := by
    rw [dual_sum, dual_sum]
    funext t
    refine Finset.sum_congr rfl fun k _ => by
      change IOP.dual a1.toG (IOP.dual a0.toG ((kappa.toG ^ k.val) • vec k)) t = _
      rw [dual_smul, dual_smul]
      rfl
  rw [hd, cube_evaluate_sum_mul]
  dsimp only [dvec]
  rw [Fin.sum_univ_eight]
  have hx' : xw = fun i => (x i).toF := funext hx
  have h0 : Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (vec 0))) (fun i => (r i).toG) =
      (inactiveEvalG10 a0 a1 r).toG := inactiveEvalG10_toG a0 a1 r
  have h1 : Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (vec 1))) (fun i => (r i).toG) =
      (semWeightEvalG10 x 0 a0 a1 r).toG := by
    change Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row => (Payment.Pin3.completeAir s v2Geometry).weight xw tw 0 row))) _ = _
    rw [hx']; exact semWeightEvalG10_toG x 0 (by decide) a0 a1 r
  have h2 : Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (vec 2))) (fun i => (r i).toG) =
      (semWeightEvalG10 x 1 a0 a1 r).toG := by
    change Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row => (Payment.Pin3.completeAir s v2Geometry).weight xw tw 1 row))) _ = _
    rw [hx']; exact semWeightEvalG10_toG x 1 (by decide) a0 a1 r
  have h3 : Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (vec 3))) (fun i => (r i).toG) =
      (semWeightEvalG10 x 2 a0 a1 r).toG := by
    change Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row => (Payment.Pin3.completeAir s v2Geometry).weight xw tw 2 row))) _ = _
    rw [hx']; exact semWeightEvalG10_toG x 2 (by decide) a0 a1 r
  have h4 : Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (vec 4))) (fun i => (r i).toG) =
      (maskWeightEvalG10 x a0 a1 r).toG := by
    change Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row => (Payment.Pin3.completeAir s v2Geometry).weight xw tw 3 row))) _ = _
    rw [hx']; exact maskWeightEvalG10_toG x a0 a1 r
  have h5 : Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (vec 5))) (fun i => (r i).toG) =
      (oodWeightEvalG10 t0 inv0 a0 a1 r).toG := by
    change Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row => (Payment.Pin3.completeAir s v2Geometry).weight xw tw 4 row))) _ = _
    dsimp only [tw]; rw [ht]; exact oodWeightEvalG10_toG t0 inv0 hinv0 a0 a1 r
  have h6 : Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (vec 6))) (fun i => (r i).toG) =
      (oodWeightEvalG10 t1 inv1 a0 a1 r).toG := by
    change Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row => (Payment.Pin3.completeAir s v2Geometry).weight xw tw 5 row))) _ = _
    dsimp only [tw]; rw [ht]; exact oodWeightEvalG10_toG t1 inv1 hinv1 a0 a1 r
  have h7 : Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG (vec 7))) (fun i => (r i).toG) =
      (oodWeightEvalG10 t2 inv2 a0 a1 r).toG := by
    change Cube.evaluate 6 (IOP.dual a1.toG (IOP.dual a0.toG
      (fun row => (Payment.Pin3.completeAir s v2Geometry).weight xw tw 6 row))) _ = _
    dsimp only [tw]; rw [ht]; exact oodWeightEvalG10_toG t2 inv2 hinv2 a0 a1 r
  simp only [h0, h1, h2, h3, h4, h5, h6, h7,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl,
    gEval, gAdd_toG, gMul_toG, G10.toG_zero]
  ring

#print axioms inactiveEvalG10_toG
#print axioms semWeightEvalG10_toG
#print axioms maskWeightEvalG10_toG
#print axioms oodWeightEvalG10_toG
#print axioms queryWeightEvalG10_toG
#print axioms orderedQueryEvalG10_toG
#print axioms cube_eval_orderedLastWeight
end V2Model.D1Replay
