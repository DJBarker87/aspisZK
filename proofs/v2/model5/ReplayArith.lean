import model5.ReplayNodes

/-!
# Frozen PIN-3 Withdrawal Computable Field Arithmetic, Claims, and Opening Checks

Establishes:
1. Pure-`Nat` computable `F5N` / `G10N` field arithmetic modulo `p = 2^31 - 1` with exact
   ring-homomorphism bridges `F5N.toF : F5N → F` and `G10N.toG : G10N → G`.
2. Direct `Payload.word` / `readF` / `readG` / `decodeFAt` / `decodeGAt` / `Payload.decode`
   decoders on `Withdrawal.packed` blobs and `bodies Withdrawal.view.1`.
3. `withdrawal_distinct`: pairwise distinctness of the 3 OOD points.
4. `withdrawal_claim0`: `readG claimsBytes.data 0 = secondOut ...`.
5. `withdrawal_claim1`: `readG claimsBytes.data 1 = orderedQueryClaim ...`.
6. `withdrawal_check`: `(orderedResidual Withdrawal.order (left ...)).eval (rho ...) = 0`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.Replay

open Polynomial Finset
open V2 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost2 V2.Refine.Fwd8 V2Model V2Model.Withdrawal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

attribute [local irreducible] Withdrawal.view

/-! ### 1. Pure-`Nat` computable `F5N` and `G10N` arithmetic -/

def pNat : ℕ := 2147483647
def inv4Nat : ℕ := 536870912

theorem pNat_eq : pNat = p := by unfold pNat p; decide
theorem inv4Nat_mul : (4 * inv4Nat) % pNat = 1 := by decide
theorem inv4_eq_cast : (4 : M)⁻¹ = (inv4Nat : M) := by
  apply inv_eq_of_mul_eq_one_right
  have h := congrArg (fun n : ℕ => (n : M)) inv4Nat_mul
  rw [pNat_eq, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  exact h

def mAddN (a b : ℕ) : ℕ := (a + b) % pNat
def mSubN (a b : ℕ) : ℕ := (a + pNat - b % pNat) % pNat
def mMulN (a b : ℕ) : ℕ := (a * b) % pNat

theorem mAddN_cast (a b : ℕ) : (mAddN a b : M) = (a : M) + (b : M) := by
  unfold mAddN; rw [pNat_eq, ZMod.natCast_mod, Nat.cast_add]

theorem mSubN_cast (a b : ℕ) : (mSubN a b : M) = (a : M) - (b : M) := by
  unfold mSubN
  have hle : b % p ≤ a + p := by have := Nat.mod_lt b (by unfold p; decide : 0 < p); omega
  have heq : (a + pNat - b % pNat) % pNat = (a + p - b % p) % p := by rw [pNat_eq]
  rw [heq, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]

theorem mMulN_cast (a b : ℕ) : (mMulN a b : M) = (a : M) * (b : M) := by
  unfold mMulN; rw [pNat_eq, ZMod.natCast_mod, Nat.cast_mul]

structure F5N where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  deriving DecidableEq, Repr

structure G10N where
  lo : F5N
  hi : F5N
  deriving DecidableEq, Repr

namespace F5N

def zero : F5N := ⟨0, 0, 0, 0, 0⟩
def one : F5N := ⟨1, 0, 0, 0, 0⟩
def alpha : F5N := ⟨0, 1, 0, 0, 0⟩
def ofM (x : ℕ) : F5N := ⟨x % pNat, 0, 0, 0, 0⟩

def toF5 (a : F5N) : F5 :=
  ⟨(a.c0 : M), (a.c1 : M), (a.c2 : M), (a.c3 : M), (a.c4 : M)⟩

def toF (a : F5N) : F := a.toF5.toF

def add (a b : F5N) : F5N :=
  ⟨mAddN a.c0 b.c0, mAddN a.c1 b.c1, mAddN a.c2 b.c2, mAddN a.c3 b.c3, mAddN a.c4 b.c4⟩

def sub (a b : F5N) : F5N :=
  ⟨mSubN a.c0 b.c0, mSubN a.c1 b.c1, mSubN a.c2 b.c2, mSubN a.c3 b.c3, mSubN a.c4 b.c4⟩

def mulM (s : ℕ) (a : F5N) : F5N :=
  let s' := s % pNat
  ⟨mMulN s' a.c0, mMulN s' a.c1, mMulN s' a.c2, mMulN s' a.c3, mMulN s' a.c4⟩

def mul (a b : F5N) : F5N :=
  let d0 := (a.c0 * b.c0) % pNat
  let d1 := (a.c0 * b.c1 + a.c1 * b.c0) % pNat
  let d2 := (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % pNat
  let d3 := (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) % pNat
  let d4 := (a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0) % pNat
  let d5 := (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1) % pNat
  let d6 := (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2) % pNat
  let d7 := (a.c3 * b.c4 + a.c4 * b.c3) % pNat
  let d8 := (a.c4 * b.c4) % pNat
  ⟨(d0 + 6 * d5) % pNat,
   (d1 + d5 + 6 * d6) % pNat,
   (d2 + d6 + 6 * d7) % pNat,
   (d3 + d7 + 6 * d8) % pNat,
   (d4 + d8) % pNat⟩

def pow (a : F5N) : ℕ → F5N
  | 0 => one
  | n + 1 => mul (pow a n) a

def pow5 (a : F5N) : F5N :=
  let a2 := mul a a
  let a4 := mul a2 a2
  mul a4 a

theorem toF_zero : zero.toF = 0 := by simp [toF, toF5, zero, F5.toF]
theorem toF_one : one.toF = 1 := by simp [toF, toF5, one, F5.toF]
theorem toF_alpha : alpha.toF = AdjoinRoot.root quintic := by simp [toF, toF5, alpha, F5.toF]; rfl

theorem toF_ofM (x : ℕ) : (ofM x).toF = algebraMap M F (x : M) := by
  simp [toF, toF5, ofM, F5.toF, pNat_eq, ZMod.natCast_mod]

theorem toF_add (a b : F5N) : (add a b).toF = a.toF + b.toF := by
  have h : (add a b).toF5 = (F5.addM a.toF5 b.toF5).val := by
    simp only [add, toF5, F5.addM, CostM.mAdd, CostM.bind_val, CostM.mk_pure_val, mAddN_cast]
  rw [toF, h, F5.toF_addM]; rfl

theorem toF_sub (a b : F5N) : (sub a b).toF = a.toF - b.toF := by
  have h : (sub a b).toF5 = (F5.subM a.toF5 b.toF5).val := by
    simp only [sub, toF5, F5.subM, CostM.mSub, CostM.bind_val, CostM.mk_pure_val, mSubN_cast]
  rw [toF, h, F5.toF_subM]; rfl

theorem toF_mulM (s : ℕ) (a : F5N) : (mulM s a).toF = algebraMap M F (s : M) * a.toF := by
  have h : (mulM s a).toF5 = (F5.mulMM (s : M) a.toF5).val := by
    simp only [mulM, toF5, F5.mulMM, CostM.mMul, CostM.bind_val, CostM.mk_pure_val, mMulN_cast,
      pNat_eq, ZMod.natCast_mod]
  rw [toF, h, F5.toF_mulMM]; rfl

theorem toF_mul (a b : F5N) : (mul a b).toF = a.toF * b.toF := by
  have h : (mul a b).toF5 = (F5.mulM a.toF5 b.toF5).val := by
    simp only [mul, toF5, F5.mulM, CostM.mMul, CostM.mAdd, CostM.bind_val, CostM.mk_pure_val,
      pNat_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    congr 1 <;> ring
  rw [toF, h, F5.toF_mulM]; rfl

theorem toF_pow (a : F5N) (n : ℕ) : (pow a n).toF = a.toF ^ n := by
  induction n with
  | zero => exact toF_one
  | succ n ih => rw [pow, toF_mul, ih, pow_succ]

theorem toF_pow5 (a : F5N) : (pow5 a).toF = a.toF ^ 5 := by
  unfold pow5; rw [toF_mul, toF_mul, toF_mul]; ring

def horner (cs : List F5N) (x : F5N) : F5N :=
  cs.foldr (fun c acc => add c (mul x acc)) zero

theorem toF_horner (cs : List F5N) (x : F5N) :
    (horner cs x).toF = ∑ i ∈ Finset.range cs.length, (cs.getD i zero).toF * x.toF ^ i := by
  induction cs with
  | nil => simp [horner, toF_zero]
  | cons c rest ih =>
    simp only [horner, List.foldr_cons, toF_add, toF_mul]
    rw [show rest.foldr (fun c acc => add c (mul x acc)) zero = horner rest x from rfl, ih]
    rw [List.length_cons, Finset.sum_range_succ', pow_zero, mul_one, List.getD_cons_zero,
      Finset.mul_sum, add_comm]
    refine congrArg (· + c.toF) (Finset.sum_congr rfl fun i _ => ?_)
    rw [List.getD_cons_succ, pow_succ']; ring

theorem toF_ofFn_eval {n : ℕ} (f : Fin n → F5N) (x : F5N) :
    (Polynomial.ofFn n (fun i => (f i).toF)).eval x.toF =
      (horner (List.ofFn f) x).toF := by
  rw [toF_horner, List.length_ofFn, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro i _
  simp only [Polynomial.eval_monomial, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some, Fin.eta]

def sumList (xs : List F5N) : F5N := xs.foldl add zero

theorem toF_sumList_init (init : F5N) (xs : List F5N) :
    (xs.foldl add init).toF = init.toF + (xs.map toF).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toF_add]
    ring

theorem toF_sumList (xs : List F5N) : (sumList xs).toF = (xs.map toF).sum := by
  unfold sumList; rw [toF_sumList_init, toF_zero, zero_add]

theorem toF_sum_fin {n : ℕ} (f : Fin n → F5N) :
    (∑ i : Fin n, (f i).toF) = (sumList (List.ofFn f)).toF := by
  rw [toF_sumList, List.map_ofFn, List.sum_ofFn]; rfl

theorem toF_sum_range (n : ℕ) (f : ℕ → F5N) :
    (∑ i ∈ Finset.range n, (f i).toF) = (sumList ((List.range n).map f)).toF := by
  induction n with
  | zero => simp [sumList, toF_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton]
    unfold sumList at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, toF_add, ih]

def prodList (xs : List F5N) : F5N := xs.foldl mul one

theorem toF_prodList_init (init : F5N) (xs : List F5N) :
    (xs.foldl mul init).toF = init.toF * (xs.map toF).prod := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, toF_mul]
    ring

theorem toF_prodList (xs : List F5N) : (prodList xs).toF = (xs.map toF).prod := by
  unfold prodList; rw [toF_prodList_init, toF_one, one_mul]

theorem toF_prod_fin {n : ℕ} (f : Fin n → F5N) :
    (∏ i : Fin n, (f i).toF) = (prodList (List.ofFn f)).toF := by
  rw [toF_prodList, List.map_ofFn, List.prod_ofFn]; rfl

end F5N

namespace G10N

def zero : G10N := ⟨F5N.zero, F5N.zero⟩
def one : G10N := ⟨F5N.one, F5N.zero⟩
def ofF5 (x : F5N) : G10N := ⟨x, F5N.zero⟩
def ofM (x : ℕ) : G10N := ⟨F5N.ofM x, F5N.zero⟩

def toG10 (a : G10N) : G10 := ⟨a.lo.toF5, a.hi.toF5⟩
def toG (a : G10N) : G := a.toG10.toG

def add (a b : G10N) : G10N := ⟨F5N.add a.lo b.lo, F5N.add a.hi b.hi⟩
def sub (a b : G10N) : G10N := ⟨F5N.sub a.lo b.lo, F5N.sub a.hi b.hi⟩
def mulM (s : ℕ) (a : G10N) : G10N := ⟨F5N.mulM s a.lo, F5N.mulM s a.hi⟩
def mulF5 (s : F5N) (a : G10N) : G10N := ⟨F5N.mul s a.lo, F5N.mul s a.hi⟩
def mul (a b : G10N) : G10N :=
  ⟨F5N.sub (F5N.mul a.lo b.lo) (F5N.mul a.hi b.hi),
   F5N.add (F5N.mul a.lo b.hi) (F5N.mul a.hi b.lo)⟩

def pow (a : G10N) : ℕ → G10N
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem toG_zero : zero.toG = 0 := by
  simp only [toG, toG10, zero, G10.toG]
  change algebraMap F G F5N.zero.toF + algebraMap F G F5N.zero.toF * _ = 0
  rw [F5N.toF_zero, map_zero, zero_mul, add_zero]
theorem toG_one : one.toG = 1 := by
  simp only [toG, toG10, one, G10.toG]
  change algebraMap F G F5N.one.toF + algebraMap F G F5N.zero.toF * _ = 1
  rw [F5N.toF_one, F5N.toF_zero, map_one, map_zero, zero_mul, add_zero]

theorem toG_ofF5 (x : F5N) : (ofF5 x).toG = algebraMap F G x.toF := by
  simp only [toG, toG10, ofF5, G10.toG]
  change algebraMap F G x.toF + algebraMap F G F5N.zero.toF * _ = _
  rw [F5N.toF_zero, map_zero, zero_mul, add_zero]

theorem toG_ofM (x : ℕ) : (ofM x).toG = algebraMap F G (algebraMap M F (x : M)) := by
  change (ofF5 (F5N.ofM x)).toG = _; rw [toG_ofF5, F5N.toF_ofM]

theorem toG_add (a b : G10N) : (add a b).toG = a.toG + b.toG := by
  simp only [toG, toG10, add, G10.toG]
  change algebraMap F G (F5N.add a.lo b.lo).toF + algebraMap F G (F5N.add a.hi b.hi).toF * _ =
    (algebraMap F G a.lo.toF + algebraMap F G a.hi.toF * _) +
    (algebraMap F G b.lo.toF + algebraMap F G b.hi.toF * _)
  rw [F5N.toF_add, F5N.toF_add, map_add, map_add]; ring

theorem toG_sub (a b : G10N) : (sub a b).toG = a.toG - b.toG := by
  simp only [toG, toG10, sub, G10.toG]
  change algebraMap F G (F5N.sub a.lo b.lo).toF + algebraMap F G (F5N.sub a.hi b.hi).toF * _ =
    (algebraMap F G a.lo.toF + algebraMap F G a.hi.toF * _) -
    (algebraMap F G b.lo.toF + algebraMap F G b.hi.toF * _)
  rw [F5N.toF_sub, F5N.toF_sub, map_sub, map_sub]; ring

theorem toG_mulM (s : ℕ) (a : G10N) : (mulM s a).toG = algebraMap F G (algebraMap M F (s : M)) * a.toG := by
  simp only [toG, toG10, mulM, G10.toG]
  change algebraMap F G (F5N.mulM s a.lo).toF + algebraMap F G (F5N.mulM s a.hi).toF * _ =
    algebraMap F G (algebraMap M F (s : M)) * (algebraMap F G a.lo.toF + algebraMap F G a.hi.toF * _)
  rw [F5N.toF_mulM, F5N.toF_mulM, map_mul, map_mul]; ring

theorem toG_mulF5 (s : F5N) (a : G10N) : (mulF5 s a).toG = algebraMap F G s.toF * a.toG := by
  simp only [toG, toG10, mulF5, G10.toG]
  change algebraMap F G (F5N.mul s a.lo).toF + algebraMap F G (F5N.mul s a.hi).toF * _ =
    algebraMap F G s.toF * (algebraMap F G a.lo.toF + algebraMap F G a.hi.toF * _)
  rw [F5N.toF_mul, F5N.toF_mul, map_mul, map_mul]; ring

theorem toG_mul (a b : G10N) : (mul a b).toG = a.toG * b.toG := by
  change (mul a b).toG10.toG = a.toG10.toG * b.toG10.toG
  rw [← G10.toG_mulM a.toG10 b.toG10]
  apply congrArg G10.toG
  simp only [toG10, mul, G10.mulM, CostM.bind_val, CostM.mk_pure_val]
  congr 1
  · apply F5.toF_injective
    change (F5N.sub (F5N.mul a.lo b.lo) (F5N.mul a.hi b.hi)).toF = _
    rw [F5N.toF_sub, F5N.toF_mul, F5N.toF_mul, F5.toF_subM, F5.toF_mulM, F5.toF_mulM]; rfl
  · apply F5.toF_injective
    change (F5N.add (F5N.mul a.lo b.hi) (F5N.mul a.hi b.lo)).toF = _
    rw [F5N.toF_add, F5N.toF_mul, F5N.toF_mul, F5.toF_addM, F5.toF_mulM, F5.toF_mulM]; rfl

theorem toG_pow (a : G10N) (n : ℕ) : (pow a n).toG = a.toG ^ n := by
  induction n with
  | zero => exact toG_one
  | succ n ih => rw [pow, toG_mul, ih, pow_succ]

def horner (cs : List G10N) (x : G10N) : G10N :=
  cs.foldr (fun c acc => add c (mul x acc)) zero

theorem toG_horner (cs : List G10N) (x : G10N) :
    (horner cs x).toG = ∑ i ∈ Finset.range cs.length, (cs.getD i zero).toG * x.toG ^ i := by
  induction cs with
  | nil => simp [horner, toG_zero]
  | cons c rest ih =>
    simp only [horner, List.foldr_cons, toG_add, toG_mul]
    rw [show rest.foldr (fun c acc => add c (mul x acc)) zero = horner rest x from rfl, ih]
    rw [List.length_cons, Finset.sum_range_succ', pow_zero, mul_one, List.getD_cons_zero,
      Finset.mul_sum, add_comm]
    refine congrArg (· + c.toG) (Finset.sum_congr rfl fun i _ => ?_)
    rw [List.getD_cons_succ, pow_succ']; ring

theorem toG_ofFn_eval {n : ℕ} (f : Fin n → G10N) (x : G10N) :
    (Polynomial.ofFn n (fun i => (f i).toG)).eval x.toG =
      (horner (List.ofFn f) x).toG := by
  rw [toG_horner, List.length_ofFn, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro i _
  simp only [Polynomial.eval_monomial, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some, Fin.eta]

def sumList (xs : List G10N) : G10N := xs.foldl add zero

theorem toG_sumList_init (init : G10N) (xs : List G10N) :
    (xs.foldl add init).toG = init.toG + (xs.map toG).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toG_add]
    ring

theorem toG_sumList (xs : List G10N) : (sumList xs).toG = (xs.map toG).sum := by
  unfold sumList; rw [toG_sumList_init, toG_zero, zero_add]

theorem toG_sum_fin {n : ℕ} (f : Fin n → G10N) :
    (∑ i : Fin n, (f i).toG) = (sumList (List.ofFn f)).toG := by
  rw [toG_sumList, List.map_ofFn, List.sum_ofFn]; rfl

def batchN (g : Fin 29 → G10N) (vs : Fin 30 → G10N) : G10N :=
  add (vs 0) (sumList (List.ofFn (fun j : Fin 29 => mul (g j) (vs j.succ))))

theorem toG_batchN (g : Fin 29 → G10N) (vs : Fin 30 → G10N) :
    IOP.batch (fun j => (g j).toG) (fun j => (vs j).toG) = (batchN g vs).toG := by
  unfold IOP.batch batchN
  rw [toG_add, ← toG_sum_fin]
  congr 1; apply Finset.sum_congr rfl; intro j _
  rw [smul_eq_mul, toG_mul]

end G10N

/-! ### 2. Computable `coinF5N` / `coinG10N` and `packed` word/field decoders -/

def f5NOfBaseP (n : ℕ) : F5N :=
  ⟨n % pNat, (n / pNat) % pNat, (n / pNat ^ 2) % pNat, (n / pNat ^ 3) % pNat, (n / pNat ^ 4) % pNat⟩

def coinF5N (s : ℕ) : F5N :=
  f5NOfBaseP ((allOuts.getD s 0) % pNat ^ 5)

def coinG10N (s0 s1 : ℕ) : G10N := ⟨coinF5N s0, coinF5N s1⟩

theorem coinF5N_toF (s : ℕ) : (coinF5N s).toF = (coinF5 s).toF := by
  unfold coinF5N coinF5 f5NOfBaseP f5OfBaseP F5N.toF F5N.toF5
  simp only [pNat_eq]

theorem coinG10N_toG (s0 s1 : ℕ) : (coinG10N s0 s1).toG = (coinG10 s0 s1).toG := by
  unfold coinG10N coinG10 G10N.toG G10N.toG10 G10.toG
  change algebraMap F G (coinF5N s0).toF + algebraMap F G (coinF5N s1).toF * _ =
    algebraMap F G (coinF5 s0).toF + algebraMap F G (coinF5 s1).toF * _
  rw [coinF5N_toF, coinF5N_toF]

def wordN (val off : ℕ) : ℕ := (val >>> (8 * off)) % 2 ^ 32

def readF5N (val off : ℕ) : F5N :=
  ⟨wordN val off % pNat,
   wordN val (off + 4) % pNat,
   wordN val (off + 8) % pNat,
   wordN val (off + 12) % pNat,
   wordN val (off + 16) % pNat⟩

def readG10N (val off : ℕ) : G10N :=
  ⟨readF5N val off, readF5N val (off + 20)⟩

theorem word_packed (len val off : ℕ) (h : off + 4 ≤ len) :
    Payload.word (Withdrawal.packed len val).data off = wordN val off := by
  unfold Payload.word wordN
  rw [getElem?_packed_lt len val off (by omega),
    getElem?_packed_lt len val (off + 1) (by omega),
    getElem?_packed_lt len val (off + 2) (by omega),
    getElem?_packed_lt len val (off + 3) (by omega)]
  simp only [Option.getD_some, Nat.toUInt8, Nat.shiftRight_eq_div_pow]
  have hto : ∀ a : ℕ, (UInt8.ofNat a).toNat = a % 256 := fun _ => rfl
  simp only [hto]
  set q := val / 2 ^ (8 * off)
  have h1 : val / 2 ^ (8 * (off + 1)) = q / 256 := by
    rw [show 8 * (off + 1) = 8 * off + 8 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
  have h2 : val / 2 ^ (8 * (off + 2)) = q / 65536 := by
    rw [show 8 * (off + 2) = 8 * off + 16 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
  have h3 : val / 2 ^ (8 * (off + 3)) = q / 16777216 := by
    rw [show 8 * (off + 3) = 8 * off + 24 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
  rw [h1, h2, h3]
  omega

private theorem quinticBasis_symm_eq_F5 (v : Fin 5 → M) :
    Payload.quinticBasis.symm v = (F5.ofVec v).toF := by
  apply Payload.quinticBasis.injective
  rw [Equiv.apply_symm_apply]
  funext j
  have h1 : Payload.quinticBasis (F5.ofVec v).toF j = (F5.fromF (F5.ofVec v).toF).toVec j := by
    fin_cases j <;> rfl
  rw [h1, F5.fromF_toF, F5.toVec_ofVec]

theorem decodeFAt_packed (len val off : ℕ) (h : off + 20 ≤ len) :
    Geom.decodeFAt (Withdrawal.packed len val).data off = (readF5N val off).toF := by
  unfold Geom.decodeFAt
  rw [quinticBasis_symm_eq_F5]
  apply congrArg F5.toF
  unfold F5.ofVec readF5N F5N.toF5
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, Nat.mul_zero, Nat.add_zero, Nat.reduceMul,
    word_packed len val off (by omega),
    word_packed len val (off + 4) (by omega),
    word_packed len val (off + 8) (by omega),
    word_packed len val (off + 12) (by omega),
    word_packed len val (off + 16) (by omega),
    pNat_eq, ZMod.natCast_mod]

theorem decodeGAt_packed (len val off : ℕ) (h : off + 40 ≤ len) :
    Geom.decodeGAt (Withdrawal.packed len val).data off = (readG10N val off).toG := by
  rw [← decodeG10M_toG]
  unfold decodeG10M readG10N G10N.toG G10N.toG10
  simp only [CostM.bind_val, CostM.mk_pure_val]
  have h0 : (decodeF5M (Withdrawal.packed len val).data off).val.toF = (readF5N val off).toF :=
    (decodeF5M_toF _ _).trans (decodeFAt_packed len val off (by omega))
  have h1 : (decodeF5M (Withdrawal.packed len val).data (off + 20)).val.toF = (readF5N val (off + 20)).toF :=
    (decodeF5M_toF _ _).trans (decodeFAt_packed len val (off + 20) (by omega))
  rw [F5.toF_injective h0, F5.toF_injective h1]

theorem readF_packed (len val i : ℕ) (h : 20 * i + 20 ≤ len) :
    Sequential.readF (Withdrawal.packed len val).data i = (readF5N val (20 * i)).toF := by
  change Geom.decodeFAt (Withdrawal.packed len val).data (20 * i) = _
  exact decodeFAt_packed len val (20 * i) h

theorem readG_packed (len val i : ℕ) (h : 40 * i + 40 ≤ len) :
    Sequential.readG (Withdrawal.packed len val).data i = (readG10N val (40 * i)).toG := by
  change Geom.decodeGAt (Withdrawal.packed len val).data (40 * i) = _
  exact decodeGAt_packed len val (40 * i) h

theorem payload_decode_packed (len val : ℕ) (h : 2560 ≤ len) (i : Tail) :
    Payload.decode (Withdrawal.packed len val).data i = (readG10N val (40 * i.val)).toG := by
  change Sequential.readG (Withdrawal.packed len val).data i.val = _
  exact readG_packed len val i.val (by have := i.isLt; omega)

/-! ### 3. Bound transcript bodies and shorthand `wClaim` / `wMsg` -/

theorem body_eq_packed (r : ℕ) (tag : Bytes) (n : ℕ) (hr : r ∈ rows)
    (hsh : shape r = some (tag, n)) (hact : (stageOf r).2 < arity (stageOf r).1) :
    bodies Withdrawal.view.1 (Run.script withdrawalRecorded) (stageOf r).1 (stageOf r).2 =
      (Withdrawal.packed n (piecesValNat r n)).data :=
  (Sequential.boundBody Withdrawal.view.1 (Run.script withdrawalRecorded) proofBytes claimsBytes.data
    counters (Run.publicBytes pay envelope) _ withdrawalParseProof_eq r tag n hr hsh hact).trans
    (pieces_eq_packed r tag n hr hsh)

abbrev wAtt : Attempt v2Geometry 1287 := att withdrawalLeaves
abbrev wClaim : Claim v2Geometry 1287 := scaledClaim v2Geometry v2ScaledLayout Withdrawal.view.1 wAtt
abbrev wMsg : Messages M F G := scaledFill v2ScaledLayout wClaim.messages withdrawalLeaves

theorem body_eta : bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .eta 0 =
    (Withdrawal.packed 20 (piecesValNat 16 20)).data :=
  body_eq_packed 16 [2] 20 (by decide) rfl (by decide)

theorem body_masked (j : Fin 10) : bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .masked j.val =
    (Withdrawal.packed 540 (piecesValNat (17 + j.val) 540)).data := by
  have hst : stageOf (17 + j.val) = (.masked, j.val) := by fin_cases j <;> decide
  have h := body_eq_packed (17 + j.val) [2] 540 (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by rw [hst]; exact j.isLt)
  rwa [hst] at h

theorem body_ood : bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .ood 0 =
    (Withdrawal.packed 2400 (piecesValNat 27 2400)).data :=
  body_eq_packed 27 [3] 2400 (by decide) rfl (by decide)

theorem body_affineBatch : bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .affineBatch 0 =
    (Withdrawal.packed 1800 (piecesValNat 30 1800)).data :=
  body_eq_packed 30 [] 1800 (by decide) rfl (by decide)

theorem body_kappa : bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .kappa 0 =
    (Withdrawal.packed 40 (piecesValNat 31 40)).data :=
  body_eq_packed 31 [] 40 (by decide) rfl (by decide)

theorem body_fold0 : bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .fold₀ 0 =
    (Withdrawal.packed 240 (piecesValNat 32 240)).data :=
  body_eq_packed 32 [] 240 (by decide) rfl (by decide)

theorem body_fold1 : bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .fold₁ 0 =
    (Withdrawal.packed 272 (piecesValNat 33 272)).data :=
  body_eq_packed 33 [] 272 (by decide) rfl (by decide)

private theorem piecesValNat_33_lt : piecesValNat 33 272 >>> 256 < 2 ^ (8 * 240) := by decide +kernel

theorem body_fold1_drop32 : (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .fold₁ 0).drop 32 =
    (Withdrawal.packed 240 (piecesValNat 33 272 >>> 256)).data := by
  rw [body_fold1]
  have h := slice_packed 272 (piecesValNat 33 272) 32 240 (by decide)
  unfold slice at h
  rw [List.take_of_length_le (by rw [List.length_drop, (Withdrawal.packed 272 _).size])] at h
  rw [show 8 * 32 = 256 by decide, Nat.mod_eq_of_lt piecesValNat_33_lt] at h
  exact h

theorem body_queries : bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .queries 0 =
    (Withdrawal.packed 2560 (piecesValNat 34 2560)).data :=
  body_eq_packed 34 [] 2560 (by decide) rfl (by decide)

theorem body_finalBatch : bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .finalBatch 0 =
    claimsBytes.data :=
  Sequential.claimBytes Withdrawal.view.1 (Run.script withdrawalRecorded) proofBytes claimsBytes.data
    counters (Run.publicBytes pay envelope) _ withdrawalParseProof_eq

theorem body_finalRounds (j : Fin 6) :
    bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .finalRounds j.val =
      (Withdrawal.packed 80 (piecesValNat (50 + j.val) 80)).data := by
  have hst : stageOf (50 + j.val) = (.finalRounds, j.val) := by fin_cases j <;> decide
  have h := body_eq_packed (50 + j.val) [] 80 (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by rw [hst]; exact j.isLt)
  rwa [hst] at h

/-! ### 4. Proof 1: `withdrawal_distinct` (pairwise distinct OOD points) -/

theorem withdrawal_distinct :
    let o := points v2Geometry Record.excluded wAtt.w
    o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2 := by
  dsimp only [points]
  rw [w_ood]
  change (coinF5 83).toF ≠ (coinF5 84).toF ∧ (coinF5 83).toF ≠ (coinF5 85).toF ∧
    (coinF5 84).toF ≠ (coinF5 85).toF
  have h : coinF5 83 ≠ coinF5 84 ∧ coinF5 83 ≠ coinF5 85 ∧ coinF5 84 ≠ coinF5 85 := by decide +kernel
  exact ⟨fun e => h.1 (F5.toF_injective e), fun e => h.2.1 (F5.toF_injective e),
    fun e => h.2.2 (F5.toF_injective e)⟩

/-! ### 5. Proof 2: `withdrawal_claim0` (`readG claims 0 = secondOut`) -/

def wAnsN (i : Fin 7) (c : Fin 30) : F5N :=
  if i.val < 4 then readF5N (piecesValNat 27 2400) (20 * (30 * i.val + c.val))
  else readF5N (piecesValNat 30 1800) (20 * (30 * (i.val - 4) + c.val))

theorem wAns_eq (i : Fin 7) (c : Fin 30) :
    wClaim.messages.answers i c = (wAnsN i c).toF := by
  change Sequential.readAnswers
    (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .ood 0)
    (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .affineBatch 0) i c = _
  rw [body_ood, body_affineBatch]
  unfold Sequential.readAnswers wAnsN
  split
  · exact readF_packed 2400 _ _ (by have := c.isLt; omega)
  · exact readF_packed 1800 _ _ (by have := i.isLt; have := c.isLt; omega)

def wAffineN (j : Fin 29) : G10N := coinG10N (89 + 2 * j.val) (89 + 2 * j.val + 1)

theorem wAffine_eq (j : Fin 29) : (wAtt.w .affineBatch : Fin 29 → G) j = (wAffineN j).toG := by
  rw [w_affineBatch, ← coinG10N_toG]; rfl

def firstClaimN : G10N :=
  let c0 := readG10N (piecesValNat 31 40) 0
  let cs : List G10N := c0 :: List.ofFn fun i : Fin 7 =>
    G10N.batchN wAffineN (fun c => G10N.ofF5 (wAnsN i c))
  G10N.horner cs (G10N.ofF5 (coinF5N 149))

theorem firstClaim_eq :
    Sequential.firstClaim v2Geometry ⟨bodies Withdrawal.view.1 (Run.script withdrawalRecorded), withdrawalLeaves, wAtt.w⟩ =
      firstClaimN.toG := by
  unfold Sequential.firstClaim firstClaimN IOP.combined
  dsimp only
  rw [body_kappa, w_kappa, v2Geometry_e_eq, ← coinF5N_toF 149, ← G10N.toG_ofF5]
  have hc0 : Sequential.readG (Withdrawal.packed 40 (piecesValNat 31 40)).data 0 =
      (readG10N (piecesValNat 31 40) 0).toG := readG_packed 40 _ 0 (by decide)
  have hci (i : Fin 7) :
      IOP.batch (wAtt.w .affineBatch : Coeff G)
        (fun j => algebraMap F G (Sequential.readAnswers
          (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .ood 0)
          (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .affineBatch 0) i j)) =
      (G10N.batchN wAffineN (fun c => G10N.ofF5 (wAnsN i c))).toG := by
    have ha : (fun j : Fin 30 => algebraMap F G (Sequential.readAnswers
        (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .ood 0)
        (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .affineBatch 0) i j)) =
        (fun j : Fin 30 => (G10N.ofF5 (wAnsN i j)).toG) := by
      funext j; rw [G10N.toG_ofF5]; exact congrArg (algebraMap F G) (wAns_eq i j)
    rw [ha, show (wAtt.w .affineBatch : Fin 29 → G) = fun j => (wAffineN j).toG from funext wAffine_eq]
    exact G10N.toG_batchN wAffineN _
  let f : Fin 8 → G10N := Fin.cons (readG10N (piecesValNat 31 40) 0)
    (fun i : Fin 7 => G10N.batchN wAffineN (fun c => G10N.ofF5 (wAnsN i c)))
  have hfn : Fin.cons (Sequential.readG (Withdrawal.packed 40 (piecesValNat 31 40)).data 0)
      (fun i : Fin 7 => IOP.batch (wAtt.w .affineBatch : Coeff G)
        (fun j => algebraMap F G (Sequential.readAnswers
          (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .ood 0)
          (bodies Withdrawal.view.1 (Run.script withdrawalRecorded) .affineBatch 0) i j))) =
      fun k : Fin 8 => (f k).toG := by
    funext k; refine Fin.cases ?_ ?_ k
    · simpa [f] using hc0
    · intro i; simpa [f] using hci i
  rw [hfn, G10N.toG_ofFn_eval]
  rfl

def foldRoundEvalN (val : ℕ) (b x : G10N) : G10N :=
  let c0 := readG10N val 0
  let c1 := readG10N val 40
  let c2 := readG10N val 80
  let c3 := readG10N val 120
  let c4 := G10N.sub (G10N.mulM inv4Nat b) c0
  let c5 := readG10N val 160
  let c6 := readG10N val 200
  G10N.horner [c0, c1, c2, c3, c4, c5, c6] x

theorem foldRound_eval_packed (val : ℕ) (b x : G10N) :
    (Sequential.foldRound (Withdrawal.packed 240 val).data b.toG).val.eval x.toG =
      (foldRoundEvalN val b x).toG := by
  unfold Sequential.foldRound foldRoundEvalN
  dsimp only
  have h4inv : b.toG / (4 : G) = (G10N.mulM inv4Nat b).toG := by
    rw [div_eq_mul_inv, G10N.toG_mulM, mul_comm]
    congr 1
    have h : algebraMap F G (algebraMap M F (inv4Nat : M)) = (4 : G)⁻¹ := by
      rw [← inv4_eq_cast, map_inv₀, map_inv₀, map_ofNat, map_ofNat]
    exact h.symm
  let f : Fin 7 → G10N := fun j =>
    match j.val with
    | 0 => readG10N val 0
    | 1 => readG10N val 40
    | 2 => readG10N val 80
    | 3 => readG10N val 120
    | 4 => G10N.sub (G10N.mulM inv4Nat b) (readG10N val 0)
    | 5 => readG10N val 160
    | _ => readG10N val 200
  have hf : (fun j : Fin 7 =>
      if j.val < 4 then Sequential.readG (Withdrawal.packed 240 val).data j.val
      else if j.val = 4 then b.toG / 4 - Sequential.readG (Withdrawal.packed 240 val).data 0
      else Sequential.readG (Withdrawal.packed 240 val).data (j.val - 1)) =
      fun j : Fin 7 => (f j).toG := by
    funext j; fin_cases j
    · simpa [f] using readG_packed 240 val 0 (by decide)
    · simpa [f] using readG_packed 240 val 1 (by decide)
    · simpa [f] using readG_packed 240 val 2 (by decide)
    · simpa [f] using readG_packed 240 val 3 (by decide)
    · simp only [f, show ¬ (4 : ℕ) < 4 by decide, ↓reduceIte, G10N.toG_sub, h4inv]
      rw [readG_packed 240 val 0 (by decide)]
    · simpa [f] using readG_packed 240 val 4 (by decide)
    · simpa [f] using readG_packed 240 val 5 (by decide)
  rw [hf, G10N.toG_ofFn_eval]
  rfl

def firstOutN : G10N := foldRoundEvalN (piecesValNat 32 240) firstClaimN (coinG10N 152 153)
def secondOutN : G10N := foldRoundEvalN (piecesValNat 33 272 >>> 256) firstOutN (coinG10N 156 157)

private theorem claim0_check : readG10N claimsValNat 0 = secondOutN := by decide +kernel

theorem withdrawal_claim0 :
    Sequential.readG claimsBytes.data 0 =
      secondOut v2Geometry Record.excluded wClaim.messages wAtt.w := by
  rw [claimsBytes_eq_packed, readG_packed 80 claimsValNat 0 (by decide), claim0_check]
  unfold secondOut secondOutN
  change _ = (Sequential.secondPoly v2Geometry
    ⟨bodies Withdrawal.view.1 (Run.script withdrawalRecorded), withdrawalLeaves, wAtt.w⟩).val.eval (show G from wAtt.w .fold₁)
  unfold Sequential.secondPoly
  dsimp only
  rw [body_fold1_drop32, w_fold1, ← coinG10N_toG 156 157]
  have hfo : (Sequential.firstPoly v2Geometry
      ⟨bodies Withdrawal.view.1 (Run.script withdrawalRecorded), withdrawalLeaves, wAtt.w⟩).val.eval (show G from wAtt.w .fold₀) =
      firstOutN.toG := by
    unfold Sequential.firstPoly firstOutN
    dsimp only
    rw [body_fold0, w_fold0, ← coinG10N_toG 152 153, firstClaim_eq]
    exact foldRound_eval_packed _ _ _
  rw [hfo]
  exact (foldRound_eval_packed _ _ _).symm

/-! ### 6. Proof 3: `withdrawal_claim1` (`readG claims 1 = orderedQueryClaim`) -/

def hintN (j k : ℕ) : ℕ := sliceChunksVal suffixChunks (32512 + 20 * j + 4 * k) 4

private theorem hintN_lt_2pow32 :
    (List.range 21).all (fun j => (List.range 5).all (fun k => decide (hintN j k < 2 ^ 32))) = true := by
  decide +kernel

theorem inv_divisor_eq_hintN (j : Fin 21) (k : Fin 5) :
    (divisor (Withdrawal.order j) k)⁻¹ = (hintN j.val k.val : M) := by
  have hh := (withdrawalHints j k).2
  have hs : hint proofBytes j k = hintN j.val k.val := by
    unfold hint hintN Payload.word
    have hoff : 64952 + 20 * j.val + 4 * k.val - 32440 = 32512 + 20 * j.val + 4 * k.val := by omega
    have hslice : slice proofBytes (64952 + 20 * j.val + 4 * k.val) 4 =
        (Withdrawal.packed 4 (sliceChunksVal suffixChunks (32512 + 20 * j.val + 4 * k.val) 4)).data := by
      rw [← hoff]; exact slice_proofBytes_suffix _ 4 (by omega) (by omega)
    have hget : ∀ r < 4, proofBytes[64952 + 20 * j.val + 4 * k.val + r]? =
        (Withdrawal.packed 4 (sliceChunksVal suffixChunks (32512 + 20 * j.val + 4 * k.val) 4)).data[r]? := by
      intro r hr; have hg := congrArg (fun l => l[r]?) hslice
      unfold slice at hg; rw [List.getElem?_take_of_lt hr, List.getElem?_drop] at hg; exact hg
    have h0 : proofBytes[64952 + 20 * j.val + 4 * k.val]? =
        (Withdrawal.packed 4 (sliceChunksVal suffixChunks (32512 + 20 * j.val + 4 * k.val) 4)).data[0]? := by
      simpa only [Nat.add_zero] using hget 0 (by decide)
    rw [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
    have hlt : sliceChunksVal suffixChunks (32512 + 20 * j.val + 4 * k.val) 4 < 2 ^ 32 :=
      of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp hintN_lt_2pow32 j.val (List.mem_range.mpr j.isLt))
        k.val (List.mem_range.mpr k.isLt))
    refine (word_packed 4 _ 0 (by decide)).trans ?_
    unfold wordN
    rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt]
  rw [hs] at hh
  exact inv_eq_of_mul_eq_one_left hh

private theorem divisor_line_eq (u : Line₁) (k : Fin 5) (hk : 2 ≤ k.val) :
    divisor (u.1, (0 : Fin 4)) k = divisor u k := by
  rcases k with ⟨kv, hkv⟩
  match kv, hkv, hk with
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl

def lineInvMapN (j : ℕ) (V : Fin 4 → G10N) : Fin 4 → G10N :=
  let lx := hintN j 2
  let ly := hintN j 3
  let iz := hintN j 4
  let q4iz := mMulN inv4Nat iz
  fun k => match k.val with
  | 0 => G10N.mulM inv4Nat (G10N.add (G10N.add (V 0) (V 1)) (G10N.add (V 2) (V 3)))
  | 1 => G10N.mulM inv4Nat (G10N.add (G10N.mulM lx (G10N.sub (V 0) (V 1)))
                                     (G10N.mulM ly (G10N.sub (V 3) (V 2))))
  | 2 => G10N.mulM q4iz (G10N.sub (G10N.add (V 0) (V 1)) (G10N.add (V 2) (V 3)))
  | _ => G10N.mulM q4iz (G10N.sub (G10N.mulM lx (G10N.sub (V 0) (V 1)))
                                  (G10N.mulM ly (G10N.sub (V 3) (V 2))))

theorem lineInvMap_eq (j : Fin 21) (V : Fin 4 → G10N) (k : Lane) :
    lineInvMap (Withdrawal.order j).1 (fun s => (V s).toG) k = (lineInvMapN j.val V k).toG := by
  have h4 : algebraMap F G (4 : F)⁻¹ = algebraMap F G (algebraMap M F (inv4Nat : M)) := by
    rw [← inv4_eq_cast, map_inv₀ (algebraMap M F), map_ofNat (algebraMap M F) 4]
  have h2 : (divisor ((Withdrawal.order j).1, 0) 2)⁻¹ = (hintN j.val 2 : M) := by
    rw [divisor_line_eq _ 2 (by decide)]; exact inv_divisor_eq_hintN j 2
  have h3 : (divisor ((Withdrawal.order j).1, 0) 3)⁻¹ = (hintN j.val 3 : M) := by
    rw [divisor_line_eq _ 3 (by decide)]; exact inv_divisor_eq_hintN j 3
  have h4d : (divisor ((Withdrawal.order j).1, 0) 4)⁻¹ = (hintN j.val 4 : M) := by
    rw [divisor_line_eq _ 4 (by decide)]; exact inv_divisor_eq_hintN j 4
  unfold lineInvMap lineInvMapN
  fin_cases k <;>
    simp only [h4, h2, h3, h4d, G10N.toG_mulM, G10N.toG_add, G10N.toG_sub, mMulN_cast, map_mul] <;> ring

def vLeafG10N (j : ℕ) (s : Lane) : G10N := readG10N (vLeafVals.getD j 0) (2 + 40 * s.val)

theorem wClaim_V_eq (j : Fin 21) (s : Lane) :
    wClaim.messages.V ((Withdrawal.order j).1, s) = (vLeafG10N j.val s).toG := by
  change v2ScaledLayout.fold (Withdrawal.order j).1 (withdrawalLeaves.folded (Withdrawal.order j).1) s = _
  have hf : withdrawalLeaves.folded (Withdrawal.order j).1 =
      (Withdrawal.packed 194 (vLeafVals.getD j.val 0)).data := by
    have h1 := congrArg (fun p => p.2.2) (withdrawalLeaves_at j)
    have h2 := congrArg (fun p => p.2.2) (openingsAt_eq_packed j)
    exact h1.trans h2
  rw [hf]
  unfold v2ScaledLayout vLeafG10N
  exact decodeGAt_packed 194 _ (2 + 40 * s.val) (by have := s.isLt; omega)

def orderedQueryClaimN : G10N :=
  let rv : List G10N := List.ofFn fun j : Fin 21 =>
    let ch := lineInvMapN j.val (vLeafG10N j.val)
    G10N.horner [ch 0, ch 1, ch 2, ch 3] (coinG10N 156 157)
  G10N.horner rv (G10N.ofF5 (coinF5N 167))

private theorem claim1_check : readG10N claimsValNat 40 = orderedQueryClaimN := by decide +kernel

theorem withdrawal_claim1 :
    Sequential.readG claimsBytes.data 1 =
      orderedQueryClaim v2Geometry Record.excluded wClaim.messages wAtt.w Withdrawal.order := by
  rw [claimsBytes_eq_packed, readG_packed 80 claimsValNat 1 (by decide), show 40 * 1 = 40 by decide, claim1_check]
  unfold orderedQueryClaim orderedResidual rho orderedQueryClaimN
  rw [v2Geometry_e_eq, w_residual, ← coinF5N_toF 167, ← G10N.toG_ofF5]
  let f : Fin 21 → G10N := fun j =>
    let ch := lineInvMapN j.val (vLeafG10N j.val)
    G10N.horner [ch 0, ch 1, ch 2, ch 3] (coinG10N 156 157)
  have hf : (fun j : Fin 21 => rightValue v2Geometry Record.excluded wClaim.messages wAtt.w (Withdrawal.order j)) =
      fun j : Fin 21 => (f j).toG := by
    funext j
    unfold rightValue mix Vchan channels
    rw [w_fold1, ← coinG10N_toG 156 157]
    have hch (k : Lane) :
        v2Geometry.inv₁ (Withdrawal.order j).1 (fun s => wClaim.messages.V ((Withdrawal.order j).1, s)) k =
        (lineInvMapN j.val (vLeafG10N j.val) k).toG := by
      rw [v2Geometry_inv1_eq, show (fun s => wClaim.messages.V ((Withdrawal.order j).1, s)) =
        fun s => (vLeafG10N j.val s).toG from funext (wClaim_V_eq j)]
      exact lineInvMap_eq j _ k
    rw [Fin.sum_univ_four]
    simp only [hch, f, G10N.horner, List.foldr_cons, List.foldr_nil, G10N.toG_add, G10N.toG_mul,
      G10N.toG_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    ring
  rw [hf, G10N.toG_ofFn_eval]

/-! ### 7. Proof 4: `withdrawal_check` (`(orderedResidual Withdrawal.order (left ...)).eval rho = 0`) -/

def circleInvMapN (j : ℕ) (B : Fin 4 → G10N) : Fin 4 → G10N :=
  let ix := hintN j 0
  let iy := hintN j 1
  let q4iy := mMulN inv4Nat iy
  let q4ix := mMulN inv4Nat ix
  let q4ixy := mMulN q4ix iy
  fun k => match k.val with
  | 0 => G10N.mulM inv4Nat (G10N.add (G10N.add (B 0) (B 1)) (G10N.add (B 2) (B 3)))
  | 1 => G10N.mulM q4iy (G10N.add (G10N.sub (G10N.sub (B 0) (B 1)) (B 2)) (B 3))
  | 2 => G10N.mulM q4ix (G10N.sub (G10N.sub (G10N.add (B 0) (B 1)) (B 2)) (B 3))
  | _ => G10N.mulM q4ixy (G10N.sub (G10N.add (G10N.sub (B 0) (B 1)) (B 2)) (B 3))

theorem circleInvMap_eq (j : Fin 21) (B : Fin 4 → G10N) (k : Lane) :
    circleInvMap (Withdrawal.order j) (fun s => (B s).toG) k = (circleInvMapN j.val B k).toG := by
  have h4 : algebraMap F G (4 : F)⁻¹ = algebraMap F G (algebraMap M F (inv4Nat : M)) := by
    rw [← inv4_eq_cast, map_inv₀ (algebraMap M F), map_ofNat (algebraMap M F) 4]
  have h0 : (divisor (Withdrawal.order j) 0)⁻¹ = (hintN j.val 0 : M) := inv_divisor_eq_hintN j 0
  have h1 : (divisor (Withdrawal.order j) 1)⁻¹ = (hintN j.val 1 : M) := inv_divisor_eq_hintN j 1
  unfold circleInvMap circleInvMapN
  fin_cases k <;>
    simp only [h4, h0, h1, G10N.toG_mulM, G10N.toG_add, G10N.toG_sub, mMulN_cast, map_mul] <;> ring

def rawWordN (j : ℕ) (s : Lane) (col : Col) : F5N :=
  if col.val < 27 then F5N.ofM (wordN (c1LeafVals.getD j 0) (2 + 128 * s.val + 4 * col.val))
  else if col.val < 29 then readF5N (c2LeafVals.getD j 0) (2 + 40 * s.val + 20 * (col.val - 27))
  else readF5N (c1LeafVals.getD j 0) (2 + 128 * s.val + 108)

theorem rawWord_eq (j : Fin 21) (s : Lane) (col : Col) :
    rawWord withdrawalLeaves (Withdrawal.order j, s) col = (rawWordN j.val s col).toF := by
  have hf1 : withdrawalLeaves.first (Withdrawal.order j) =
      (Withdrawal.packed 546 (c1LeafVals.getD j.val 0)).data :=
    (congrArg Prod.fst (withdrawalLeaves_at j)).trans (congrArg Prod.fst (openingsAt_eq_packed j))
  have hf2 : withdrawalLeaves.second (Withdrawal.order j) =
      (Withdrawal.packed 194 (c2LeafVals.getD j.val 0)).data :=
    (congrArg (fun p => p.2.1) (withdrawalLeaves_at j)).trans
      (congrArg (fun p => p.2.1) (openingsAt_eq_packed j))
  unfold rawWord rawWordN
  split
  · rename_i h27
    rw [hf1, word_packed 546 _ _ (by have := s.isLt; omega), F5N.toF_ofM]
  · split
    · rename_i h27 h29
      rw [hf2]; exact decodeFAt_packed 194 _ _ (by have := s.isLt; omega)
    · rw [hf1]; exact decodeFAt_packed 546 _ _ (by have := s.isLt; omega)

def leftAtN (j : ℕ) : G10N :=
  let B : Fin 4 → G10N := fun s => G10N.batchN wAffineN (fun col => G10N.ofF5 (rawWordN j s col))
  let U := circleInvMapN j B
  let lane : Lane := ⟨(positions.getD j 0) % 4, Nat.mod_lt _ (by decide)⟩
  G10N.sub (G10N.horner [U 0, U 1, U 2, U 3] (coinG10N 152 153)) (vLeafG10N j lane)

private theorem leftAt_all_zero : (List.range 21).all (fun j => decide (leftAtN j = G10N.zero)) = true := by
  decide +kernel

theorem withdrawal_check :
    (orderedResidual Withdrawal.order (left v2Geometry Record.excluded wMsg wAtt.w)).eval
      (rho v2Geometry Record.excluded wAtt.w) = 0 := by
  have hzero : ∀ j : Fin 21, left v2Geometry Record.excluded wMsg wAtt.w (Withdrawal.order j) = 0 := by
    intro j
    have hj : leftAtN j.val = G10N.zero :=
      of_decide_eq_true (List.all_eq_true.mp leftAt_all_zero j.val (List.mem_range.mpr j.isLt))
    have hlane : (Withdrawal.order j).2 = ⟨(positions.getD j.val 0) % 4, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext
      dsimp only
      have hl := order_line_val j
      have hfp : (Exchange.line (Withdrawal.order j)).val =
          4 * (Withdrawal.order j).1.val + (Withdrawal.order j).2.val := by
        unfold Exchange.line; simp [finProdFinEquiv]; ring
      have := (Withdrawal.order j).2.isLt
      omega
    have hV : wMsg.V (Withdrawal.order j) = (vLeafG10N j.val ⟨(positions.getD j.val 0) % 4, Nat.mod_lt _ (by decide)⟩).toG := by
      have hpair : Withdrawal.order j = ((Withdrawal.order j).1, (Withdrawal.order j).2) := rfl
      rw [hpair, hlane]
      exact wClaim_V_eq j _
    have hU (k : Lane) : IOP.U v2Geometry Record.excluded wMsg wAtt.w k (Withdrawal.order j) =
        (circleInvMapN j.val (fun s => G10N.batchN wAffineN (fun col => G10N.ofF5 (rawWordN j.val s col))) k).toG := by
      rw [v2ScaledLayout_U_eq_circleInvMap]
      have hB : (fun s => rawBword withdrawalLeaves wAtt.w (Withdrawal.order j, s)) =
          fun s => (G10N.batchN wAffineN (fun col => G10N.ofF5 (rawWordN j.val s col))).toG := by
        funext s
        unfold rawBword
        rw [show (wAtt.w .affineBatch : Fin 29 → G) = fun k => (wAffineN k).toG from funext wAffine_eq]
        have hw : (fun col => Geom.eHom (rawWord withdrawalLeaves (Withdrawal.order j, s) col)) =
            fun col => (G10N.ofF5 (rawWordN j.val s col)).toG := by
          funext col; rw [rawWord_eq, G10N.toG_ofF5]
        rw [hw]
        exact G10N.toG_batchN wAffineN _
      rw [hB]
      exact circleInvMap_eq j _ k
    unfold left mix
    rw [w_fold0, ← coinG10N_toG 152 153, hV]
    have hL : (∑ k : Lane, (coinG10N 152 153).toG ^ k.val *
          IOP.U v2Geometry Record.excluded wMsg wAtt.w k (Withdrawal.order j)) -
        (vLeafG10N j.val ⟨(positions.getD j.val 0) % 4, Nat.mod_lt _ (by decide)⟩).toG =
        (leftAtN j.val).toG := by
      simp only [hU, leftAtN, G10N.horner, List.foldr_cons, List.foldr_nil, G10N.toG_sub,
        G10N.toG_add, G10N.toG_mul, G10N.toG_zero, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
        Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
      ring
    rw [hL, hj, G10N.toG_zero]
  unfold orderedResidual
  rw [show (fun i : Fin 21 => left v2Geometry Record.excluded wMsg wAtt.w (Withdrawal.order i)) = 0 from funext hzero]
  simp [Polynomial.ofFn_eq_sum_monomial]

#print axioms withdrawal_distinct
#print axioms withdrawal_claim0
#print axioms withdrawal_claim1
#print axioms withdrawal_check
end V2Model.Model5.Replay
