import HintWord

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK.Honest.Trial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_core.field

-- Ported from AspisCM31MulRefine.lean at 1b85fbcc301, targeting Domain.mul.
theorem cm31_mul_refines (x y : CM31)
    (hxa : CanonM31 x.a) (hxb : CanonM31 x.b)
    (hya : CanonM31 y.a) (hyb : CanonM31 y.b) :
    ∃ z, CM31.mul x y = Result.ok z ∧ CanonM31 z.a ∧ CanonM31 z.b ∧
      (absM31 z.a, absM31 z.b) = Domain.mul (absM31 x.a, absM31 x.b) (absM31 y.a, absM31 y.b) := by
  obtain ⟨m0, em0, cm0, vm0⟩ := m31_mul_refines x.a y.a hxa hya
  obtain ⟨m1, em1, cm1, vm1⟩ := m31_mul_refines x.b y.b hxb hyb
  have s1 := u32_wide_sum_no_wrap x.a x.b
  have s2 := u32_wide_sum_no_wrap y.a y.b
  have hxa' : x.a.val < p := hxa
  have hxb' : x.b.val < p := hxb
  have hya' : y.a.val < p := hya
  have hyb' : y.b.val < p := hyb
  have hmul : (U64.wrapping_add (core.convert.num.FromU64U32.from x.a)
      (core.convert.num.FromU64U32.from x.b)).val *
      (U64.wrapping_add (core.convert.num.FromU64U32.from y.a)
      (core.convert.num.FromU64U32.from y.b)).val < 18446744073709551616 := by
    rw [s1, s2]
    have hp : p = 2147483647 := rfl
    nlinarith
  have smul := u64_mul_no_wrap _ _ hmul
  obtain ⟨m2, em2, cm2, vm2⟩ := m31_reduce_u64_refines
    (U64.wrapping_mul
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from x.b))
      (U64.wrapping_add (core.convert.num.FromU64U32.from y.a) (core.convert.num.FromU64U32.from y.b)))
  obtain ⟨re, ere, cre, vre⟩ := m31_sub_refines m0 m1 cm0 cm1
  obtain ⟨t1, et1, ct1, vt1⟩ := m31_sub_refines m2 m0 cm2 cm0
  obtain ⟨im, eim, cim, vim⟩ := m31_sub_refines t1 m1 ct1 cm1
  refine ⟨⟨re, im⟩, ?_, cre, cim, ?_⟩
  · simp only [CM31.mul, em0, em1, em2, ere, et1, eim, bind_ok, bind_lift]
  · rw [Domain.mul]
    have vm2' : absM31 m2 = (absM31 x.a + absM31 x.b) * (absM31 y.a + absM31 y.b) := by
      rw [vm2, smul, s1, s2]
      push_cast
      rfl
    ext
    · dsimp only
      rw [vre, vm0, vm1]
    · dsimp only
      rw [vim, vt1, vm2', vm0, vm1]
      ring

abbrev PNat := ℕ × ℕ

def pNat : ℕ := 2147483647

def mulNat (a b : PNat) : PNat :=
  let re := (a.1 * b.1 + (pNat - a.2 % pNat) * b.2) % pNat
  let im := (a.1 * b.2 + a.2 * b.1) % pNat
  (re, im)

def toPoint (a : PNat) : Domain.Point := ((a.1 : M), (a.2 : M))

theorem mulNat_lt (a b : PNat) : (mulNat a b).1 < p ∧ (mulNat a b).2 < p :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem mulNat_sound (a b : PNat) :
    toPoint (mulNat a b) = Domain.mul (toPoint a) (toPoint b) := by
  have hp : (pNat : M) = 0 := by
    change ((p : ℕ) : ZMod p) = 0
    exact ZMod.natCast_self p
  have hmod : ∀ n : ℕ, ((n % pNat : ℕ) : M) = (n : M) := by
    intro n
    exact ZMod.natCast_mod n p
  have hsub : ((pNat - a.2 % pNat : ℕ) : M) = -(a.2 : M) := by
    have hle : a.2 % pNat ≤ pNat := le_of_lt (Nat.mod_lt _ (by decide))
    rw [Nat.cast_sub hle, hp, zero_sub, hmod]
  unfold toPoint mulNat Domain.mul
  ext
  · dsimp only
    rw [hmod]
    push_cast
    rw [hsub]
    ring
  · dsimp only
    rw [hmod]
    push_cast
    ring

def pow2Nat : ℕ → PNat
  | 0 => (2, 1268011823)
  | k + 1 => mulNat (pow2Nat k) (pow2Nat k)

theorem pow2Nat_sound (k : ℕ) : toPoint (pow2Nat k) = Domain.power (2 ^ k) := by
  induction k with
  | zero =>
    change toPoint (2, 1268011823) = Domain.mul (1, 0) Domain.g
    simp [toPoint, Domain.mul, Domain.g]
  | succ k ih =>
    rw [pow2Nat, mulNat_sound, ih, pow_succ, mul_two, Domain.powerAdd]

def powNatAux : ℕ → ℕ → PNat → PNat
  | 0, _, _ => (1, 0)
  | fuel + 1, n, base =>
    if n = 0 then (1, 0)
    else
      let half := powNatAux fuel (n / 2) (mulNat base base)
      if n % 2 = 1 then mulNat base half else half

theorem powNatAux_sound (fuel n k : ℕ) (h : n < 2 ^ fuel) :
    toPoint (powNatAux fuel n (pow2Nat k)) = Domain.power (n * 2 ^ k) := by
  induction fuel generalizing n k with
  | zero =>
    have hn : n = 0 := by simp at h; exact h
    subst hn
    simp [powNatAux, toPoint, Domain.power]
  | succ fuel ih =>
    unfold powNatAux
    by_cases hn : n = 0
    · subst hn
      simp [toPoint, Domain.power]
    · simp only [hn, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h
        omega
      have step := ih (n / 2) (k + 1) hhalf
      rw [pow2Nat] at step
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [mulNat_sound, pow2Nat_sound, step, ← Domain.powerAdd]
        congr 1
        rw [pow_succ']
        have hdiv : n = 2 * (n / 2) + 1 := by omega
        conv_rhs => rw [hdiv]
        ring
      · simp only [hodd, ↓reduceIte]
        rw [step]
        congr 1
        rw [pow_succ']
        have hdiv : n = 2 * (n / 2) := by omega
        conv_rhs => rw [hdiv]
        ring

def powNat (n : ℕ) : PNat := powNatAux 32 n (pow2Nat 0)

theorem powNat_sound (n : ℕ) (hn : n < 2 ^ 32) : toPoint (powNat n) = Domain.power n := by
  simpa [powNat] using powNatAux_sound 32 n 0 hn

def revNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, u => u % 2 * 2 ^ n + revNat n (u / 2)

theorem revNat_eq (n u : ℕ) : revNat n u = Domain.rev n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    unfold revNat Domain.rev
    rw [ih]

def rowA (r : ℕ) : PNat := powNat (128 + 524288 * revNat 5 r)
def colA (c : ℕ) : PNat := powNat (16777216 * revNat 6 c)
def rowB (r : ℕ) : PNat := powNat (512 * revNat 4 r)
def colB (c : ℕ) : PNat := powNat (8192 * revNat 6 c)

theorem revNat_lt (n u : ℕ) : revNat n u < 2 ^ n := by
  induction n generalizing u with
  | zero => simp [revNat]
  | succ n ih =>
    unfold revNat
    have h1 : u % 2 ≤ 1 := by omega
    have h2 : revNat n (u / 2) < 2 ^ n := ih (u / 2)
    rw [pow_succ']
    nlinarith

theorem entryA_sound (r c : ℕ) (hc : c < 64) :
    toPoint (mulNat (rowA r) (colA c)) =
      Domain.power (128 + 512 * (Domain.rev 11 (64 * r + c) * 1024)) := by
  have hr : 128 + 524288 * revNat 5 r < 2 ^ 32 := by
    have := revNat_lt 5 r; omega
  have hcc : 16777216 * revNat 6 c < 2 ^ 32 := by
    have := revNat_lt 6 c; omega
  rw [mulNat_sound, rowA, colA, powNat_sound _ hr, powNat_sound _ hcc, ← Domain.powerAdd]
  have hrev := Domain.revAdd 6 5 (64 * r + c)
  have hdiv : (64 * r + c) / 2 ^ 6 = r := by omega
  have hmod : Domain.rev 6 (64 * r + c) = Domain.rev 6 c := by
    rw [← Domain.revMod 6 (64 * r + c), ← Domain.revMod 6 c]
    congr 1; omega
  rw [hdiv, hmod] at hrev
  rw [show (11 : ℕ) = 6 + 5 by decide, hrev, revNat_eq, revNat_eq]
  congr 1
  ring

theorem entryB_sound (r c : ℕ) (hc : c < 64) :
    toPoint (mulNat (rowB r) (colB c)) =
      Domain.power (512 * Domain.rev 10 (64 * r + c)) := by
  have hr : 512 * revNat 4 r < 2 ^ 32 := by
    have := revNat_lt 4 r; omega
  have hcc : 8192 * revNat 6 c < 2 ^ 32 := by
    have := revNat_lt 6 c; omega
  rw [mulNat_sound, rowB, colB, powNat_sound _ hr, powNat_sound _ hcc, ← Domain.powerAdd]
  have hrev := Domain.revAdd 6 4 (64 * r + c)
  have hdiv : (64 * r + c) / 2 ^ 6 = r := by omega
  have hmod : Domain.rev 6 (64 * r + c) = Domain.rev 6 c := by
    rw [← Domain.revMod 6 (64 * r + c), ← Domain.revMod 6 c]
    congr 1; omega
  rw [hdiv, hmod] at hrev
  rw [show (10 : ℕ) = 6 + 4 by decide, hrev, revNat_eq, revNat_eq]
  congr 1
  ring

def checkPairs (base : PNat) : List (U32 × U32) → List PNat → Bool
  | [], [] => true
  | x :: xs, c :: cs =>
    let e := mulNat base c
    (x.1.val == e.1 && x.2.val == e.2) && checkPairs base xs cs
  | _, _ => false

theorem checkPairs_ok (base : PNat) (xs : List (U32 × U32)) (cs : List PNat)
    (ok : checkPairs base xs cs = true) (i : ℕ) (hi : i < xs.length) :
    ∃ x c, xs[i]? = some x ∧ cs[i]? = some c ∧
      x.1.val = (mulNat base c).1 ∧ x.2.val = (mulNat base c).2 := by
  induction xs generalizing cs i with
  | nil => simp at hi
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkPairs] at ok
    | cons c cs =>
      simp only [checkPairs, Bool.and_eq_true, beq_iff_eq] at ok
      cases i with
      | zero => exact ⟨x, c, rfl, rfl, ok.1.1, ok.1.2⟩
      | succ i =>
        simp only [List.length_cons] at hi
        exact ih cs ok.2 i (by omega)

def checkBlock (rowFn : ℕ → PNat) (cols : List PNat) :
    ℕ → List (Array (U32 × U32) 64#usize) → Bool
  | _, [] => true
  | r, row :: rest => checkPairs (rowFn r) row.val cols && checkBlock rowFn cols (r + 1) rest

theorem checkBlock_ok (rowFn : ℕ → PNat) (cols : List PNat) (r0 : ℕ)
    (rows : List (Array (U32 × U32) 64#usize))
    (ok : checkBlock rowFn cols r0 rows = true)
    (dr c : ℕ) (hdr : dr < rows.length) (hc : c < 64) :
    ∃ row x col, rows[dr]? = some row ∧ row.val[c]? = some x ∧ cols[c]? = some col ∧
      x.1.val = (mulNat (rowFn (r0 + dr)) col).1 ∧ x.2.val = (mulNat (rowFn (r0 + dr)) col).2 := by
  induction rows generalizing r0 dr with
  | nil => simp at hdr
  | cons row rows ih =>
    simp only [checkBlock, Bool.and_eq_true] at ok
    cases dr with
    | zero =>
      have hc' : c < row.val.length := by rw [row.property]; exact hc
      obtain ⟨x, col, hx, hcol, e1, e2⟩ := checkPairs_ok (rowFn r0) row.val cols ok.1 c hc'
      exact ⟨row, x, col, rfl, hx, hcol, by simpa using e1, by simpa using e2⟩
    | succ dr =>
      simp only [List.length_cons] at hdr
      obtain ⟨row', x, col, hrow, hx, hcol, e1, e2⟩ := ih (r0 + 1) ok.2 dr (by omega)
      refine ⟨row', x, col, hrow, hx, hcol, ?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm 1 dr] using e1
      · simpa [Nat.add_assoc, Nat.add_comm 1 dr] using e2

#print axioms cm31_mul_refines
#print axioms mulNat_lt
#print axioms mulNat_sound
#print axioms pow2Nat_sound
#print axioms powNat_sound
#print axioms entryA_sound
#print axioms entryB_sound
#print axioms checkPairs_ok
#print axioms checkBlock_ok
end V2.Refine.OnlineProof
