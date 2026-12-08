import R2LGuardsNode

/-! Lightweight pure-`Nat` verification of `fast_domain.TABLE_A` (512 entries) and
`fast_domain.TABLE_B` (512 entries) against the precomputed step-power factorization,
split into 128-entry chunks to stay well below `-M5000`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace PTOP.QuickPin3

open Aeneas Aeneas.Std ProverAspis

def pNat : Nat := 2147483647

def cmMulNat (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 * y.1 + pNat - (x.2 * y.2) % pNat) % pNat,
   (x.1 * y.2 + x.2 * y.1) % pNat)

def cmPow2Nat : Nat → Nat × Nat → Nat × Nat
  | 0, x => x
  | k + 1, x => cmPow2Nat k (cmMulNat x x)

def prodBitsNat (acc : Nat × Nat) (steps : List (Nat × Nat)) (n : Nat) : Nat × Nat :=
  match steps with
  | [] => acc
  | s :: rest => prodBitsNat (if n % 2 = 1 then cmMulNat acc s else acc) rest (n / 2)

def gNat : Nat × Nat := (2, 1268011823)
def g0Lit : Nat × Nat := (1022251061, 788094511)
def stepsALit : List (Nat × Nat) :=
  [(0, 2147483646), (32768, 2147450879), (590768354, 978592373),
   (1179735656, 1241207368), (579625837, 1690787918), (838195206, 1774253895),
   (785043271, 1260750973), (13610297, 1064696601), (1434706457, 1835793811)]
def stepsBLit : List (Nat × Nat) :=
  [(996212859, 1140996376), (2015554631, 1088093947), (1420207432, 2023238517),
   (1330239767, 1446369578), (1543902459, 1632329423), (1389168750, 838891026),
   (438833264, 1327019128), (1799120754, 343598868), (595037635, 2111542451)]

theorem g0Lit_eq : g0Lit = cmPow2Nat 10 gNat := by decide
theorem stepsALit_eq : stepsALit =
    [cmPow2Nat 29 gNat, cmPow2Nat 28 gNat, cmPow2Nat 27 gNat, cmPow2Nat 26 gNat,
     cmPow2Nat 25 gNat, cmPow2Nat 24 gNat, cmPow2Nat 23 gNat, cmPow2Nat 22 gNat,
     cmPow2Nat 21 gNat] := by decide
theorem stepsBLit_eq : stepsBLit =
    [cmPow2Nat 20 gNat, cmPow2Nat 19 gNat, cmPow2Nat 18 gNat, cmPow2Nat 17 gNat,
     cmPow2Nat 16 gNat, cmPow2Nat 15 gNat, cmPow2Nat 14 gNat, cmPow2Nat 13 gNat,
     cmPow2Nat 12 gNat] := by decide

def checkTableNat (g0 : Nat × Nat) (steps : List (Nat × Nat)) :
    Nat → List (U32 × U32) → Bool
  | _, [] => true
  | i, p :: rest =>
    let e := prodBitsNat g0 steps i
    (p.1.val == e.1 && p.2.val == e.2) && checkTableNat g0 steps (i + 1) rest

theorem checkTableNat_getElem (g0 : Nat × Nat) (steps : List (Nat × Nat)) :
    ∀ (start : Nat) (xs : List (U32 × U32)),
      checkTableNat g0 steps start xs = true →
      ∀ (i : Nat) (hi : i < xs.length),
        (xs[i]'hi).1.val = (prodBitsNat g0 steps (start + i)).1 ∧
        (xs[i]'hi).2.val = (prodBitsNat g0 steps (start + i)).2
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | start, p :: rest, hchk, 0, _ => by
    simp only [checkTableNat, Bool.and_eq_true, beq_iff_eq] at hchk
    simpa using hchk.1
  | start, p :: rest, hchk, i + 1, hi => by
    simp only [checkTableNat, Bool.and_eq_true] at hchk
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hrec := checkTableNat_getElem g0 steps (start + 1) rest hchk.2 i hi'
    have hidx : start + 1 + i = start + (i + 1) := by omega
    rw [hidx] at hrec
    exact hrec

private theorem checkTableNat_append (g0 : Nat × Nat) (steps : List (Nat × Nat)) :
    ∀ (start : Nat) (xs ys : List (U32 × U32)),
      checkTableNat g0 steps start xs = true →
      checkTableNat g0 steps (start + xs.length) ys = true →
      checkTableNat g0 steps start (xs ++ ys) = true
  | _, [], _, _, hy => by simpa using hy
  | start, p :: rest, ys, hx, hy => by
    simp only [List.cons_append, checkTableNat, Bool.and_eq_true] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hlen : start + 1 + rest.length = start + (p :: rest).length := by simp; omega
    rw [← hlen] at hy
    exact checkTableNat_append g0 steps (start + 1) rest ys hx.2 hy

private theorem checkTableNat_chunk4 (g0 : Nat × Nat) (steps : List (Nat × Nat))
    (xs : List (U32 × U32)) (hlen : xs.length = 512)
    (h0 : checkTableNat g0 steps 0 (xs.take 128) = true)
    (h1 : checkTableNat g0 steps 128 ((xs.drop 128).take 128) = true)
    (h2 : checkTableNat g0 steps 256 ((xs.drop 256).take 128) = true)
    (h3 : checkTableNat g0 steps 384 (xs.drop 384) = true) :
    checkTableNat g0 steps 0 xs = true := by
  have hsplit3 : xs.drop 256 = (xs.drop 256).take 128 ++ xs.drop 384 := by
    have := (List.take_append_drop 128 (xs.drop 256)).symm
    simpa [List.drop_drop] using this
  have h23 : checkTableNat g0 steps 256 (xs.drop 256) = true := by
    rw [hsplit3]
    apply checkTableNat_append g0 steps 256 _ _ h2
    have hl : ((xs.drop 256).take 128).length = 128 := by simp [hlen]
    rw [hl]; exact h3
  have hsplit2 : xs.drop 128 = (xs.drop 128).take 128 ++ xs.drop 256 := by
    have := (List.take_append_drop 128 (xs.drop 128)).symm
    simpa [List.drop_drop] using this
  have h123 : checkTableNat g0 steps 128 (xs.drop 128) = true := by
    rw [hsplit2]
    apply checkTableNat_append g0 steps 128 _ _ h1
    have hl : ((xs.drop 128).take 128).length = 128 := by simp [hlen]
    rw [hl]; exact h23
  have hsplit1 : xs = xs.take 128 ++ xs.drop 128 := (List.take_append_drop 128 xs).symm
  rw [hsplit1]
  apply checkTableNat_append g0 steps 0 _ _ h0
  have hl : (xs.take 128).length = 128 := by simp [hlen]
  rw [hl]; exact h123

private theorem table_a_c0 :
    checkTableNat g0Lit stepsALit 0 (fast_domain.TABLE_A.val.take 128) = true := by
  unfold fast_domain.TABLE_A; simp only [Array.make_val]; decide
private theorem table_a_c1 :
    checkTableNat g0Lit stepsALit 128 ((fast_domain.TABLE_A.val.drop 128).take 128) = true := by
  unfold fast_domain.TABLE_A; simp only [Array.make_val]; decide
private theorem table_a_c2 :
    checkTableNat g0Lit stepsALit 256 ((fast_domain.TABLE_A.val.drop 256).take 128) = true := by
  unfold fast_domain.TABLE_A; simp only [Array.make_val]; decide
private theorem table_a_c3 :
    checkTableNat g0Lit stepsALit 384 (fast_domain.TABLE_A.val.drop 384) = true := by
  unfold fast_domain.TABLE_A; simp only [Array.make_val]; decide

theorem table_a_check_eq :
    checkTableNat g0Lit stepsALit 0 fast_domain.TABLE_A.val = true :=
  checkTableNat_chunk4 g0Lit stepsALit fast_domain.TABLE_A.val fast_domain.TABLE_A.property
    table_a_c0 table_a_c1 table_a_c2 table_a_c3

private theorem table_b_c0 :
    checkTableNat (1, 0) stepsBLit 0 (fast_domain.TABLE_B.val.take 128) = true := by
  unfold fast_domain.TABLE_B; simp only [Array.make_val]; decide
private theorem table_b_c1 :
    checkTableNat (1, 0) stepsBLit 128 ((fast_domain.TABLE_B.val.drop 128).take 128) = true := by
  unfold fast_domain.TABLE_B; simp only [Array.make_val]; decide
private theorem table_b_c2 :
    checkTableNat (1, 0) stepsBLit 256 ((fast_domain.TABLE_B.val.drop 256).take 128) = true := by
  unfold fast_domain.TABLE_B; simp only [Array.make_val]; decide
private theorem table_b_c3 :
    checkTableNat (1, 0) stepsBLit 384 (fast_domain.TABLE_B.val.drop 384) = true := by
  unfold fast_domain.TABLE_B; simp only [Array.make_val]; decide

theorem table_b_check_eq :
    checkTableNat (1, 0) stepsBLit 0 fast_domain.TABLE_B.val = true :=
  checkTableNat_chunk4 (1, 0) stepsBLit fast_domain.TABLE_B.val fast_domain.TABLE_B.property
    table_b_c0 table_b_c1 table_b_c2 table_b_c3

#print axioms table_a_check_eq
#print axioms table_b_check_eq

end PTOP.QuickPin3
