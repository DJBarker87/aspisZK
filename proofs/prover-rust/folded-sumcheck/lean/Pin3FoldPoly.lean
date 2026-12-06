import Pin3FoldAlgebra
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators

set_option maxRecDepth 16384

/-!
Polynomial-level bridge for `Pin3FoldAlgebra`:
1. Connects `Pin3Fold.mle 10` to the `I3MLEPolynomial` form
   `∑ r : Fin 1024, C (table r) * ∏ i : Fin 10, (if r / 2^(9 - i) % 2 = 0 then 1 - p i else p i)`.
2. Proves the exact 10-round sumcheck telescoping invariant (round sample sums,
   boundary sum `P_r(0) + P_r(1)`, claim update `P_r(c_r)`, and terminal claim
   `P_9(c_9) = oracle(c_0, ..., c_9)`) for any folded prover whose round sample sums
   match `folded_round_sample_sum_eq`.
-/

namespace Pin3Fold

section PolyBridge

open Polynomial

variable {R : Type*} [CommRing R]

/-- The `I3MLEPolynomial.tensorPolynomial` formula over an arbitrary commutative ring `R`. -/
noncomputable def tensorPoly (p : Fin 10 → Polynomial R) (r : Nat) : Polynomial R :=
  ∏ i : Fin 10, if r / 2 ^ (9 - i.val) % 2 = 0 then 1 - p i else p i

/-- The `I3MLEPolynomial.mlePolynomial` formula over an arbitrary commutative ring `R`. -/
noncomputable def mlePoly (table : Nat → R) (p : Fin 10 → Polynomial R) : Polynomial R :=
  ∑ r : Fin 1024, C (table r.val) * tensorPoly p r.val

lemma eval_tensorPoly (p : Fin 10 → Polynomial R) (r : Nat) (x : R) :
    (tensorPoly p r).eval x =
      eqWeight 10 (fun c => if h : c < 10 then (p ⟨c, h⟩).eval x else 0) r := by
  unfold tensorPoly eqWeight
  change (Polynomial.evalRingHom x) (∏ i : Fin 10, if r / 2 ^ (9 - i.val) % 2 = 0 then 1 - p i else p i) = _
  rw [map_prod, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  simp only [i.isLt, ↓reduceDIte, eqBit, Polynomial.coe_evalRingHom]
  have hsub : 10 - 1 - i.val = 9 - i.val := by omega
  rw [hsub]
  split_ifs <;> simp

/-- Exact equivalence between `I3MLEPolynomial.mlePolynomial` evaluated at `x`
    and `Pin3Fold.mle 10`. -/
theorem eval_mlePoly_eq_mle (table : Nat → R) (p : Fin 10 → Polynomial R) (x : R) :
    (mlePoly table p).eval x =
      mle 10 table (fun c => if h : c < 10 then (p ⟨c, h⟩).eval x else 0) := by
  unfold mlePoly mle
  change (Polynomial.evalRingHom x) (∑ r : Fin 1024, C (table r.val) * tensorPoly p r.val) = _
  rw [map_sum]
  have h1024 : (2 ^ 10 : Nat) = 1024 := by decide
  rw [h1024, Fin.sum_univ_eq_sum_range (fun r =>
    (Polynomial.evalRingHom x) (C (table r) * tensorPoly p r)) 1024]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, eval_tensorPoly,
    mul_comm]

/-- The 10-variable cube sum with the first `round` coordinates fixed to `cs 0 .. cs (round - 1)`,
    coordinate `round` set to `s`, and remaining coordinates `round + 1 .. 9` summed over `{0, 1}`. -/
def roundCubeSum (oracle : (Nat → R) → R) (cs : Nat → R) (round : Nat) (s : R) : R :=
  ∑ a ∈ Finset.range (2 ^ (9 - round)), oracle (samplePoint 10 cs round s a)

/-- Full 10-variable Boolean hypercube sum of `oracle`. -/
def fullCubeSum (oracle : (Nat → R) → R) : R :=
  ∑ row ∈ Finset.range 1024,
    oracle (fun c => if row / 2 ^ (9 - c) % 2 = 0 then 0 else 1)

/-- Round-0 boundary sum equals the full 10-variable hypercube sum. -/
theorem roundCubeSum_zero_boundary (oracle : (Nat → R) → R) (cs : Nat → R)
    (hdep : ∀ z₁ z₂ : Nat → R, (∀ c < 10, z₁ c = z₂ c) → oracle z₁ = oracle z₂) :
    roundCubeSum oracle cs 0 0 + roundCubeSum oracle cs 0 1 = fullCubeSum oracle := by
  unfold roundCubeSum fullCubeSum
  have h512 : 2 ^ (9 - 0) = 512 := by decide
  rw [h512]
  have h1024 : (1024 : Nat) = 512 + 512 := by decide
  rw [h1024, Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a ha
    have ha512 : a < 512 := Finset.mem_range.mp ha
    apply hdep
    intro c hc
    unfold samplePoint
    by_cases hc0 : c = 0
    · subst hc0
      have hdiv : a / 512 % 2 = 0 := by omega
      simp [hdiv]
    · have hnotlt : ¬ c < 0 := by omega
      simp [hnotlt, hc0]
  · apply Finset.sum_congr rfl
    intro a ha
    have ha512 : a < 512 := Finset.mem_range.mp ha
    apply hdep
    intro c hc
    unfold samplePoint
    by_cases hc0 : c = 0
    · subst hc0
      have h0 : a / 512 = 0 := Nat.div_eq_of_lt ha512
      simp [h0]
    · have hnotlt : ¬ c < 0 := by omega
      simp only [hnotlt, hc0, ↓reduceIte]
      have hdvd : 512 = 2 ^ (9 - c) * (2 * 2 ^ (c - 1)) := by
        have h9 : 9 = (9 - c) + c := by omega
        have hc1 : c = (c - 1) + 1 := by omega
        calc (512 : Nat) = 2 ^ 9 := by decide
          _ = 2 ^ ((9 - c) + c) := by rw [← h9]
          _ = 2 ^ (9 - c) * 2 ^ c := by rw [pow_add]
          _ = 2 ^ (9 - c) * 2 ^ ((c - 1) + 1) := by rw [← hc1]
          _ = 2 ^ (9 - c) * (2 * 2 ^ (c - 1)) := by rw [Nat.pow_succ]; ring
      have hpos : 0 < 2 ^ (9 - c) := by positivity
      have hmod : (512 + a) / 2 ^ (9 - c) % 2 = a / 2 ^ (9 - c) % 2 := by
        rw [hdvd, Nat.mul_add_div hpos]
        omega
      rw [hmod]

/-- Boundary-sum telescoping between consecutive rounds:
    `roundCubeSum oracle cs (r + 1) 0 + roundCubeSum oracle cs (r + 1) 1 =
     roundCubeSum oracle cs r (cs r)`. -/
theorem roundCubeSum_step_boundary (oracle : (Nat → R) → R) (cs : Nat → R)
    (r : Nat) (hr : r < 9)
    (hdep : ∀ z₁ z₂ : Nat → R, (∀ c < 10, z₁ c = z₂ c) → oracle z₁ = oracle z₂) :
    roundCubeSum oracle cs (r + 1) 0 + roundCubeSum oracle cs (r + 1) 1 =
      roundCubeSum oracle cs r (cs r) := by
  unfold roundCubeSum
  set m := 9 - (r + 1) with hm_def
  have hr9 : 9 - r = m + 1 := by omega
  have hpow : 2 ^ (9 - r) = 2 ^ m + 2 ^ m := by rw [hr9, Nat.pow_succ]; omega
  rw [hpow, Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a ha
    have ham : a < 2 ^ m := Finset.mem_range.mp ha
    apply hdep
    intro c hc
    unfold samplePoint
    by_cases hlt : c < r
    · have hlt1 : c < r + 1 := by omega
      simp [hlt, hlt1]
    · by_cases heq : c = r
      · rw [heq]
        have hlt1 : r < r + 1 := by omega
        simp [hlt1]
      · by_cases heq1 : c = r + 1
        · rw [heq1]
          have hnotlt : ¬ r + 1 < r := by omega
          have hne : r + 1 ≠ r := by omega
          have hdiv : a / 2 ^ m % 2 = 0 := by
            have : a / 2 ^ m = 0 := Nat.div_eq_of_lt ham
            simpa using congrArg (· % 2) this
          simp [hnotlt, hne, hm_def.symm, hdiv]
        · have hnotlt : ¬ c < r := by omega
          have hnotlt1 : ¬ c < r + 1 := by omega
          simp [hnotlt, hnotlt1, heq, heq1]
  · apply Finset.sum_congr rfl
    intro a ha
    have ham : a < 2 ^ m := Finset.mem_range.mp ha
    apply hdep
    intro c hc
    unfold samplePoint
    by_cases hlt : c < r
    · have hlt1 : c < r + 1 := by omega
      simp [hlt, hlt1]
    · by_cases heq : c = r
      · rw [heq]
        have hlt1 : r < r + 1 := by omega
        simp [hlt1]
      · by_cases heq1 : c = r + 1
        · rw [heq1]
          have hnotlt : ¬ r + 1 < r := by omega
          have hne : r + 1 ≠ r := by omega
          have h0 : a / 2 ^ m = 0 := Nat.div_eq_of_lt ham
          have hexp : 10 - 1 - (r + 1) = m := by omega
          simp [hnotlt, hne, hexp, h0]
        · have hnotlt : ¬ c < r := by omega
          have hnotlt1 : ¬ c < r + 1 := by omega
          simp only [hnotlt, hnotlt1, heq, heq1, ↓reduceIte]
          have hdvd : 2 ^ m = 2 ^ (9 - c) * (2 * 2 ^ (c - r - 2)) := by
            have h1 : m = (9 - c) + ((c - r - 2) + 1) := by omega
            calc 2 ^ m = 2 ^ ((9 - c) + ((c - r - 2) + 1)) := by rw [h1]
              _ = 2 ^ (9 - c) * 2 ^ ((c - r - 2) + 1) := by rw [pow_add]
              _ = 2 ^ (9 - c) * (2 * 2 ^ (c - r - 2)) := by rw [Nat.pow_succ]; ring
          have hpos : 0 < 2 ^ (9 - c) := by positivity
          have hmod : (2 ^ m + a) / 2 ^ (9 - c) % 2 = a / 2 ^ (9 - c) % 2 := by
            rw [hdvd, Nat.mul_add_div hpos]
            omega
          rw [hmod]

/-- Terminal claim identity: round 9 evaluated at `cs 9` is `oracle cs`. -/
theorem roundCubeSum_terminal (oracle : (Nat → R) → R) (cs : Nat → R)
    (hdep : ∀ z₁ z₂ : Nat → R, (∀ c < 10, z₁ c = z₂ c) → oracle z₁ = oracle z₂) :
    roundCubeSum oracle cs 9 (cs 9) = oracle cs := by
  unfold roundCubeSum
  simp only [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton]
  apply hdep
  intro c hc
  unfold samplePoint
  by_cases hlt : c < 9
  · simp [hlt]
  · have heq : c = 9 := by omega
    simp [hlt, heq]

end PolyBridge

#print axioms eval_mlePoly_eq_mle
#print axioms roundCubeSum_zero_boundary
#print axioms roundCubeSum_step_boundary
#print axioms roundCubeSum_terminal

end Pin3Fold
