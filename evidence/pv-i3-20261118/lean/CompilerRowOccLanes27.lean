import CompilerRowScalarLanes26
import I3OccupancyPacked
import RegistrySuffixDimensions10
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem occPrefix_ne27 (old p : Nat → Polynomial QM31Exact) (m b : Polynomial QM31Exact) (n k : Nat)
    (hk : k < 3 ∨ 3 + n ≤ k) : occupancyPrefixPolynomial old p m b n k = old k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [occupancyPrefixPolynomial_succ]
    unfold updatePolynomial
    rw [if_neg (by omega)]
    exact ih (by omega)

theorem occPrefix_eq27 (old p : Nat → Polynomial QM31Exact) (m b : Polynomial QM31Exact) (n j : Nat)
    (hj : j < n) : occupancyPrefixPolynomial old p m b n (3 + j) = b * (m * p (2 + j)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [occupancyPrefixPolynomial_succ]
    unfold updatePolynomial
    by_cases h : j = n
    · subst h; simp
    · rw [if_neg (by omega)]
      exact ih (by omega)

/-- Algebraic form of the pair-leaf checks on one occupancy row of lane values `a`. -/
def RowAlg27 (a : Nat → QM31Exact) : Prop :=
  a 0 * (a 0 - 1) = 0 ∧ a 9 * a 1 - a 0 = 0 ∧ (1 - a 0) * a 1 = 0 ∧ ∀ k, k < 8 → (1 - a 0) * a (2 + k) = 0

/-- Nat form of the pair-leaf checks on one occupancy row. -/
def OccRow27 (N : Nat → Nat) : Prop :=
  (∀ j, j < 10 → N j < 2147483647) ∧ (N 0 = 0 ∨ N 0 = 1) ∧ N 9 * N 1 % 2147483647 = N 0 ∧
  (N 0 = 0 → N 1 = 0) ∧ (N 0 = 0 → ∀ k, k < 8 → N (2 + k) = 0)

theorem rowAlg_of_occRow27 (N : Nat → Nat) (hN : OccRow27 N) (a : Nat → QM31Exact)
    (ha : ∀ j, j < 10 → a j = (N j : QM31Exact)) : RowAlg27 a := by
  obtain ⟨_, hb, hm, h1, h2⟩ := hN
  have c := charp25_qm31
  have hmm : ((N 9 * N 1 : Nat) : QM31Exact) = (N 0 : QM31Exact) := by
    rw [← natcast_mod25 c, hm]
  have l1 : a 9 * a 1 - a 0 = 0 := by
    rw [ha 9 (by omega), ha 1 (by omega), ha 0 (by omega), ← Nat.cast_mul, hmm]; simp
  rcases hb with h0 | h0
  · refine ⟨?_, l1, ?_, ?_⟩
    · rw [ha 0 (by omega), h0]; simp
    · rw [ha 0 (by omega), ha 1 (by omega), h0, h1 h0]; simp
    · intro k hk
      rw [ha 0 (by omega), ha (2 + k) (by omega), h0, h2 h0 k hk]; simp
  · refine ⟨?_, l1, ?_, ?_⟩
    · rw [ha 0 (by omega), h0]; simp
    · rw [ha 0 (by omega), h0]; simp
    · intro k hk
      rw [ha 0 (by omega), h0]; simp

theorem occupancy_eval27 (iv ov ex : QM31Exact) (a : Nat → QM31Exact)
    (hrow : iv + ov = 0 ∨ RowAlg27 a) (h11 : iv * (a 10 * (1 - a 0)) + ov * (a 0 - ex) = 0)
    (inp outp : Polynomial QM31Exact) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hi : inp.eval x = iv) (ho : outp.eval x = ov) (hp : ∀ j, j < 11 → (p j).eval x = a j) (k : Nat) :
    (occupancyPolynomial inp outp ex p k).eval x = 0 := by
  have hz : ∀ t : QM31Exact, iv + ov = 0 ∨ t = 0 → (iv + ov) * t = 0 := by
    intro t h; rcases h with h | h <;> simp [h]
  have hr : ∀ t : QM31Exact, (RowAlg27 a → t = 0) → (iv + ov) * t = 0 := by
    intro t h
    rcases hrow with h0 | h0
    · simp [h0]
    · simp [h h0]
  unfold occupancyPolynomial updatePolynomial
  by_cases k11 : k = 11
  · subst k11
    simp only [if_true, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_one, hi, ho, hp 10 (by omega), hp 0 (by omega)]
    exact h11
  · rw [if_neg k11]
    by_cases k0 : k < 3
    · rw [occPrefix_ne27 _ _ _ _ _ _ (Or.inl k0)]
      unfold occupancyInitialPolynomial updatePolynomial
      by_cases e0 : k = 0
      · subst e0
        rw [if_neg (by omega : ¬ (0:Nat) = 2), if_neg (by omega : ¬ (0:Nat) = 1), if_pos rfl]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
          hi, ho, hp 0 (by omega)]
        exact hr _ (fun h => h.1)
      · by_cases e1 : k = 1
        · subst e1
          rw [if_neg (by omega : ¬ (1:Nat) = 2), if_pos rfl]
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, hi, ho,
            hp 0 (by omega), hp 1 (by omega), hp 9 (by omega)]
          exact hr _ (fun h => h.2.1)
        · have e2 : k = 2 := by omega
          subst e2
          rw [if_pos rfl]
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
            Polynomial.eval_one, hi, ho, hp 0 (by omega), hp 1 (by omega)]
          exact hr _ (fun h => h.2.2.1)
    · by_cases k1 : k ≤ 10
      · obtain ⟨j, hj, rfl⟩ : ∃ j, j < 8 ∧ k = 3 + j := ⟨k - 3, by omega, by omega⟩
        rw [occPrefix_eq27 _ _ _ _ _ _ hj]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, hi, ho,
          hp 0 (by omega), hp (2 + j) (by omega)]
        have := hr ((1 - a 0) * a (2 + j)) (fun h => h.2.2.2 j hj)
        exact this
      · rw [occPrefix_ne27 _ _ _ _ _ _ (Or.inr (by omega))]
        unfold occupancyInitialPolynomial updatePolynomial
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp

#print axioms occupancy_eval27
#print axioms rowAlg_of_occRow27
end I3
