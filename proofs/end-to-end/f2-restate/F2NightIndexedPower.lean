import F2NightEvalFold

/-! Charge the binary power loop used when evaluating an indexed monomial.
A square counts as one product at the field-operation level. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

def indexedPowerLoop {S : Type} [Monoid S] (acc base : S) (n : Nat) : S × Nat :=
  if n = 0 then (acc, 0)
  else
    let next := if n % 2 = 0 then acc else acc * base
    let tail := indexedPowerLoop next (base * base) (n / 2)
    (tail.1, tail.2 + (if n % 2 = 0 then 1 else 2))
termination_by n
decreasing_by omega

theorem indexedPowerLoop_value {S : Type} [Monoid S] (acc base : S) (n : Nat) :
    (indexedPowerLoop acc base n).1 = acc * base ^ n := by
  induction n using Nat.strong_induction_on generalizing acc base with
  | h n ih =>
    rw [indexedPowerLoop]
    split
    · rename_i hn
      simp [hn]
    · rename_i hn
      dsimp only
      rw [ih _ (by omega : n / 2 < n)]
      have hpow : (base * base) ^ (n / 2) = base ^ (2 * (n / 2)) := by
        rw [pow_mul, pow_two]
      rw [hpow]
      split
      · rename_i hbit
        exact congrArg (fun j : Nat => acc * base ^ j) (by omega)
      · rename_i hbit
        rw [mul_assoc, ← pow_succ']
        exact congrArg (fun j : Nat => acc * base ^ j) (by omega)

private theorem indexedPowerLoop_cost_bits {S : Type} [Monoid S] (bits n : Nat)
    (acc base : S) (hn : n < 2 ^ bits) :
    (indexedPowerLoop acc base n).2 ≤ 2 * bits := by
  induction bits generalizing n acc base with
  | zero =>
    have hz : n = 0 := by simpa using hn
    rw [hz, indexedPowerLoop]
    simp
  | succ bits ih =>
    rw [Nat.pow_succ] at hn
    rw [indexedPowerLoop]
    split
    · exact Nat.zero_le _
    · dsimp only
      have ht := ih (n / 2) (if n % 2 = 0 then acc else acc * base) (base * base) (by omega)
      split <;> rename_i hbit <;> simp [hbit] at ht <;> omega

private theorem indexedPowerLoop_cost_even {S : Type} [Monoid S] (acc base : S)
    (n : Nat) (hn : n ≠ 0) (hbit : n % 2 = 0) :
    (indexedPowerLoop acc base n).2 = (indexedPowerLoop acc (base * base) (n / 2)).2 + 1 := by
  rw [indexedPowerLoop]
  simp only [hn, hbit, ite_false, ite_true]

theorem indexedPowerLoop_cost_le {S : Type} [Monoid S] (acc base : S) (n : Nat)
    (hn : n ≤ 1024) : (indexedPowerLoop acc base n).2 ≤ 20 := by
  by_cases hs : n < 1024
  · exact indexedPowerLoop_cost_bits 10 n acc base hs
  · have he : n = 1024 := by omega
    subst n
    -- The first two iterations are even, followed by at most nine more iterations.
    rw [indexedPowerLoop_cost_even acc base 1024 (by decide) (by decide)]
    change (indexedPowerLoop acc (base * base) 512).2 + 1 ≤ 20
    rw [indexedPowerLoop_cost_even acc (base * base) 512 (by decide) (by decide)]
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (indexedPowerLoop_cost_bits 9 256 acc _ (by decide)) 1) 1

theorem indexedPowerLoop_zero {S : Type} [Monoid S] (acc base : S) :
    indexedPowerLoop acc base 0 = (acc, 0) := by rw [indexedPowerLoop, ite_eq_left rfl]

#print axioms indexedPowerLoop_value
#print axioms indexedPowerLoop_cost_le
#print axioms indexedPowerLoop_zero

end AspisE2E.F2Night
