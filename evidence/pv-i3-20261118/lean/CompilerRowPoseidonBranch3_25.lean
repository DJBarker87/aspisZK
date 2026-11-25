import CompilerRowPoseidonBranch2_25
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem internal_agree25_q (j : Nat) :
    (aspis_r0_poseidon_copy.INTERNAL[j]!) = (aspis_statement.poseidon2.INTERNAL[j]!) := by
  rw [I2.internal_agree25]

theorem icp_eval25 (low : Nat → Polynomial QM31Exact) (x : QM31Exact) (t : Nat) (h2 : 2 ≤ t) (h8 : t ≤ 8)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0) (parity : Nat) :
    (internalConstantPolynomial low parity).eval x =
      (((aspis_r0_poseidon_copy.INTERNAL[2 * (t - 2) + parity]!).val : Nat) : QM31Exact) := by
  have hs : ∀ (f : Nat → Polynomial QM31Exact) (n : Nat),
      (∑ k ∈ Finset.range n, f k).eval x = ∑ k ∈ Finset.range n, (f k).eval x := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]
  unfold internalConstantPolynomial
  rw [hs]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [Finset.sum_eq_single (t - 2)]
  · rw [hl (t - 2 + 2) (by omega), if_pos (by omega), one_mul, ← internal_agree25_q, baseToQ_word]
  · intro b hb hne
    rw [hl (b + 2) (by have := Finset.mem_range.mp hb; omega), if_neg (by omega), zero_mul]
  · intro hn
    exfalso
    exact hn (Finset.mem_range.mpr (by omega))

/-- Branch 2: the packed pair of internal rounds at local rows 2 to 8 (rounds 4-5, ..., 16-17). -/
theorem internal_branch25 (p low : Nat → Polynomial QM31Exact) (N : Nat → Nat) (x : QM31Exact) (t : Nat)
    (h2 : 2 ≤ t) (h8 : t ≤ 8)
    (hp : ∀ i, i < 16 → (p i).eval x = (N i : QM31Exact))
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0) (g : Nat) (hg : g < 4) :
    (towerPackPolynomial
      (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0))
        (internalConstantPolynomial low 1)) (4 * g)).eval x =
      towerPack4 ((I2.rpair25 N t (4 * g) : Nat) : QM31Exact) ((I2.rpair25 N t (4 * g + 1) : Nat) : QM31Exact)
        ((I2.rpair25 N t (4 * g + 2) : Nat) : QM31Exact) ((I2.rpair25 N t (4 * g + 3) : Nat) : QM31Exact) := by
  have hsh : ∀ k, k < 15 →
      (aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[k]!).val =
        (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) k := fun k hk => I2.shifts_agree25 k hk
  have c0 := icp_eval25 low x t h2 h8 hl 0
  have c1 := icp_eval25 low x t h2 h8 hl 1
  have inner : ∀ i, i < 16 → ((internalRoundPolynomial p (internalConstantPolynomial low 0)) i).eval x =
      ((I2.intRound25 N ((aspis_r0_poseidon_copy.INTERNAL[2 * (t - 2) + 0]!).val)
        (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) i : Nat) : QM31Exact) :=
    fun i hi => ir_eval25 p _ N _ _ x hsh hp c0 i hi
  have outer : ∀ i, i < 16 →
      ((internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0))
        (internalConstantPolynomial low 1)) i).eval x =
      ((I2.rpair25 N t i : Nat) : QM31Exact) := by
    intro i hi
    rw [ir_eval25 _ _ _ _ _ x hsh inner c1 i hi]
    have e1 : 2 * t - 4 = 2 * (t - 2) + 0 := by omega
    have e2 : 2 * t + 1 - 4 = 2 * (t - 2) + 1 := by omega
    have h1 : ¬ 2 * t < 4 := by omega
    have h3 : 2 * t < 18 := by omega
    have h4 : ¬ 2 * t + 1 < 4 := by omega
    have h5 : 2 * t + 1 < 18 := by omega
    simp only [I2.rpair25, I2.applyRound25, h1, h3, h4, h5, if_false, if_true, e1, e2]
  rw [towerPackPolynomial_eval, outer _ (by omega), outer _ (by omega), outer _ (by omega), outer _ (by omega)]

end I3
