import I3BooleanPrefixModel
import I3ReconstructReadback
import I3PreweightedModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def valueBooleanPolynomial (z succ xor : Nat → Polynomial QM31Exact) :=
  booleanPrefixPolynomial (booleanPrefixPolynomial (booleanPrefixPolynomial (fun _ => 0) z 0 10) succ 10 10) xor 20 10

def valueReconstructionPolynomial (z succ xor : Nat → Polynomial QM31Exact) :=
  reconstructionPolynomial z 10+reconstructionPolynomial succ 10*C (2^10)+reconstructionPolynomial xor 10*C (2^20)

def valueRawPolynomial (z succ xor : Nat → Polynomial QM31Exact) :=
  updatePolynomial (updatePolynomial (updatePolynomial (valueBooleanPolynomial z succ xor) 30
    (z 10-valueReconstructionPolynomial z succ xor)) 31 (succ 10)) 32 (xor 10)

theorem booleanPrefixPolynomial_degree_max (old p : Nat → Polynomial QM31Exact) (offset k j d e : Nat)
    (ho : ∀ j, (old j).natDegree ≤ e) (hp : ∀ j, (p j).natDegree ≤ d) :
    (booleanPrefixPolynomial old p offset k j).natDegree ≤ max e (2*d) := by
  induction k with
  | zero => exact (ho j).trans (le_max_left _ _)
  | succ k ih =>
    rw [booleanPrefixPolynomial_succ]
    exact updatePolynomial_degree _ _ _ j _ ih ((booleanPolynomial_degree p d k hp).trans (le_max_right _ _))

theorem valueBooleanPolynomial_degree (z succ xor : Nat → Polynomial QM31Exact)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (j : Nat) :
    (valueBooleanPolynomial z succ xor j).natDegree ≤ 20 := by
  have h0 : ∀ j, (booleanPrefixPolynomial (fun _ => 0) z 0 10 j).natDegree ≤ 2 :=
    fun j => booleanPrefixPolynomial_degree _ _ _ _ j 1 (by intro; simp) hz
  have h1 : ∀ j, (booleanPrefixPolynomial (booleanPrefixPolynomial (fun _ => 0) z 0 10) succ 10 10 j).natDegree ≤ 20 :=
    fun j => booleanPrefixPolynomial_degree_max _ _ _ _ j 10 2 h0 hs
  exact booleanPrefixPolynomial_degree_max _ _ _ _ j 1 20 h1 hx

#print axioms booleanPrefixPolynomial_degree_max
#print axioms valueBooleanPolynomial_degree
end I3
