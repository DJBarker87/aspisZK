import CompilerRowValueRangeForest22
import CompilerRowValueTerminal22
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem booleanPrefix_eval22 (old p : Nat → Polynomial QM31Exact) (offset k j : Nat) (x : QM31Exact) :
    (booleanPrefixPolynomial old p offset k j).eval x=
      if offset ≤ j ∧ j<offset+k then (p (j-offset)).eval x*(p (j-offset)).eval x-(p (j-offset)).eval x
      else (old j).eval x := by
  induction k with
  | zero => simp [booleanPrefixPolynomial]
  | succ k ih =>
    rw [booleanPrefixPolynomial_succ]
    unfold updatePolynomial
    by_cases hj : j=offset+k
    · subst hj
      simp [booleanPolynomial,Polynomial.eval_sub,Polynomial.eval_mul]
    · rw [if_neg hj,ih]
      by_cases h1 : offset ≤ j ∧ j<offset+k
      · have h2 : offset ≤ j ∧ j<offset+(k+1) := ⟨h1.1,by omega⟩
        simp [h1,h2]
      · have h2 : ¬(offset ≤ j ∧ j<offset+(k+1)) := by omega
        simp [h1,h2]

theorem valueRaw_lanes_zero22 (z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hz : ∀ i, i<10 → (z i).eval x*(z i).eval x-(z i).eval x=0)
    (hs : ∀ i, i<10 → (succ i).eval x*(succ i).eval x-(succ i).eval x=0)
    (hx : ∀ i, i<10 → (xor i).eval x*(xor i).eval x-(xor i).eval x=0)
    (hrec : (z 10).eval x-((∑ i ∈ Finset.range 10, (z i).eval x*2^i)+
      (∑ i ∈ Finset.range 10, (succ i).eval x*2^i)*2^10+
      (∑ i ∈ Finset.range 10, (xor i).eval x*2^i)*2^20)=0)
    (h31 : (succ 10).eval x=0) (h32 : (xor 10).eval x=0) (j : Nat) :
    (valueRawPolynomial z succ xor j).eval x=0 := by
  unfold valueRawPolynomial updatePolynomial
  by_cases h32' : j=32
  · subst h32'; simpa using h32
  · by_cases h31' : j=31
    · subst h31'
      simpa [show (31:Nat)≠32 by decide] using h31
    · by_cases h30 : j=30
      · subst h30
        simp only [show (30:Nat)≠32 by decide,show (30:Nat)≠31 by decide,ite_false,ite_true]
        unfold valueReconstructionPolynomial reconstructionPolynomial
        simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
          Polynomial.eval_finsetSum,Polynomial.eval_C]
        linear_combination hrec
      · simp only [h32',h31',h30,ite_false]
        unfold valueBooleanPolynomial
        rw [booleanPrefix_eval22,booleanPrefix_eval22,booleanPrefix_eval22]
        by_cases a1 : 20 ≤ j ∧ j<20+10
        · simp only [a1,and_self,ite_true]; exact hx _ (by omega)
        · by_cases a2 : 10 ≤ j ∧ j<10+10
          · simp only [a1,a2,and_self,ite_true,ite_false]; exact hs _ (by omega)
          · by_cases a3 : 0 ≤ j ∧ j<0+10
            · simp only [a1,a2,a3,and_self,ite_true,ite_false]; exact hz _ (by omega)
            · have hn : ¬ j<10 := by omega
              simp [a1,a2,a3,hn]

#print axioms booleanPrefix_eval22
#print axioms valueRaw_lanes_zero22
end I3
