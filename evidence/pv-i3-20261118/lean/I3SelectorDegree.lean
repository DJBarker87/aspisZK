import I3SelectorTreeLine
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def highSelectorPolynomial (base : Nat → QM31Exact) (j r : Nat) :=
  selectorTree (fun i => selectorLine base j i) 6 r

def lowSelectorPolynomial (base : Nat → QM31Exact) (j r : Nat) :=
  selectorTree (fun i => selectorLine base j (6+i)) 4 r

theorem highSelectorPolynomial_degree (base : Nat → QM31Exact) (j r : Nat) :
    (highSelectorPolynomial base j r).natDegree≤ if j<6 then 1 else 0 := by
  have h := selectorTree_line_degree base j 0 6 r
  simpa [highSelectorPolynomial] using h

theorem lowSelectorPolynomial_degree (base : Nat → QM31Exact) (j r : Nat) (hj : j<10) :
    (lowSelectorPolynomial base j r).natDegree≤ if j<6 then 0 else 1 := by
  have h := selectorTree_line_degree base j 6 4 r
  unfold lowSelectorPolynomial
  split_ifs with hl
  · have hc : ¬(6≤j ∧ j<6+4) := by omega
    simpa [hc] using h
  · have hc : 6≤j ∧ j<6+4 := by omega
    simpa [hc] using h

theorem selector_row_degree (base : Nat → QM31Exact) (j block row : Nat) (hj : j<10) :
    (highSelectorPolynomial base j block*lowSelectorPolynomial base j row).natDegree≤1 := by
  have hh := highSelectorPolynomial_degree base j block
  have hl := lowSelectorPolynomial_degree base j row hj
  have hm := Polynomial.natDegree_mul_le (p:=highSelectorPolynomial base j block) (q:=lowSelectorPolynomial base j row)
  split_ifs at hh hl <;> omega

#print axioms highSelectorPolynomial_degree
#print axioms lowSelectorPolynomial_degree
#print axioms selector_row_degree
end I3
