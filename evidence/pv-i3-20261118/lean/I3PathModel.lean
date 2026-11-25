import I3ArrayPolynomialUpdate
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def pathLeftPolynomial (s bit : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) (k : Nat) :=
  s*(1-bit)*(ps k-p (1+k))

def pathRightPolynomial (s bit : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) (k : Nat) :=
  s*bit*(ps (8+k)-p (1+k))

def pathPrefixPolynomial (s bit : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) : Nat → Nat → Polynomial QM31Exact
  | 0 => updatePolynomial (fun _ => 0) 0 (s*(bit*(bit-1)))
  | k+1 => updatePolynomial (updatePolynomial (pathPrefixPolynomial s bit p ps k) (1+k)
      (pathLeftPolynomial s bit p ps k)) (9+k) (pathRightPolynomial s bit p ps k)

theorem pathPrefixPolynomial_succ (s bit : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) (k : Nat) :
    pathPrefixPolynomial s bit p ps (k+1)=updatePolynomial (updatePolynomial (pathPrefixPolynomial s bit p ps k)
      (1+k) (pathLeftPolynomial s bit p ps k)) (9+k) (pathRightPolynomial s bit p ps k) := rfl

theorem path_payload_degree (s bit : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) (k : Nat)
    (hs : s.natDegree ≤ 2) (hb : bit.natDegree ≤ 1) (hp : ∀ j, (p j).natDegree ≤ 1)
    (ht : ∀ j, (ps j).natDegree ≤ 10) :
    (s*(bit*(bit-1))).natDegree ≤ 13 ∧ (pathLeftPolynomial s bit p ps k).natDegree ≤ 13 ∧
      (pathRightPolynomial s bit p ps k).natDegree ≤ 13 := by
  have hone : (1 : Polynomial QM31Exact).natDegree=0 := by simp
  have hbit : ((1 : Polynomial QM31Exact)-bit).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by omega)
  have hb1 : (bit-1).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by omega)
  have hbb : (bit*(bit-1)).natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by omega)
  have hleft : (s*(1-bit)).natDegree ≤ 3 := Polynomial.natDegree_mul_le.trans (by omega)
  have hright : (s*bit).natDegree ≤ 3 := Polynomial.natDegree_mul_le.trans (by omega)
  have hd : ∀ j, (ps j-p (1+k)).natDegree ≤ 10 := fun j =>
    (Polynomial.natDegree_sub_le _ _).trans (max_le (ht j) ((hp (1+k)).trans (by decide)))
  refine ⟨Polynomial.natDegree_mul_le.trans (by omega),?_,?_⟩
  · exact Polynomial.natDegree_mul_le.trans (by have := hd k; omega)
  · exact Polynomial.natDegree_mul_le.trans (by have := hd (8+k); omega)

theorem pathPrefixPolynomial_degree (s bit : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact)
    (hs : s.natDegree ≤ 2) (hb : bit.natDegree ≤ 1) (hp : ∀ j, (p j).natDegree ≤ 1)
    (ht : ∀ j, (ps j).natDegree ≤ 10) (n j : Nat) : (pathPrefixPolynomial s bit p ps n j).natDegree ≤ 13 := by
  induction n with
  | zero =>
    apply updatePolynomial_degree
    · simp
    · exact (path_payload_degree s bit p ps 0 hs hb hp ht).1
  | succ n ih =>
    rw [pathPrefixPolynomial_succ]
    apply updatePolynomial_degree
    · exact updatePolynomial_degree _ _ _ j 13 ih (path_payload_degree s bit p ps n hs hb hp ht).2.1
    · exact (path_payload_degree s bit p ps n hs hb hp ht).2.2

#print axioms path_payload_degree
#print axioms pathPrefixPolynomial_degree
end I3
