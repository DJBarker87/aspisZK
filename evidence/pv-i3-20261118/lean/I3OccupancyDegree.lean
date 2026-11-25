import I3OccupancyModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

theorem occupancyInitialPolynomial_degree (input output : Polynomial QM31Exact) (p : Nat → Polynomial QM31Exact)
    (hi : input.natDegree ≤ 2) (ho : output.natDegree ≤ 2) (hp : ∀ j, (p j).natDegree ≤ 1) (j : Nat) :
    (occupancyInitialPolynomial input output p j).natDegree ≤ 4 := by
  have hb : (input+output).natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans (max_le hi ho)
  have hm : (1-p 0).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp only [Polynomial.natDegree_one]; have := hp 0; omega)
  have hm1 : (p 0-1).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp only [Polynomial.natDegree_one]; have := hp 0; omega)
  have h0 : (p 0*(p 0-1)).natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by have := hp 0; omega)
  have h91 : (p 9*p 1).natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by have := hp 9; have := hp 1; omega)
  have h1 : (p 9*p 1-p 0).natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (by have := hp 0; omega)
  have h2 : ((1-p 0)*p 1).natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by have := hp 1; omega)
  unfold occupancyInitialPolynomial
  apply updatePolynomial_degree
  · apply updatePolynomial_degree
    · apply updatePolynomial_degree
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  · exact Polynomial.natDegree_mul_le.trans (by omega)

theorem occupancyPolynomial_degree (input output : Polynomial QM31Exact) (expected : QM31Exact) (p : Nat → Polynomial QM31Exact)
    (hi : input.natDegree ≤ 2) (ho : output.natDegree ≤ 2) (hp : ∀ j, (p j).natDegree ≤ 1) (j : Nat) :
    (occupancyPolynomial input output expected p j).natDegree ≤ 4 := by
  have hb : (input+output).natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans (max_le hi ho)
  have hm : (1-p 0).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp only [Polynomial.natDegree_one]; have := hp 0; omega)
  have h10 : (p 10*(1-p 0)).natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by have := hp 10; omega)
  have h0 : (p 0-C expected).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp only [Polynomial.natDegree_C]; have := hp 0; omega)
  have hin : (input*(p 10*(1-p 0))).natDegree ≤ 4 := Polynomial.natDegree_mul_le.trans (by omega)
  have hout : (output*(p 0-C expected)).natDegree ≤ 4 := Polynomial.natDegree_mul_le.trans (by omega)
  unfold occupancyPolynomial
  apply updatePolynomial_degree
  · exact occupancyPrefixPolynomial_degree _ p _ _ (occupancyInitialPolynomial_degree input output p hi ho hp) hp hm hb 8 j
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le hin hout)

#print axioms occupancyInitialPolynomial_degree
#print axioms occupancyPolynomial_degree
end I3
