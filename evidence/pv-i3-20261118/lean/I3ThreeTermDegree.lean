import Mathlib.Algebra.Polynomial.Degree.Operations
noncomputable section
namespace I3
open Polynomial

theorem three_term_degree {F : Type*} [Semiring F] (p q r : Polynomial F) (d : Nat)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hr : r.natDegree ≤ d) :
    (p+q+r).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hp hq)) hr)

#print axioms three_term_degree
end I3
