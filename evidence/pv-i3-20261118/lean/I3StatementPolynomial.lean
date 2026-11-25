import I3SuccessorPolynomial
import I3XorReadback
import I3StatementCalls
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def statementPolynomial {F : Type*} [Field F] (p : Fin 10 → Polynomial F)
    (which : Fin 3) : Fin 10 → Polynomial F :=
  if which=0 then p else if which=1 then successorPolynomial p else xorPolynomial p

theorem statement_mle_degree {F : Type*} [Field F] (table : Nat → F)
    (base : Fin 10 → F) (j : Fin 10) (which : Fin 3) :
    (mlePolynomial table (statementPolynomial (coordinatePolynomial base j) which)).natDegree ≤
      if which=1 then j.val+1 else 1 := by
  fin_cases which
  · simpa [statementPolynomial] using mle_line_degree table base j
  · simpa [statementPolynomial] using mle_successor_degree table base j
  · simpa [statementPolynomial] using mle_xor_degree table base j

theorem statement_points_polynomial (platform : I1.PlatformWord64)
    (z : Array aspis_core.field.QM31 10#usize)
    (points : Array (Array aspis_core.field.QM31 10#usize) 3#usize)
    (hz : ∀ y ∈ z.val, CanonQM31 y)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 z[i.val]!)
    (success : r1_wire.statement_points z=ok points) :
    (∀ w : Fin 3, ∀ y ∈ points[w.val]!.val, CanonQM31 y) ∧
    ∀ (w : Fin 3) (i : Fin 10), absQM31 ((points[w.val]!)[i.val]!) =
      (statementPolynomial p w i).eval x := by
  obtain ⟨s,m,a,a7,b7,a6,b6,hs,ha7,hb7,hm,ha6,hb6,ha,hpoints⟩ := statement_points_calls z points success
  obtain ⟨cs,ps⟩ := successor_polynomial platform z s hz p x hp hs
  obtain ⟨ca,pa⟩ := xor_readback z m a a7 b7 a6 b6 hz ha7 hb7 hm ha6 hb6 ha
  refine ⟨?_,?_⟩
  · intro w
    fin_cases w
    · simpa [hpoints,Array.getElem!_Nat_eq] using hz
    · simpa [hpoints,Array.getElem!_Nat_eq] using cs
    · simpa [hpoints,Array.getElem!_Nat_eq] using ca
  · intro w i
    fin_cases w
    · simpa [hpoints,statementPolynomial,Array.getElem!_Nat_eq] using (hp i).symm
    · simpa [hpoints,statementPolynomial,Array.getElem!_Nat_eq] using ps i
    · have he1 : (1 : Polynomial QM31Exact).eval x=1 := Polynomial.eval_one
      have hpi := hp i
      change absQM31 ((points[2]!)[i.val]!)=(xorPolynomial p i).eval x
      unfold xorPolynomial
      by_cases hi : i.val=6 ∨ i.val=7
      · rw [ite_eq_left hi]
        simp only [Polynomial.eval_sub,Polynomial.eval_one,hpi]
        simpa [hpoints,Array.getElem!_Nat_eq,hi] using pa i
      · rw [ite_eq_right hi,hpi]
        simpa [hpoints,Array.getElem!_Nat_eq,hi] using pa i

#print axioms statement_mle_degree
#print axioms statement_points_polynomial
end I3
