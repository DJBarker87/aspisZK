import I3SuccessorLoop
import I3PointPolynomial
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option linter.unusedSimpArgs false

theorem product_tail_filter {F : Type*} [CommMonoid F] (v : Nat → F) (c : Nat) :
    (∏ k ∈ Finset.Ico (c+1) 10, v k)=∏ k ∈ Finset.range 10, if c<k then v k else 1 := by
  classical
  have hs : (Finset.range 10).filter (fun k => c<k)=Finset.Ico (c+1) 10 := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [←Finset.prod_filter,hs]

theorem sourceTail_polynomial (z : Array aspis_core.field.QM31 10#usize)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 z[i.val]!) (i : Fin 10) :
    sourceTail z (i.val+1)=(carryPolynomial p i).eval x := by
  unfold sourceTail carryPolynomial
  rw [Polynomial.eval_prod]
  simp_rw [apply_ite,Polynomial.eval_one,hp]
  rw [Fin.prod_univ_eq_prod_range (fun k : Nat => if i.val<k then absQM31 z[k]! else 1) 10]
  exact product_tail_filter _ _

theorem successor_polynomial (platform : I1.PlatformWord64)
    (z out : Array aspis_core.field.QM31 10#usize)
    (hz : ∀ y ∈ z.val, CanonQM31 y)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 z[i.val]!)
    (success : aspis_core.state_only_prefix.state_only_statement_points_loop z z
      aspis_core.field.QM31.ONE 10#usize=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ i : Fin 10,
      absQM31 out[i.val]! =(successorPolynomial p i).eval x := by
  obtain ⟨hc,hval⟩ := successor_loop_readback platform z out hz success
  refine ⟨hc,?_⟩
  intro i
  have he2 : (2 : Polynomial QM31Exact).eval x=2 := by
    change (C (2 : QM31Exact)).eval x=2
    exact Polynomial.eval_C
  rw [hval i]
  simp only [successorPolynomial,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    he2,hp i,sourceTail_polynomial z p x hp i]

#print axioms product_tail_filter
#print axioms sourceTail_polynomial
#print axioms successor_polynomial
end I3
