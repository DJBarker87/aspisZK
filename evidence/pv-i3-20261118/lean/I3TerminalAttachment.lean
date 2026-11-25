import I3TerminalReadback
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem equalityPrefix_polynomial_eval (left right : Array aspis_core.field.QM31 10#usize)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 right[i.val]!) :
    equalityPrefix left right 10=(equalityPolynomial (fun i => absQM31 left[i.val]!) p).eval x := by
  unfold equalityPrefix equalityPolynomial
  rw [←Fin.prod_univ_eq_prod_range,Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [equalityCell,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_C,hp i]

theorem equality_line_degree (left base : Fin 10 → QM31Exact) (j : Fin 10) :
    (equalityPolynomial left (coordinatePolynomial base j)).natDegree≤1 := by
  have h := equalityPolynomial_degree left (coordinatePolynomial base j)
    (fun i => if i=j then 1 else 0) (coordinatePolynomial_degree base j)
  simpa using h

theorem terminal_parts_polynomial (platform : I1.PlatformWord64)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (claims : Array aspis_core.field.QM31 84#usize) (point zc : Array aspis_core.field.QM31 10#usize)
    (lambda chi theta mu comp h1 active g out : aspis_core.field.QM31)
    (c1 : Array aspis_core.field.QM31 16#usize) (mask : Array aspis_core.field.QM31 10#usize)
    (cc : CanonQM31 comp) (ch : CanonQM31 h1) (ca : CanonQM31 active) (cm : CanonQM31 mu)
    (hp : ∀ y ∈ point.val, CanonQM31 y) (hz : ∀ y ∈ zc.val, CanonQM31 y)
    (p : Fin 10 → Polynomial QM31Exact) (pc ph pa : Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i : Fin 10, (p i).eval x=absQM31 point[i.val]!)
    (ec : pc.eval x=absQM31 comp) (eh : ph.eval x=absQM31 h1) (ea : pa.eval x=absQM31 active)
    (composition : aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts sp claims point lambda chi theta=
      ok (.Ok (comp,c1,mask,g,h1,active)))
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.terminal_parts sp claims point lambda chi theta zc mu=
      ok (.Ok (out,c1,mask,g))) :
    CanonQM31 out ∧ absQM31 out=(terminalPartsPolynomial (absQM31 mu)
      (equalityPolynomial (fun i => absQM31 zc[i.val]!) p) pc ph pa).eval x := by
  obtain ⟨co,eo⟩ := terminal_parts_readback platform sp claims point zc lambda chi theta mu comp h1 active g out c1 mask
    cc ch ca cm hp hz composition success
  refine ⟨co,?_⟩
  rw [eo,equalityPrefix_polynomial_eval zc point p x ep]
  simp only [terminalPartsPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_sub,Polynomial.eval_one,ec,eh,ea]

#print axioms equalityPrefix_polynomial_eval
#print axioms equality_line_degree
#print axioms terminal_parts_polynomial
end I3
