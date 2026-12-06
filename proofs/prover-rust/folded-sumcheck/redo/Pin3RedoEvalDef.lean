import I3OracleTerms

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pin3Redo
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

private lemma eval_sum3 (a b c : Polynomial QM31Exact) (k x : QM31Exact) :
    (a + C k * b + c).eval x = a.eval x + k * b.eval x + c.eval x := by
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

private lemma eval_comp_const (p q r s : Polynomial QM31Exact) (x : QM31Exact) :
    (p.comp q + r.comp s).eval x = (p.comp (C (q.eval x)) + r.comp (C (s.eval x))).eval 0 := by
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_comp,
    Polynomial.eval_comp, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_C]

attribute [local irreducible] I3.completeTerminalPolynomial I3.selectedMaskPolynomial
  I3.actualMaskPolynomial I3.actualTerminalPolynomial
  I3.extraSidePolynomial

/-- Pure mathematical composition function for the host oracle `closure_3` at fixed
    `(sp, c, eta, coefficients)`, matching `I3.completeOraclePolynomial` on constant polynomials. -/
def hostEvalCompose (sp : I3.DigestPublic)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact) :
    QM31Exact :=
  let lanes : Nat → Nat → Polynomial QM31Exact := fun w l =>
    if hw : w < 3 then if hl : l < 29 then C (claims ⟨w, hw⟩ ⟨l, hl⟩) else 0 else 0
  let coord : Nat → Polynomial QM31Exact := fun i =>
    if hi : i < 10 then C (pt ⟨i, hi⟩) else 0
  (I3.selectedMaskPolynomial (lanes 0) (fun i => lanes 0 (16 + i)) (lanes 0 27) coord +
    C (absQM31 eta) *
      I3.completeTerminalPolynomial sp c.lambda (absQM31 c.chi) (absQM31 c.theta)
        (absQM31 c.mu) (fun i => absQM31 c.zc[i.val]!)
        (I3.flattenPolynomial lanes) coord +
    I3.extraPolynomial coefficients (coord 8) (coord 9)).eval 0

theorem hostEvalCompose_eq_sum (sp : I3.DigestPublic)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact) :
    let lanes : Nat → Nat → Polynomial QM31Exact := fun w l =>
      if hw : w < 3 then if hl : l < 29 then C (claims ⟨w, hw⟩ ⟨l, hl⟩) else 0 else 0
    let coord : Nat → Polynomial QM31Exact := fun i =>
      if hi : i < 10 then C (pt ⟨i, hi⟩) else 0
    hostEvalCompose sp c eta coefficients claims pt =
      (I3.selectedMaskPolynomial (lanes 0) (fun i => lanes 0 (16 + i)) (lanes 0 27) coord).eval 0 +
      absQM31 eta *
        (I3.completeTerminalPolynomial sp c.lambda (absQM31 c.chi) (absQM31 c.theta)
          (absQM31 c.mu) (fun i => absQM31 c.zc[i.val]!)
          (I3.flattenPolynomial lanes) coord).eval 0 +
      (I3.extraPolynomial coefficients (coord 8) (coord 9)).eval 0 := by
  unfold hostEvalCompose
  exact eval_sum3 _ _ _ _ 0

theorem actualOracleSum_eq_sum (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) :
    (I3.actualMaskPolynomial columns coord +
      C (absQM31 eta) * I3.actualTerminalPolynomial sp columns c coord +
      I3.actualExtraPolynomial coefficients coord).eval x =
      (I3.actualMaskPolynomial columns coord).eval x +
      absQM31 eta * (I3.actualTerminalPolynomial sp columns c coord).eval x +
      (I3.actualExtraPolynomial coefficients coord).eval x :=
  eval_sum3 (I3.actualMaskPolynomial columns coord)
    (I3.actualTerminalPolynomial sp columns c coord)
    (I3.actualExtraPolynomial coefficients coord) (absQM31 eta) x

theorem actualExtraPolynomial_eval_eq (coefficients : Array aspis_core.field.QM31 1024#usize)
    (coord coordC : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (h8 : C ((coord 8).eval x) = coordC 8) (h9 : C ((coord 9).eval x) = coordC 9) :
    (I3.actualExtraPolynomial coefficients coord).eval x =
      (I3.extraPolynomial coefficients (coordC 8) (coordC 9)).eval 0 := by
  change ((I3.extraSidePolynomial coefficients 0).comp (coord 8) +
      (I3.extraSidePolynomial coefficients 1).comp (coord 9)).eval x =
    ((I3.extraSidePolynomial coefficients 0).comp (coordC 8) +
      (I3.extraSidePolynomial coefficients 1).comp (coordC 9)).eval 0
  rw [← h8, ← h9]
  exact eval_comp_const _ _ _ _ x

end Pin3Redo
