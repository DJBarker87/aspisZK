import TerminalMap42l
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] assembledCompositionPolynomial completeCompositionPolynomial completeTerminalPolynomial

theorem freeze_apply42 (z : QM31Exact) (p : Polynomial QM31Exact) : freeze42 z p = C (p.eval z) := rfl

theorem completeTerminalPolynomial_eval42 (sp : DigestPublic) (lambda : aspis_core.field.QM31)
    (chi theta mu : QM31Exact) (zc : Fin 10 → QM31Exact)
    (p coord : Nat → Polynomial QM31Exact) (z : QM31Exact) :
    (completeTerminalPolynomial sp lambda chi theta mu zc p coord).eval z =
    (completeTerminalPolynomial sp lambda chi theta mu zc
      (fun i => C ((p i).eval z)) (fun i => C ((coord i).eval z))).eval 0 := by
  have h := congrArg (fun q : Polynomial QM31Exact => q.eval 0)
    (completeTerminalPolynomial_map42 (freeze42 z) (freeze_C42 z) sp lambda chi theta mu zc p coord)
  simpa only [freeze_apply42, Polynomial.eval_C] using h

theorem selectedOpening_congr42 (p q : Nat → Polynomial QM31Exact)
    (hp : ∀ w, w < 3 → ∀ l, l < 16 → p (w*28+l) = q (w*28+l)) (w : Nat) (hw : w < 3) :
    selectedOpeningPolynomial p w = selectedOpeningPolynomial q w := by
  funext j
  unfold selectedOpeningPolynomial guardedPolynomial
  split_ifs with hj
  · exact hp w hw j hj
  · rfl

theorem pointSelectors_congr42 (p q : Nat → Polynomial QM31Exact)
    (hc : ∀ i : Fin 10, p i.val = q i.val) :
    pointHighPolynomial p = pointHighPolynomial q ∧ pointLowPolynomial p = pointLowPolynomial q := by
  constructor
  · funext r
    exact selectorTree_congr p q 6 r (fun i hi => hc ⟨i, by omega⟩)
  · funext r
    exact selectorTree_congr (fun j => p (6+j)) (fun j => q (6+j)) 4 r (fun i hi => hc ⟨6+i, by omega⟩)

theorem completeComposition_congr42 (sp : DigestPublic) (lambda : aspis_core.field.QM31)
    (chi theta : QM31Exact) (p q cp cq : Nat → Polynomial QM31Exact)
    (hp : ∀ w, w < 3 → ∀ l, l < 16 → p (w*28+l) = q (w*28+l))
    (hh : p 26 = q 26) (hc : ∀ i : Fin 10, cp i.val = cq i.val) :
    completeCompositionPolynomial sp lambda chi theta p cp = completeCompositionPolynomial sp lambda chi theta q cq := by
  obtain ⟨hhigh,hlow⟩ := pointSelectors_congr42 cp cq hc
  unfold completeCompositionPolynomial
  rw [hhigh, hlow, selectedOpening_congr42 p q hp 0 (by omega),
    selectedOpening_congr42 p q hp 1 (by omega), selectedOpening_congr42 p q hp 2 (by omega), hh]

theorem completeTerminal_congr42 (sp : DigestPublic) (lambda : aspis_core.field.QM31)
    (chi theta mu : QM31Exact) (zc : Fin 10 → QM31Exact)
    (p q cp cq : Nat → Polynomial QM31Exact)
    (hp : ∀ w, w < 3 → ∀ l, l < 16 → p (w*28+l) = q (w*28+l))
    (hh : p 26 = q 26) (hc : ∀ i : Fin 10, cp i.val = cq i.val) :
    completeTerminalPolynomial sp lambda chi theta mu zc p cp = completeTerminalPolynomial sp lambda chi theta mu zc q cq := by
  have he : equalityPolynomial zc (fun i : Fin 10 => cp i.val) =
      equalityPolynomial zc (fun i : Fin 10 => cq i.val) := congrArg (equalityPolynomial zc) (funext hc)
  obtain ⟨hhigh,hlow⟩ := pointSelectors_congr42 cp cq hc
  unfold completeTerminalPolynomial
  rw [he, completeComposition_congr42 sp lambda chi theta p q cp cq hp hh hc, hh, hhigh, hlow]

#print axioms completeTerminalPolynomial_eval42
#print axioms completeTerminal_congr42
end I3
