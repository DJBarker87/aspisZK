import I3CompleteCompositionModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem completeCompositionPolynomial_degree
    (sp : DigestPublic) (lambda : aspis_core.field.QM31) (chi theta : QM31Exact)
    (p coord : Nat → Polynomial QM31Exact) (dh dl : Nat) (disjoint : dh+dl ≤ 1)
    (hh : ∀ j, (pointHighPolynomial coord j).natDegree ≤ dh)
    (hl : ∀ j, (pointLowPolynomial coord j).natDegree ≤ dl)
    (h0 : ∀ j, j < 28 → (p j).natDegree ≤ 1)
    (h1 : ∀ j, j < 16 → (p (28+j)).natDegree ≤ 10)
    (h2 : ∀ j, j < 16 → (p (56+j)).natDegree ≤ 1) :
    (completeCompositionPolynomial sp lambda chi theta p coord).natDegree ≤ 26 := by
  have hz : ∀ j, (selectedOpeningPolynomial p 0 j).natDegree ≤ 1 :=
    guardedPolynomial_degree _ 16 1 (by intro j hj; simpa using h0 j (by omega))
  have hs : ∀ j, (selectedOpeningPolynomial p 1 j).natDegree ≤ 10 :=
    guardedPolynomial_degree _ 16 10 h1
  have hx : ∀ j, (selectedOpeningPolynomial p 2 j).natDegree ≤ 1 :=
    guardedPolynomial_degree _ 16 1 h2
  have hh1 : ∀ j, (pointHighPolynomial coord j).natDegree ≤ 1 := fun j => (hh j).trans (by omega)
  have hl1 : ∀ j, (pointLowPolynomial coord j).natDegree ≤ 1 := fun j => (hl j).trans (by omega)
  exact assembledCompositionPolynomial_degree sp lambda chi theta _ _ _ _ _ _ _ _ _ dh dl disjoint hh hl hz hs hx
    (publicDigestPolynomial_degree sp _ _ _ hh1 hl1 hz) (h0 26 (by decide))

#print axioms completeCompositionPolynomial_degree
end I3
