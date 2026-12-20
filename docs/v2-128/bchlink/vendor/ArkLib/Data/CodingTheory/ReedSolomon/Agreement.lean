-- Modified for the Aspis V2 proximity proof on Lean 4.36.0-rc2.
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Real.Basic
@[expose] public section

namespace ReedSolomon

noncomputable section

open Polynomial

/-- A field `L` inside `F`, through `algebraMap`, as an evaluation domain. -/
def algebraMapDomain (L F : Type*) [Field L] [Semiring F] [Nontrivial F] [Algebra L F] :
    L ↪ F :=
  ⟨algebraMap L F, (algebraMap L F).injective⟩

/-- The domain point `x ∈ L` is the image of `x` in `F`. -/
@[simp]
theorem algebraMapDomain_apply {L F : Type*} [Field L] [Semiring F] [Nontrivial F]
    [Algebra L F] (x : L) : algebraMapDomain L F x = algebraMap L F x :=
  rfl

/-- The full set of positions where `P` agrees with a received word. -/
def polynomialAgreementSet {F : Type*} [Semiring F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (domain : ι ↪ F) (received : ι → F) (P : F[X]) : Finset ι :=
  Finset.univ.filter fun i ↦ P.eval (domain i) = received i

/-- The positions where two message polynomials simultaneously agree with two received words. -/
def commonPolynomialAgreementSet {F : Type*} [Semiring F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (domain : ι ↪ F) (f g : ι → F) (F₀ G₀ : F[X]) : Finset ι :=
  Finset.univ.filter fun i ↦ F₀.eval (domain i) = f i ∧ G₀.eval (domain i) = g i

/-- Membership in the agreement set is exactly the evaluation equality. -/
@[simp] theorem mem_polynomialAgreementSet
    {F ι : Type*} [Semiring F] [DecidableEq F] [Fintype ι]
    (domain : ι ↪ F) (received : ι → F) (P : F[X]) (i : ι) :
    i ∈ polynomialAgreementSet domain received P ↔ P.eval (domain i) = received i := by
  simp [polynomialAgreementSet]

/-- Common agreement keeps both equalities at the same coordinate. -/
@[simp] theorem mem_commonPolynomialAgreementSet
    {F ι : Type*} [Semiring F] [DecidableEq F] [Fintype ι]
    (domain : ι ↪ F) (f g : ι → F) (P Q : F[X]) (i : ι) :
    i ∈ commonPolynomialAgreementSet domain f g P Q ↔
      P.eval (domain i) = f i ∧ Q.eval (domain i) = g i := by
  simp [commonPolynomialAgreementSet]

/-- The common set is the intersection of the two individual agreement sets. -/
theorem commonPolynomialAgreementSet_eq_inter
    {F ι : Type*} [Semiring F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (domain : ι ↪ F) (f g : ι → F) (P Q : F[X]) :
    commonPolynomialAgreementSet domain f g P Q =
      polynomialAgreementSet domain f P ∩ polynomialAgreementSet domain g Q := by
  ext i
  simp

/-- Applying an injective ring hom `φ` to the evaluation points, the received word, and the
coefficients of `P` does not change the agreement set. -/
theorem polynomialAgreementSet_map
    {F E ι : Type*} [Semiring F] [Semiring E] [DecidableEq F] [DecidableEq E] [Fintype ι]
    (domain : ι ↪ F) (φ : F →+* E) (hφ : Function.Injective φ)
    (received : ι → F) (P : F[X]) :
    polynomialAgreementSet (domain.trans ⟨φ, hφ⟩) (fun i ↦ φ (received i)) (P.map φ) =
      polynomialAgreementSet domain received P := by
  ext i
  simp [eval_map, eval₂_at_apply, hφ.eq_iff]

end
end ReedSolomon
