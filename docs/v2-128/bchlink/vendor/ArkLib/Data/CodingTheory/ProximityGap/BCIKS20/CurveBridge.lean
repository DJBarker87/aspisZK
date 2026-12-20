-- Modified for the Aspis V2 proximity proof on Lean 4.36.0-rc2.
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module
public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.AffineLines.JohnsonBridge
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Curves
@[expose] public section

namespace ProximityGap
open Polynomial ReedSolomon ReedSolomon.HiddenDerivative

/-- Exact power agreement is invariant under a bijection of coordinates. -/
theorem hasExactPowerAgreement_of_comp_equiv
    {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] [DecidableEq F]
    (e : κ ≃ ι) (domain : ι ↪ F) {ℓ k : ℕ} (w : Fin (ℓ + 1) → ι → F)
    (z : F) (Q : F[X])
    (h : HasExactPowerAgreement (e.toEmbedding.trans domain) (fun t ↦ w t ∘ e)
      (RingHom.id F) k z Q) :
    HasExactPowerAgreement domain w (RingHom.id F) k z Q := by
  classical
  obtain ⟨P, hP, heq, hset⟩ := (hasExactPowerAgreement_id_iff _ _ _ _ _).mp h
  refine (hasExactPowerAgreement_id_iff _ _ _ _ _).mpr ⟨P, hP, heq, ?_⟩
  ext i
  have hi := congrArg (e.symm i ∈ ·) hset
  simpa [mem_polynomialAgreementSet, commonCurveAgreementSet, powerBatchedWord] using hi

/-- The Johnson curve exception bound on an arbitrary finite evaluation domain. -/
theorem exists_johnson_curve_exactPowerAgreement_of_fintype
    {ι F : Type} [Fintype ι] [Field F] [decF : DecidableEq F]
    {D A ℓ : ℕ} {eta : ℝ}
    (domain : ι ↪ F) (values : Fin (ℓ + 1) → ι → F)
    (hD : 1 ≤ D) (hDn : D ≤ Fintype.card ι - 2) (heta : 0 < eta)
    (hthreshold : johnsonAgreement (Fintype.card ι) D eta * Fintype.card ι ≤ A) :
    ∃ exceptional : Finset F,
      (exceptional.card : ℝ) ≤ ℓ *
        johnsonSuccExceptionCount (Fintype.card ι) D A eta ∧
      ∀ z ∉ exceptional, ∀ P : F[X], P.degree < D + 1 →
        A ≤ (polynomialAgreementSet domain (powerBatchedWord values z) P).card →
        HasExactPowerAgreement domain values (RingHom.id F) (D + 1) z P := by
  have hdec : (fun a b : F ↦ Classical.propDecidable (a = b)) = decF := Subsingleton.elim _ _
  cases hdec
  classical
  by_cases hAn : A ≤ Fintype.card ι
  swap
  · refine ⟨∅, ?_, fun z hz P hP hA ↦ ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      unfold johnsonSuccExceptionCount johnsonTheta
      positivity
    · exact (hAn (hA.trans (Finset.card_le_univ _))).elim
  let e := (Fintype.equivFin ι).symm
  obtain ⟨ex, hcard, hgood⟩ := exists_johnson_curve_exactPowerAgreement
    (e.toEmbedding.trans domain) (fun t ↦ values t ∘ e) hD hDn heta hthreshold
  refine ⟨ex, hcard, fun z hz P hP hA ↦ ?_⟩
  apply hasExactPowerAgreement_of_comp_equiv e domain values z P
  apply hgood z hz P hP
  change A ≤ (polynomialAgreementSet (e.toEmbedding.trans domain)
    (powerBatchedWord values z ∘ e) P).card
  rwa [polynomialAgreementSet_card_comp_equiv]
end ProximityGap
