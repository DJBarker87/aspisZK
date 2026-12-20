-- Modified for the Aspis V2 proximity proof on Lean 4.36.0-rc2.
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.ExtensionDescent
public import ArkLib.Data.CodingTheory.ReedSolomon.PowerAgreement
@[expose] public section

noncomputable section

open Polynomial

namespace ReedSolomon

variable {F E : Type*} [Field F] [Field E] [DecidableEq F] [DecidableEq E] {n k : ℕ}

omit [DecidableEq F] [DecidableEq E] in
/-- Degree-one power batching of two words is their correlated line. -/
theorem powerBatchedWord_pair_eq (f g : Fin n → F) (ι : F →+* E) (z : E) :
    powerBatchedWord (fun t i ↦ ι (![f, g] t i)) z =
      (fun i ↦ ι (f i) + z * ι (g i)) := by
  funext i
  simp [powerBatchedWord, Fin.sum_univ_two]

/-- An exact correlated-pair witness gives exact degree-one power agreement. -/
theorem powerAgreement_one_of_exactCorrelatedPair
    (domain : Fin n ↪ F) (f g : Fin n → F) (ι : F →+* E) (z : E) (Q : E[X])
    (h : HasExactCorrelatedPair domain f g ι k z Q) :
    HasExactPowerAgreement domain ![f, g] ι k z Q := by
  obtain ⟨pair, hdeg0, hdeg1, hQ, hagree⟩ := h
  let P : Fin 2 → F[X] := ![pair.1, pair.2]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> assumption
  · simpa [P, Polynomial.powerBatch, correlatedPairSpecialization,
      Fin.sum_univ_two, Polynomial.smul_eq_C_mul] using hQ
  · rw [powerBatchedWord_pair_eq f g ι z]
    simpa [P, commonCurveAgreementSet, commonPolynomialAgreementSet,
      Fin.forall_fin_two] using hagree

/-- Exact power agreement for two constituents is exact correlated-pair agreement. -/
theorem exactCorrelatedPair_of_powerAgreement_one
    (domain : Fin n ↪ F) (w : Fin 2 → Fin n → F) (ι : F →+* E) (z : E) (Q : E[X])
    (h : HasExactPowerAgreement domain w ι k z Q) :
    HasExactCorrelatedPair domain (w 0) (w 1) ι k z Q := by
  obtain ⟨P, hdeg, hQ, hagree⟩ := h
  refine ⟨(P 0, P 1), hdeg 0, hdeg 1, ?_, ?_⟩
  · simpa [Polynomial.powerBatch, correlatedPairSpecialization, Fin.sum_univ_two,
      Polynomial.smul_eq_C_mul] using hQ
  · have hw : powerBatchedWord (fun t i ↦ ι (w t i)) z =
        (fun i ↦ ι (w 0 i) + z * ι (w 1 i)) := by
      have hw : w = ![w 0, w 1] := by
        funext t
        fin_cases t <;> rfl
      rw [hw]
      exact powerBatchedWord_pair_eq (w 0) (w 1) ι z
    rw [hw] at hagree
    simpa [commonCurveAgreementSet, commonPolynomialAgreementSet,
      Fin.forall_fin_two] using hagree

end ReedSolomon
end
