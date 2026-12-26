-- Modified for the Aspis V2 proximity proof on Lean 4.36.0-rc2.
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module
public import ArkLib.Data.CodingTheory.ReedSolomon.Agreement
@[expose] public section

namespace ProximityGap

open Polynomial ReedSolomon

variable {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] [decF : DecidableEq F]

/-- The number of polynomial agreements is invariant under coordinate reindexing. -/
theorem polynomialAgreementSet_card_comp_equiv (e : κ ≃ ι) (domain : ι ↪ F)
    (w : ι → F) (P : F[X]) :
    (polynomialAgreementSet (e.toEmbedding.trans domain) (w ∘ e) P).card =
      (polynomialAgreementSet domain w P).card := by
  classical
  apply Finset.card_nbij' e e.symm
  · intro i hi
    simpa [mem_polynomialAgreementSet] using hi
  · intro i hi
    simpa [mem_polynomialAgreementSet] using hi
  · intro i _
    simp
  · intro i _
    simp
end ProximityGap
