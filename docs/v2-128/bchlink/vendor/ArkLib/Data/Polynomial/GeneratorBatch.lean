-- Modified for the Aspis V2 proximity proof on Lean 4.36.0-rc2.
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.BigOperators
@[expose] public section

namespace Polynomial

variable {F : Type*} [Field F] {k d : ℕ}

/-- Combine a polynomial family with a vector of scalar weights.
`GeneratorBatch.batch` implements the same operation with computable polynomials. -/
noncomputable abbrev generatorBatch (f : Fin k → F[X]) (w : Fin k → F) : F[X] :=
  ∑ i, w i • f i

/-- Evaluation of a batch is the weighted sum of the original evaluations. -/
theorem generatorBatch_eval (f : Fin k → F[X]) (w : Fin k → F) (ζ : F) :
    (generatorBatch f w).eval ζ = ∑ i, w i * (f i).eval ζ := by
  simp [generatorBatch, eval_finsetSum, eval_smul, smul_eq_mul]

/-- Mapping a batch maps its polynomials and its scalar weights. -/
theorem generatorBatch_map {E : Type*} [Field E] (f : Fin k → F[X]) (φ : F →+* E)
    (w : Fin k → F) :
    (generatorBatch f w).map φ = generatorBatch (fun i => (f i).map φ) (φ ∘ w) := by
  simp [generatorBatch, smul_eq_C_mul, Polynomial.map_sum]

/-- A weighted sum preserves a strict degree budget. -/
theorem degree_generatorBatch_lt (f : Fin k → F[X]) (w : Fin k → F) (d : ℕ)
    (hf : ∀ i, (f i).degree < d) : (generatorBatch f w).degree < d := by
  rw [← mem_degreeLT]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_degreeLT.mpr (hf i))

/-! ## Power weights -/

/-- Combine a polynomial family using successive powers of a scalar challenge.
Mathlib polynomial arithmetic is noncomputable; `GeneratorBatch.batch` gives an executable model. -/
noncomputable def powerBatch (f : Fin k → F[X]) (α : F) : F[X] :=
  generatorBatch f (fun i => α ^ i.val)

/-- The virtual evaluation of a batch is the corresponding weighted sum. -/
theorem powerBatch_eval (f : Fin k → F[X]) (α ζ : F) :
    (powerBatch f α).eval ζ = ∑ i, α ^ i.val * (f i).eval ζ := by
  exact generatorBatch_eval f _ ζ

/-- Mapping a batch batches the mapped polynomials at the mapped challenge. -/
theorem powerBatch_map {E : Type*} [Field E] (f : Fin k → F[X]) (φ : F →+* E) (α : F) :
    (powerBatch f α).map φ = powerBatch (fun i => (f i).map φ) (φ α) := by
  simpa only [powerBatch, Function.comp_def, map_pow] using
    generatorBatch_map f φ (fun i => α ^ i.val)

/-- Batching preserves a strict degree budget, including the zero budget and empty family. -/
theorem degree_powerBatch_lt (f : Fin k → F[X]) (α : F) (d : ℕ)
    (hf : ∀ i, (f i).degree < d) : (powerBatch f α).degree < d := by
  exact degree_generatorBatch_lt f _ d hf

end Polynomial
