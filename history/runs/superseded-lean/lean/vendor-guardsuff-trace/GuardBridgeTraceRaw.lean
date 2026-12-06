import GuardSufficiencyOwn
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Finite linear-map semantics for the raw private and eligible column scans.
These definitions expose the exact raw span/containment cores. Attachment of
native arrays and decoded own weights to these maps is still required. -/
noncomputable section
namespace PTOP.GuardBridgeTraceRaw
open PTOP.GuardSufficiencyOwn
attribute [local instance] Classical.propDecidable Classical.decEq
variable {f : Type*} [Field f]

def privateMap (raw : Fin 1024 → Fin 112 → f) (inactive : Set (Fin 1024))
    (d : Fin 1024) : (Fin 1024 → f) →ₗ[f] (Fin 112 → f) :=
  Matrix.mulVecLin (Matrix.of fun i r => balancedColumn raw inactive d r i)

def eligibleMap (raw : Fin 1024 → Fin 112 → f) (inactive : Set (Fin 1024))
    (d : Fin 1024) (rows : Finset (Fin 1024)) :
    (Fin 1024 → f) →ₗ[f] (Fin 112 → f) :=
  Matrix.mulVecLin (Matrix.of fun i r => if r∈rows then balancedColumn raw inactive d r i else 0)

theorem matrix_range (M : Matrix (Fin 112) (Fin 1024) f) :
    M.mulVecLin.range = Submodule.span f (Set.range M.col) := Matrix.range_mulVecLin M

/-- Full raw range, before omitting the dependent zero column. -/
theorem private_range_all (raw : Fin 1024 → Fin 112 → f)
    (inactive : Set (Fin 1024)) (d : Fin 1024) :
    (privateMap raw inactive d).range =
      Submodule.span f (Set.range (balancedColumn raw inactive d)) := by
  rw [privateMap,matrix_range]
  rfl

/-- Exact AddedPrivateMapRange type at the explicit private column scan. -/
theorem private_range (raw : Fin 1024 → Fin 112 → f)
    (inactive : Set (Fin 1024)) (AddedRow1023Inactive : (1023 : Fin 1024) ∈ inactive) :
    (privateMap raw inactive 1023).range = Submodule.span f
      (Set.range (fun r : {r : Fin 1024 // r≠1023} => balancedColumn raw inactive 1023 r)) := by
  rw [private_range_all]
  exact (omit_pivot_span raw inactive 1023 AddedRow1023Inactive).symm

/-- Eligible rows are a subset of private directions, including the rank-deficient case. -/
theorem eligible_containment (raw : Fin 1024 → Fin 112 → f)
    (inactive : Set (Fin 1024)) (d : Fin 1024) (rows : Finset (Fin 1024)) :
    (eligibleMap raw inactive d rows).range ≤ (privateMap raw inactive d).range := by
  rw [private_range_all,eligibleMap,matrix_range]
  apply Submodule.span_le.mpr
  rintro x ⟨r,rfl⟩
  by_cases hr : r∈rows
  · change (fun i => if r∈rows then balancedColumn raw inactive d r i else 0) ∈ _
    simp only [if_pos hr]
    exact Submodule.subset_span ⟨r,rfl⟩
  · change (fun i => if r∈rows then balancedColumn raw inactive d r i else 0) ∈ _
    simp only [if_neg hr]
    exact Submodule.zero_mem _

/-- The native guard's full-width fast branch needs no private-rank computation:
containment and the 112-coordinate ceiling already force rank equality. -/
theorem rank_equality_from_lazy_comparison (raw : Fin 1024 → Fin 112 → f)
    (inactive : Set (Fin 1024)) (rows : Finset (Fin 1024))
    (PassedRankBranch : Module.finrank f (eligibleMap raw inactive 1023 rows).range < 112 →
      Module.finrank f (eligibleMap raw inactive 1023 rows).range =
        Module.finrank f (privateMap raw inactive 1023).range) :
    Module.finrank f (eligibleMap raw inactive 1023 rows).range =
      Module.finrank f (privateMap raw inactive 1023).range := by
  by_cases h : Module.finrank f (eligibleMap raw inactive 1023 rows).range < 112
  · exact PassedRankBranch h
  · have he := Submodule.finrank_le (eligibleMap raw inactive 1023 rows).range
    have hp := Submodule.finrank_le (privateMap raw inactive 1023).range
    have hl := Submodule.finrank_mono (eligible_containment raw inactive 1023 rows)
    simp only [Module.finrank_pi,Fintype.card_fin,Module.finrank_self,mul_one] at he hp
    omega

#print axioms private_range_all
#print axioms private_range
#print axioms eligible_containment
#print axioms rank_equality_from_lazy_comparison
end PTOP.GuardBridgeTraceRaw
