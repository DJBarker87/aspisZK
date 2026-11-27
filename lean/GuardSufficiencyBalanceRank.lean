import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Pure final step of S2's rank argument: restricting an image to one
surjective scalar equation removes exactly one dimension. The 214 unbalanced
rank premise is ADDED and remains an open interpolation/decomposition goal. -/
noncomputable section
namespace PTOP.GuardSufficiencyBalanceRank
open Module
variable {f Z Y : Type*} [Field f] [AddCommGroup Z] [Module f Z]
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]

/-- No finite-dimensionality or rank premise is needed for this exact image. -/
theorem image_zero_equation (L : Z →ₗ[f] Y) (inactive : Y →ₗ[f] f) :
    (inactive.comp L).ker.map L = L.range ⊓ inactive.ker := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,rfl⟩,hz⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨z,hz,rfl⟩

/-- The scalar equation restricted to an image is onto when one source vector
has scalar coordinate1. This is the role of guard4's used[0] after its entry
identification, not an assumption of a whole214-column right inverse. -/
theorem equation_on_image_onto (L : Z →ₗ[f] Y) (inactive : Y →ₗ[f] f)
    (z : Z) (AddedInactiveWitness : inactive (L z) = 1) :
    Function.Surjective (inactive.domRestrict L.range) := by
  intro a
  refine ⟨⟨a • L z, L.range.smul_mem a ⟨z,rfl⟩⟩,?_⟩
  change inactive (a • L z) = a
  rw [map_smul, AddedInactiveWitness, smul_eq_mul, mul_one]

/-- Rank-nullity on the image, stated as an addition to avoid truncated
subtraction. This removes precisely the inactive scalar dimension. -/
theorem balanced_rank_add_one (L : Z →ₗ[f] Y) (inactive : Y →ₗ[f] f)
    (z : Z) (AddedInactiveWitness : inactive (L z) = 1) :
    finrank f ((inactive.comp L).ker.map L) + 1 = finrank f L.range := by
  let J := inactive.domRestrict L.range
  have hk : J.ker.map L.range.subtype = L.range ⊓ inactive.ker := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,hv⟩
    · rintro ⟨hy,hj⟩
      exact ⟨⟨y,hy⟩,hj,rfl⟩
  have h := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (equation_on_image_onto L inactive z AddedInactiveWitness)] at h
  rw [← image_zero_equation L inactive] at hk
  -- Isolate subtype transport at the target image, rather than guessing the
  -- backwards polymorphic rewrite inside rank-nullity.
  rw [← hk, Submodule.finrank_map_subtype_eq]
  simpa only [finrank_top, finrank_self, Nat.add_comm] using h

/-- The last numerical step toward S2, conditional on the separate unbalanced
rank decomposition and inactive-row witness. -/
theorem balanced_rank_213 (L : Z →ₗ[f] Y) (inactive : Y →ₗ[f] f)
    (z : Z) (AddedInactiveWitness : inactive (L z) = 1)
    (AddedUnbalancedRank214 : finrank f L.range = 214) :
    finrank f ((inactive.comp L).ker.map L) = 213 := by
  have h := balanced_rank_add_one L inactive z AddedInactiveWitness
  rw [AddedUnbalancedRank214] at h
  omega

#print axioms image_zero_equation
#print axioms equation_on_image_onto
#print axioms balanced_rank_add_one
#print axioms balanced_rank_213
end PTOP.GuardSufficiencyBalanceRank
