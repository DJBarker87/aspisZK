import GuardSufficiencyResidualReduction
import Mathlib.LinearAlgebra.Dimension.Free

/-! Physical lower bound1120+213*8, retaining exact source compensation,
projection and coordinate identities. This is not an attachment to DesignData.
No physical rank2824 premise is assumed. -/
noncomputable section
namespace PTOP.GuardSufficiencyPhysicalLower
open Module PTOP.GuardSufficiencyResidualReduction
variable {f E : Type*} [Field f] [Field E] [Algebra f E] [FiniteDimensional f E]

/-- Scalar restriction of the already-established aggregate rank. -/
theorem aggregate_base_rank (PQ : (Fin 1023 → E) →ₗ[E] (Fin 261 → E))
    (AddedTower : finrank f E = 8) (aggregateRank : finrank E PQ.range = 213) :
    finrank f (PQ.restrictScalars f).range = 1704 := by
  have h := Module.finrank_mul_finrank f E PQ.range
  rw [AddedTower,aggregateRank] at h
  have heq : (PQ.restrictScalars f).range = PQ.range.restrictScalars f := by
    ext y
    rfl
  rw [heq]
  exact h.symm

section Projection
variable {Z X Y B U : Type*}
  [AddCommGroup Z] [Module f Z] [FiniteDimensional f Z]
  [AddCommGroup X] [Module f X] [FiniteDimensional f X]
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]
  [AddCommGroup B] [Module f B] [FiniteDimensional f B]
  [AddCommGroup U] [Module f U]

/-- Projecting an image partitions its rank into own and zero-own parts. -/
theorem image_projection_rank (Ld : Z →ₗ[f] Y) (own : Y →ₗ[f] X) :
    finrank f Ld.range = finrank f (own.comp Ld).range +
      finrank f ((own.comp Ld).ker.map Ld) := by
  have h := rank_exchange (own.comp Ld) Ld
  have hz : Ld.ker.map (own.comp Ld) = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨z,hz,rfl⟩
    change own (Ld z) = 0
    change Ld z = 0 at hz
    rw [hz,map_zero]
  rw [hz,finrank_bot,zero_add] at h
  omega

/-- Source-associated aggregate directions contribute an independent image
inside the zero-own part. The exact factorization and coordinate injection
remain explicit; no desired lower rank is encoded in either one. -/
theorem physical_rank_lower (Ld : Z →ₗ[f] Y) (own : Y →ₗ[f] X)
    (ownLift : X →ₗ[f] Z) (Qmap : U →ₗ[f] B)
    (aggregateSources : U →ₗ[f] Z) (embed : B →ₗ[f] Y)
    (AddedOwnSection : (own.comp Ld).comp ownLift = LinearMap.id)
    (AddedAggregateEntries : Ld.comp aggregateSources = embed.comp Qmap)
    (AddedAggregateOwnZero : own.comp embed = 0)
    (AddedEmbeddingInjective : Function.Injective embed) :
    finrank f X + finrank f Qmap.range ≤ finrank f Ld.range := by
  have ho : Function.Surjective (own.comp Ld) := by
    intro x
    exact ⟨ownLift x,DFunLike.congr_fun AddedOwnSection x⟩
  have hs := image_projection_rank Ld own
  rw [LinearMap.range_eq_top.mpr ho,finrank_top] at hs
  have hle : Qmap.range.map embed ≤ (own.comp Ld).ker.map Ld := by
    rintro _ ⟨b,⟨u,rfl⟩,rfl⟩
    have he : Ld (aggregateSources u) = embed (Qmap u) :=
      DFunLike.congr_fun AddedAggregateEntries u
    refine ⟨aggregateSources u,?_,he⟩
    change own (Ld (aggregateSources u)) = 0
    rw [he]
    exact DFunLike.congr_fun AddedAggregateOwnZero (Qmap u)
  have hk : (embed.domRestrict Qmap.range).ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro x y hxy
    exact Subtype.ext (AddedEmbeddingInjective hxy)
  have hd := (embed.domRestrict Qmap.range).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,hk,finrank_bot,add_zero] at hd
  have hm := Submodule.finrank_mono hle
  omega
end Projection

/-- The numerical physical lower bound needed to erase R_EEnd. All retained
identities describe actual source maps/coordinates to be attached, not rank.
The aggregateRank argument is supplied by the existing source-shaped g35
result only AFTER its PQ and physical coordinates are identified. -/
theorem physical_lower2824 {Z Y : Type*}
    [AddCommGroup Z] [Module f Z] [FiniteDimensional f Z]
    [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]
    (Ld : Z →ₗ[f] Y) (own : Y →ₗ[f] (Fin 10 → Fin 112 → f))
    (ownLift : (Fin 10 → Fin 112 → f) →ₗ[f] Z)
    (PQ : (Fin 1023 → E) →ₗ[E] (Fin 261 → E))
    (aggregateSources : (Fin 1023 → E) →ₗ[f] Z)
    (embed : (Fin 261 → E) →ₗ[f] Y)
    (AddedTower : finrank f E = 8)
    (AddedOwnSection : (own.comp Ld).comp ownLift = LinearMap.id)
    (AddedAggregateEntries : Ld.comp aggregateSources = embed.comp (PQ.restrictScalars f))
    (AddedAggregateOwnZero : own.comp embed = 0)
    (AddedEmbeddingInjective : Function.Injective embed)
    (aggregateRank : finrank E PQ.range = 213) :
    2824 ≤ finrank f Ld.range := by
  have h := physical_rank_lower Ld own ownLift (PQ.restrictScalars f)
    aggregateSources embed AddedOwnSection AddedAggregateEntries AddedAggregateOwnZero
    AddedEmbeddingInjective
  have hr := aggregate_base_rank PQ AddedTower aggregateRank
  have hx : finrank f (Fin 10 → Fin 112 → f) = 1120 := by
    simp [finrank_pi_fintype]
  omega

#print axioms aggregate_base_rank
#print axioms image_projection_rank
#print axioms physical_rank_lower
#print axioms physical_lower2824
end PTOP.GuardSufficiencyPhysicalLower
