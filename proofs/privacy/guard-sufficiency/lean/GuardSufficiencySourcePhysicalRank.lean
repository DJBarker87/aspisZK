import GuardSufficiencyPhysicalProjections

/-! Physical rank from literal own/aggregate projections. No abstract physical
embedding or supplied factorization is needed. Exact own-lift/aggregate-source
entries and the aggregate213 rank are retained obligations; the latter must
be supplied by the source-shaped G4e theorem on coherent source coordinates. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencySourcePhysicalRank
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyPhysicalDetection PTOP.GuardSufficiencySourceCompensation
open PTOP.GuardSufficiencyPhysicalProjections PTOP.GuardSufficiencyPhysicalLower
open Module

section Core
variable {f A X Y B U : Type*} [Field f]
  [AddCommGroup A] [Module f A] [FiniteDimensional f A]
  [AddCommGroup X] [Module f X] [FiniteDimensional f X]
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]
  [AddCommGroup B] [Module f B] [FiniteDimensional f B]
  [AddCommGroup U] [Module f U]

/-- Detect aggregate image rank through a projection of physical records,
rather than assuming an injective physical embedding of abstract Q outputs. -/
theorem projected_source_rank_lower
    (Ld : A →ₗ[f] Y) (own : Y →ₗ[f] X) (aggregate : Y →ₗ[f] B)
    (ownLift : X →ₗ[f] A) (sources : U →ₗ[f] A) (Qmap : U →ₗ[f] B)
    (AddedOwnSection : (own.comp Ld).comp ownLift=LinearMap.id)
    (AddedOwnZero : (own.comp Ld).comp sources=0)
    (AddedAggregateEntries : (aggregate.comp Ld).comp sources=Qmap) :
    finrank f X+finrank f Qmap.range ≤ finrank f Ld.range := by
  have ho : Function.Surjective (own.comp Ld) := by
    intro x
    exact ⟨ownLift x,DFunLike.congr_fun AddedOwnSection x⟩
  have hs := image_projection_rank Ld own
  rw [LinearMap.range_eq_top.mpr ho,finrank_top] at hs
  have hl : Qmap.range ≤ ((own.comp Ld).ker.map Ld).map aggregate := by
    rintro _ ⟨u,rfl⟩
    refine ⟨Ld (sources u),⟨sources u,?_,rfl⟩,?_⟩
    · exact DFunLike.congr_fun AddedOwnZero u
    · exact DFunLike.congr_fun AddedAggregateEntries u
  have hq := Submodule.finrank_mono hl
  have hm := Submodule.finrank_map_le aggregate ((own.comp Ld).ker.map Ld)
  omega
end Core

variable {f K E A Ch U : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]
  [FiniteDimensional f K] [FiniteDimensional f E]
  [AddCommGroup A] [Module f A] [FiniteDimensional f A]
  [AddCommGroup U] [Module f U] [Module E U] [IsScalarTower f E U]

/-- No2824 lower bound, physical embedding or factorization is assumed.
AggregateLower213 is explicitly ADDED substantive algebra until its G4e
source/PQ attachment is supplied. Own/local entries are still source identities. -/
theorem literal_physical_lower2824
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (S : A →ₗ[f] Full K E 10 64 22)
    (AddedSource : ∀ a, S a=sL pivot aSource c a)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedGeometryBase : geoBase base c)
    (ownLift : MOwn f K →ₗ[f] A) (aggregateSources : U →ₗ[f] A)
    (PQ : U →ₗ[E] FoldSlots E 64 22)
    (AddedOwnSection : (sourceOwn baseRead S).comp ownLift=LinearMap.id)
    (AddedOwnAggregateZero : (sourceOwn baseRead S).comp aggregateSources=0)
    (AddedAggregateEntries : (sourceAggregate c.gamma S).comp aggregateSources=PQ.restrictScalars f)
    (AddedAggregateLower213 : 213 ≤ finrank E PQ.range) :
    2824 ≤ finrank f (sourcePhysical k e baseRead graph S).range := by
  have ownEq := own_projection_source k e baseRead graph S
  have aggregateEq := aggregate_projection_source k e baseRead graph pivot base aSource c S
    AddedSource AddedBaseRead AddedSourceTyping AddedGeometryBase
  have hr := projected_source_rank_lower (sourcePhysical k e baseRead graph S)
    (ownProjection k e) (aggregateProjection k e c.gamma) ownLift aggregateSources
    (PQ.restrictScalars f) (by rw [ownEq]; exact AddedOwnSection)
    (by rw [ownEq]; exact AddedOwnAggregateZero) (by rw [aggregateEq]; exact AddedAggregateEntries)
  have hk : finrank f (MOwn f K)=1120 := mOwn_dimension k
  have he : finrank f E=8 := by simpa using e.finrank_eq
  have ht := Module.finrank_mul_finrank f E PQ.range
  rw [he] at ht
  have heq : (PQ.restrictScalars f).range=PQ.range.restrictScalars f := by
    ext y
    rfl
  have hq : 1704 ≤ finrank f (PQ.restrictScalars f).range := by
    rw [heq]
    change 1704 ≤ finrank f PQ.range
    omega
  rw [hk] at hr
  omega

#print axioms projected_source_rank_lower
#print axioms literal_physical_lower2824
end PTOP.GuardSufficiencySourcePhysicalRank
