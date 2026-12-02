import GuardSufficiencySelectedAggregate

/-! Smaller physical-rank consumer: accept the already-derived rank of a
selected E-linear map, with no interpolation, recurrence or chart arguments.
This factors the established generic rank proof before concrete insertion. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.EndRecord PTOP.FoldCoset PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot
open PTOP.GuardSufficiencyPhysicalDetection PTOP.GuardSufficiencySourceCompensation
open PTOP.GuardSufficiencyPhysicalProjections PTOP.GuardSufficiencySourcePhysicalRank
open Module
variable {f K E A U V Ch : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]
  [FiniteDimensional f K] [FiniteDimensional f E]
  [AddCommGroup A] [Module f A] [FiniteDimensional f A]
  [AddCommGroup U] [Module f U] [Module E U] [IsScalarTower f E U]
  [AddCommGroup V] [Module f V] [Module E V] [IsScalarTower f E V] [FiniteDimensional E V] [FiniteDimensional f V]

 theorem physical_lower_of_selected_rank
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (S : A →ₗ[f] Full K E 10 64 22)
    (source : ∀ a, S a=sL pivot aSource c a)
    (baseRecover : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (sourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (geometryBase : geoBase base c)
    (ownLift : MOwn f K →ₗ[f] A)
    (ownSection : (sourceOwn baseRead S).comp ownLift=LinearMap.id)
    (select : FoldSlots E 64 22 →ₗ[E] V)
    (aggregateSources : U →ₗ[f] A) (Q : U →ₗ[E] V)
    (ownZero : (sourceOwn baseRead S).comp aggregateSources=0)
    (selectedEntries : ((select.restrictScalars f).comp (sourceAggregate c.gamma S)).comp
      aggregateSources=Q.restrictScalars f)
    (selectedRank : finrank E Q.range=213) :
    2824 ≤ finrank f (sourcePhysical k e baseRead graph S).range := by
  have ownEq := own_projection_source k e baseRead graph S
  have aggEq := aggregate_projection_source k e baseRead graph pivot base aSource c S
    source baseRecover sourceTyping geometryBase
  have entries : (((select.restrictScalars f).comp (aggregateProjection k e c.gamma)).comp
      (sourcePhysical k e baseRead graph S)).comp aggregateSources=Q.restrictScalars f := by
    apply LinearMap.ext
    intro u
    have hagg := DFunLike.congr_fun aggEq (aggregateSources u)
    have hentry := DFunLike.congr_fun selectedEntries u
    change select (aggregateProjection k e c.gamma (sourcePhysical k e baseRead graph S (aggregateSources u)))=_
    change aggregateProjection k e c.gamma (sourcePhysical k e baseRead graph S (aggregateSources u))=
      sourceAggregate c.gamma S (aggregateSources u) at hagg
    rw [hagg]
    exact hentry
  have hr := projected_source_rank_lower (sourcePhysical k e baseRead graph S) (ownProjection k e)
    ((select.restrictScalars f).comp (aggregateProjection k e c.gamma)) ownLift aggregateSources
    (Q.restrictScalars f)
    (by rw [ownEq]; exact ownSection) (by rw [ownEq]; exact ownZero) entries
  have he : finrank f E=8 := by simpa using e.finrank_eq
  have ht := Module.finrank_mul_finrank f E Q.range
  rw [he,selectedRank] at ht
  have heq : (Q.restrictScalars f).range=Q.range.restrictScalars f := by ext y; rfl
  rw [mOwn_dimension k,heq] at hr
  change 1120+finrank f Q.range ≤ _ at hr
  omega

#print axioms physical_lower_of_selected_rank
end PTOP.GuardModel
