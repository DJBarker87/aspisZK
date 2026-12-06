import GuardSufficiencySourcePhysicalRank
import GuardSufficiencyS2

/-! Attach the source-shaped G4e rank to selected aggregate coordinates of
the SAME literal physical producer. No numeric aggregate or physical rank
is assumed. The selected source equation remains substantive unproved
algebra at the native instance; this is not a native-refinement claim. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencySelectedAggregate
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyS2
open PTOP.GuardSufficiencyRoundUpper PTOP.GuardSufficiencyTailCoordinates
open PTOP.GuardSufficiencyPhysicalDetection PTOP.GuardSufficiencySourceCompensation
open PTOP.GuardSufficiencyPhysicalProjections PTOP.GuardSufficiencySourcePhysicalRank
open Module
variable {f K E A Ch : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]
  [FiniteDimensional f K] [FiniteDimensional f E]
  [AddCommGroup A] [Module f A] [FiniteDimensional f A]

def whole (a0 a1 : E) (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E)) (T : Source E →ₗ[E] (Fin 21 → E)) :=
  (sourcePrefix a0 a1 eval0 eval1).prod T

abbrev Balanced (a0 a1 : E) (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E)) (T : Source E →ₗ[E] (Fin 21 → E)) :=
  (inactive0.comp (whole a0 a1 eval0 eval1 T)).ker

def balancedMap (a0 a1 : E) (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E)) (T : Source E →ₗ[E] (Fin 21 → E)) :=
  (whole a0 a1 eval0 eval1 T).domRestrict (Balanced a0 a1 eval0 eval1 T)

/-- All remaining aggregate premises are explicit entry/round/source equations.
In particular AddedSelectedAggregateEntries is not proved for native PQ here.
No numeric213/2824 assumption or abstract injective physical embedding. -/
theorem guard4_physical_lower_from_selected
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (S : A →ₗ[f] Full K E 10 64 22)
    (AddedSource : ∀ a, S a=sL pivot aSource c a)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedGeometryBase : geoBase base c)
    (ownLift : MOwn f K →ₗ[f] A)
    (AddedOwnSection : (sourceOwn baseRead S).comp ownLift=LinearMap.id)
    (g : GuardMatrices f K E)
    (eval0 : Four (B E) →ₗ[E] (Fin 22 → E))
    (eval1 : B E →ₗ[E] (Fin 22 → E))
    (directions0 : Fin 22 → Four (B E)) (directions1 : Fin 22 → B E)
    (T : Source E →ₗ[E] (Fin 21 → E))
    (tailDirections0 : Fin 3 → Fin 234 → Source E)
    (tailDirections1 : Fin 3 → Fin 42 → Source E)
    (initial : Round E →ₗ[E] E) (finalDot : Output E →ₗ[E] E)
    (select : FoldSlots E 64 22 →ₗ[E] (Output E × (Fin 21 → E)))
    (aggregateSources : Balanced c.alpha0 c.alpha1 eval0 eval1 T →ₗ[f] A)
    (AddedOwnAggregateZero : (sourceOwn baseRead S).comp aggregateSources=0)
    (AddedSelectedAggregateEntries :
      ((select.restrictScalars f).comp (sourceAggregate c.gamma S)).comp aggregateSources =
        (balancedMap c.alpha0 c.alpha1 eval0 eval1 T).restrictScalars f)
    (AddedFamily0Suffix : ∀ ch d, PTOP.GuardSufficiencyTail.suffix (g.tails0 ch d)=0)
    (AddedEval0Entries : ∀ d, eval0 (directions0 d)=fun j => algebraMap f E (g.interpolation 0 d j))
    (AddedEval1Entries : ∀ d, eval1 (directions1 d)=fun j => algebraMap f E (g.interpolation 1 d j))
    (AddedTail0PrefixZero : ∀ ch d, sourcePrefix c.alpha0 c.alpha1 eval0 eval1 (tailDirections0 ch d)=0)
    (AddedTail1PrefixZero : ∀ ch d, sourcePrefix c.alpha0 c.alpha1 eval0 eval1 (tailDirections1 ch d)=0)
    (AddedTail0Entries : ∀ ch d, T (tailDirections0 ch d)=g.tails0 ch d)
    (AddedTail1Entries : ∀ ch d, T (tailDirections1 ch d)=g.tails1 ch d)
    (AddedRoundIdentities : (roundResidual initial finalDot c.alpha0 c.alpha1).comp
      ((sourcePrefix c.alpha0 c.alpha1 eval0 eval1).prod (tailCoordinates.toLinearMap.comp T))=0)
    (passedE : G4e g) :
    2824 ≤ finrank f (sourcePhysical k e baseRead graph S).range := by
  have hrank := guard4_source_aggregate213 g (algebraMap f E) c.alpha0 c.alpha1 eval0 eval1
    directions0 directions1 T tailDirections0 tailDirections1 initial finalDot AddedFamily0Suffix
    AddedEval0Entries AddedEval1Entries AddedTail0PrefixZero AddedTail1PrefixZero
    AddedTail0Entries AddedTail1Entries AddedRoundIdentities passedE
  have hQ : finrank E (balancedMap c.alpha0 c.alpha1 eval0 eval1 T).range=213 := by
    rw [balancedMap,LinearMap.range_domRestrict]
    exact hrank
  have ownEq := own_projection_source k e baseRead graph S
  have aggEq := aggregate_projection_source k e baseRead graph pivot base aSource c S
    AddedSource AddedBaseRead AddedSourceTyping AddedGeometryBase
  have entries : (((select.restrictScalars f).comp (aggregateProjection k e c.gamma)).comp
      (sourcePhysical k e baseRead graph S)).comp aggregateSources =
      (balancedMap c.alpha0 c.alpha1 eval0 eval1 T).restrictScalars f := by
    apply LinearMap.ext
    intro u
    have hagg := DFunLike.congr_fun aggEq (aggregateSources u)
    have hentry := DFunLike.congr_fun AddedSelectedAggregateEntries u
    change select (aggregateProjection k e c.gamma (sourcePhysical k e baseRead graph S (aggregateSources u))) = _
    change aggregateProjection k e c.gamma (sourcePhysical k e baseRead graph S (aggregateSources u)) =
      sourceAggregate c.gamma S (aggregateSources u) at hagg
    rw [hagg]
    exact hentry
  have hr := projected_source_rank_lower (sourcePhysical k e baseRead graph S) (ownProjection k e)
    ((select.restrictScalars f).comp (aggregateProjection k e c.gamma)) ownLift aggregateSources
    ((balancedMap c.alpha0 c.alpha1 eval0 eval1 T).restrictScalars f)
    (by rw [ownEq]; exact AddedOwnSection) (by rw [ownEq]; exact AddedOwnAggregateZero) entries
  have he : finrank f E=8 := by simpa using e.finrank_eq
  have ht := Module.finrank_mul_finrank f E (balancedMap c.alpha0 c.alpha1 eval0 eval1 T).range
  rw [he,hQ] at ht
  have heq : ((balancedMap c.alpha0 c.alpha1 eval0 eval1 T).restrictScalars f).range =
      (balancedMap c.alpha0 c.alpha1 eval0 eval1 T).range.restrictScalars f := by ext y; rfl
  rw [mOwn_dimension k,heq] at hr
  change 1120+finrank f (balancedMap c.alpha0 c.alpha1 eval0 eval1 T).range ≤ _ at hr
  omega

#print axioms guard4_physical_lower_from_selected
end PTOP.GuardSufficiencySelectedAggregate
