import GuardSufficiencySourceCompensation

/-! M-own and aggregate projections of the actual physical producer. Erasing
the early head changes neither published fold slots nor the typed decoder.
These are identities, not supplied physical rank or embedding assumptions. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencyPhysicalProjections
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyPhysicalDetection PTOP.GuardSufficiencySourceStructure
open PTOP.GuardSufficiencySourceCompensation PTOP.GuardSufficiencyFullSlots
open PTOP.GuardSufficiencySectionDecoder PTOP.GuardSufficiencyKernelSection
open PTOP.GuardSufficiencyKernelEquations PTOP.GuardSufficiencyTypedDecoder
open PTOP.GuardSufficiencyLiteralEquations
variable {f K E A Ch : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]
  [AddCommGroup A] [Module f A]

def eraseHead (x : Full K E 10 64 22) : Full K E 10 64 22 := ((0,0,x.1.2.2),x.2)

/-- Recover every retained slot without requiring the erased early head zero. -/
theorem slots_decode (baseRead : K →ₗ[f] f)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f)) (gamma : E)
    (x : Full K E 10 64 22) (AddedZeroU : extractU x=0)
    (AddedBaseRecover : ∀ q s j, algebraMap f K (baseRead (x.2.2.2.1 q s (mLane j)))=
      x.2.2.2.1 q s (mLane j)) :
    slotsMap (algebraMap K E) gamma (fullSection (decodeRecord baseRead graph x))=
      slotsMap (algebraMap K E) gamma x := by
  have hr : fullSection (decodeRecord baseRead graph x)=eraseHead x := by
    apply section_reconstruct baseRead graph (eraseHead x) rfl AddedZeroU
    intro q s l hl
    have hi : mLane (⟨l.val-16,by omega⟩:Fin 10)=l := by
      apply Fin.ext
      simp only [mLane]
      omega
    have h := AddedBaseRecover q s ⟨l.val-16,by omega⟩
    rw [hi] at h
    exact h
  rw [hr]
  rfl

def ownProjection (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f)) :
    Physical f →ₗ[f] MOwn f K :=
  mOwn.comp ((LinearMap.fst f _ _).comp ((LinearMap.fst f _ _).comp
    (typedCoordinates k e).toLinearMap))

def aggregateProjection (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (gamma : E) : Physical f →ₗ[f] FoldSlots E 64 22 :=
  (slotsLinear gamma).comp (fullSection.comp (typedCoordinates k e).toLinearMap)

theorem own_projection_source
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (S : A →ₗ[f] Full K E 10 64 22) :
    (ownProjection k e).comp (sourcePhysical k e baseRead graph S)=sourceOwn baseRead S := by
  apply LinearMap.ext
  intro a
  change mOwn (typedCoordinates k e (physicalEncoding k e baseRead graph (S a))).1.1 = _
  rw [encoding_coordinates]
  rfl

theorem aggregate_projection_source
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (S : A →ₗ[f] Full K E 10 64 22)
    (AddedSource : ∀ a, S a=sL pivot aSource c a)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedGeometryBase : geoBase base c) :
    (aggregateProjection k e c.gamma).comp (sourcePhysical k e baseRead graph S)=
      sourceAggregate c.gamma S := by
  apply LinearMap.ext
  intro a
  change slotsMap (algebraMap K E) c.gamma
    (fullSection (typedCoordinates k e (physicalEncoding k e baseRead graph (S a)))) = _
  rw [encoding_coordinates]
  apply slots_decode baseRead graph c.gamma (S a)
  · rw [AddedSource]
    exact source_zero_u pivot aSource c a
  · intro q s j
    rw [AddedSource]
    exact source_base_recover baseRead pivot base aSource c AddedBaseRead
      AddedSourceTyping AddedGeometryBase a q s j

#print axioms slots_decode
#print axioms own_projection_source
#print axioms aggregate_projection_source
end PTOP.GuardSufficiencyPhysicalProjections
