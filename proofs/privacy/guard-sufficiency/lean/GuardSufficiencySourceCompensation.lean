import GuardSufficiencyPhysicalDetection
import GuardSufficiencySourceStructure

/-! Compensated semantic rank on the actual sL physical producer. The old
AddedPhysicalFactor is replaced by proved M/aggregate physical detection.
Local source lifts, zero aggregate compensation and residual entries remain
named source obligations, not claims about native execution. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencySourceCompensation
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyPhysicalDetection PTOP.GuardSufficiencySourceStructure
open PTOP.GuardSufficiencySectionDecoder PTOP.GuardSufficiencyFullSlots
open PTOP.GuardSufficiencyKernelEquations PTOP.GuardSufficiencyResidualQuotient
open Module
variable {f K E A Ch : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]
  [AddCommGroup A] [Module f A]

def sourceOwn (baseRead : K →ₗ[f] f) (S : A →ₗ[f] Full K E 10 64 22) :
    A →ₗ[f] MOwn f K := (mOwn.comp (decodeOwn baseRead)).comp S

def sourceAggregate (gamma : E) (S : A →ₗ[f] Full K E 10 64 22) :
    A →ₗ[f] FoldSlots E 64 22 := (slotsLinear gamma).comp S

def sourcePhysical (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (S : A →ₗ[f] Full K E 10 64 22) : A →ₗ[f] Physical f :=
  (physicalEncoding k e baseRead graph).comp S

theorem compensated_physical_zero
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (S : A →ₗ[f] Full K E 10 64 22)
    (AddedSource : ∀ a, S a=sL pivot aSource c a)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedGeometryBase : geoBase base c)
    (g : GuardMatrices f K E) (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedGamma27 : pair (c.gamma^27)=g.gamma27)
    (AddedGamma28 : pair (c.gamma^28)=g.gamma28)
    (localLift : MOwn f K →ₗ[f] A)
    (AddedLocalOwn : (sourceOwn baseRead S).comp localLift=LinearMap.id)
    (AddedLocalAggregate : (sourceAggregate c.gamma S).comp localLift=0)
    (z : A) (AddedCompensatedAggregate : sourceAggregate c.gamma S z=0)
    (passedC : G4c g) :
    sourcePhysical k e baseRead graph S (z-localLift (sourceOwn baseRead S z))=0 := by
  let d := z-localLift (sourceOwn baseRead S z)
  have hu : extractU (S d)=0 := by
    rw [AddedSource]
    exact source_zero_u pivot aSource c d
  have hb : ∀ q s j, algebraMap f K (baseRead ((S d).2.2.2.1 q s (mLane j)))=
      (S d).2.2.2.1 q s (mLane j) := by
    intro q s j
    rw [AddedSource]
    exact source_base_recover baseRead pivot base aSource c AddedBaseRead
      AddedSourceTyping AddedGeometryBase d q s j
  have hdet : PTOP.GuardSufficiencyCompensation.determinant
      (pair (c.gamma^27)) (pair (c.gamma^28)) ≠ 0 := by
    rw [AddedGamma27,AddedGamma28]
    exact passedC
  apply physical_zero_of_m_slots k e baseRead graph pair c.gamma hdet (S d) hu hb
  · change sourceOwn baseRead S d=0
    have ho : sourceOwn baseRead S (localLift (sourceOwn baseRead S z))=
        sourceOwn baseRead S z := DFunLike.congr_fun AddedLocalOwn _
    dsimp only [d]
    rw [map_sub,ho,sub_self]
  · change sourceAggregate c.gamma S d=0
    have ha : sourceAggregate c.gamma S (localLift (sourceOwn baseRead S z))=0 :=
      DFunLike.congr_fun AddedLocalAggregate _
    dsimp only [d]
    rw [map_sub,AddedCompensatedAggregate,ha,sub_self]

/-- The1080 consequence now uses the literal physical producer. Exact local
lifts, compensated aggregate entries and semantic residual entries remain
ADDED; no physical-zero/factor/rank1080 hypothesis occurs. -/
theorem guard4_compensated_lower_literal [FiniteDimensional f A]
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (S : A →ₗ[f] Full K E 10 64 22)
    (AddedSource : ∀ a, S a=sL pivot aSource c a)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedGeometryBase : geoBase base c)
    (g : GuardMatrices f K E) (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedGamma27 : pair (c.gamma^27)=g.gamma27)
    (AddedGamma28 : pair (c.gamma^28)=g.gamma28)
    (Ed : A →ₗ[f] (Fin 1084 → f)) (localLift : MOwn f K →ₗ[f] A)
    (columns : Fin 1080 → A)
    (AddedLocalOwn : (sourceOwn baseRead S).comp localLift=LinearMap.id)
    (AddedLocalAggregate : (sourceAggregate c.gamma S).comp localLift=0)
    (AddedCompensatedAggregate : ∀ i, sourceAggregate c.gamma S (columns i)=0)
    (AddedResidualEntries : ∀ i, Ed (columns i-localLift (sourceOwn baseRead S (columns i)))=g.residuals i)
    (passedC : G4c g) (passedD : G4d g) :
    1080 ≤ finrank f ((sourcePhysical k e baseRead graph S).ker.map Ed) := by
  let directions := fun i => columns i-localLift (sourceOwn baseRead S (columns i))
  have hz : ∀ i, sourcePhysical k e baseRead graph S (directions i)=0 := fun i =>
    compensated_physical_zero k e baseRead graph pivot base aSource c S AddedSource
      AddedBaseRead AddedSourceTyping AddedGeometryBase g pair AddedGamma27 AddedGamma28
      localLift AddedLocalOwn AddedLocalAggregate (columns i) (AddedCompensatedAggregate i) passedC
  obtain ⟨hn,hr⟩ := guard4_compensated_rank1080 g Ed (sourcePhysical k e baseRead graph S)
    directions hz AddedResidualEntries passedD
  have he := Submodule.finrank_mono (Submodule.map_mono hn (f:=Ed))
  omega

#print axioms compensated_physical_zero
#print axioms guard4_compensated_lower_literal
end PTOP.GuardSufficiencySourceCompensation
