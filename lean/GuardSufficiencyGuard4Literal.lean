import GuardSufficiencyLiteralCoverage
import GuardSufficiencySourceCompensation

/-! Guard4 endGuard on one explicit physical producer. Residual equation rank,
honest containment, kernel section and compensated1080 are derived here.
Physical rank2824 and local/PQ/native entry attachments remain open. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencyGuard4Literal
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyPhysicalDetection PTOP.GuardSufficiencySourceCompensation
open PTOP.GuardSufficiencyLiteralCoverage PTOP.GuardSufficiencyKernelEquations
open Module
variable {f K E A Ch : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]
  [FiniteDimensional f K] [FiniteDimensional f E]
  [AddCommGroup A] [Module f A] [FiniteDimensional f A]

/-- No numeric residual or compensated-rank test is retained. The2824 physical
lower bound is ADDED substantive algebra, not an entry identification.
The local source identities still need the actual guard's source construction. -/
theorem guard4_endGuard_literal
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (S : A →ₗ[f] Full K E 10 64 22)
    (AddedSource : ∀ a, S a=sL pivot aSource c a)
    (Ed : A →ₗ[f] (Fin 1084 → f))
    (AddedEarlyKernel : ∀ a, Ed a=0 ↔ sE pivot aSource c a=0)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedLinearSourceShape : EndLinkPivot.linearSourceShape pivot c aSource)
    (AddedGeometry : geo pivot c) (AddedGeometryBase : geoBase base c)
    (g : GuardMatrices f K E) (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedGamma27 : pair (c.gamma^27)=g.gamma27)
    (AddedGamma28 : pair (c.gamma^28)=g.gamma28)
    (localLift : MOwn f K →ₗ[f] A) (columns : Fin 1080 → A)
    (AddedLocalOwn : (sourceOwn baseRead S).comp localLift=LinearMap.id)
    (AddedLocalAggregate : (sourceAggregate c.gamma S).comp localLift=0)
    (AddedCompensatedAggregate : ∀ i, sourceAggregate c.gamma S (columns i)=0)
    (AddedResidualEntries : ∀ i, Ed (columns i-localLift (sourceOwn baseRead S (columns i)))=g.residuals i)
    (AddedPhysicalLower : 2824 ≤ finrank f (sourcePhysical k e baseRead graph S).range)
    (passedC : G4c g) (passedD : G4d g) :
    endGuard (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c) := by
  have hs := guard4_compensated_lower_literal k e baseRead graph pivot base aSource c S AddedSource
    AddedBaseRead AddedSourceTyping AddedGeometryBase g pair AddedGamma27 AddedGamma28 Ed
    localLift columns AddedLocalOwn AddedLocalAggregate AddedCompensatedAggregate AddedResidualEntries passedC passedD
  apply endGuard_from_source_bounds k e baseRead graph pivot base aSource c Ed
    (sourcePhysical k e baseRead graph S) AddedEarlyKernel _ AddedBaseRead AddedEmbedding
    AddedSourceTyping AddedLinearSourceShape AddedGeometry AddedGeometryBase AddedPhysicalLower hs
  intro a
  exact congrArg (physicalEncoding k e baseRead graph) (AddedSource a)

#print axioms guard4_endGuard_literal
end PTOP.GuardSufficiencyGuard4Literal
