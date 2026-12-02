import GuardModelEarlyRankCore
import GuardSufficiencyLiteralCoverage

/-! E4 on the literal typed producer. Honest containment and its kernel upper
bound are derived from the existing specification equations and geometry. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyKernelEquations PTOP.GuardSufficiencyLiteralCoverage
open PTOP.GuardSufficiencyEquationResidual Module
variable {f K E Ch A : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]
  [FiniteDimensional f K] [FiniteDimensional f E]
  [AddCommGroup A] [Module f A] [FiniteDimensional f A]

 theorem early_coordinate_onto_from_source_bounds
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (Ed : A →ₗ[f] (Fin 1084 → f)) (Ld : A →ₗ[f] Physical f)
    (AddedEarlyKernel : ∀ a, Ed a=0 ↔ sE pivot aSource c a=0)
    (AddedRecord : ∀ a, Ld a=physicalEncoding k e baseRead graph (sL pivot aSource c a))
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedLinearSourceShape : EndLinkPivot.linearSourceShape pivot c aSource)
    (AddedGeometry : geo pivot c) (AddedGeometryBase : geoBase base c)
    (AddedPhysicalLower : 2824 ≤ finrank f Ld.range)
    (AddedCompensatedLower : 1080 ≤ finrank f (Ld.ker.map Ed)) :
    Function.Surjective Ed := by
  have complete := EndLinkPivot.typed_homogeneous_complete_direct pivot c base aSource
    AddedSourceTyping AddedLinearSourceShape
    (EndLinkPivot.homogeneousGeometry_of_geo pivot c AddedGeometry) AddedGeometryBase
  have contained : Ed.ker.map Ld ≤ (instanceVd k e graph pivot c).ker ⊓ physicalH1.ker := by
    rintro _ ⟨a,ha,rfl⟩
    have ha0 : Ed a=0 := ha
    rw [AddedRecord a]
    exact typed_kernel_forward k e baseRead graph pivot base c AddedBaseRead AddedEmbedding
      (sL pivot aSource c a) (complete a ((AddedEarlyKernel a).1 ha0))
  have upper := le_trans (Submodule.finrank_mono contained)
    (equation_kernel_upper (instanceVd k e graph pivot c) physicalH1
      (instance_equation_residual k e graph pivot c AddedGeometry))
  exact early_onto_of_rank_bounds Ed Ld 2824 1080 2820
    AddedPhysicalLower AddedCompensatedLower upper (by simp)

#print early_coordinate_onto_from_source_bounds
#print axioms early_coordinate_onto_from_source_bounds
end PTOP.GuardModel
