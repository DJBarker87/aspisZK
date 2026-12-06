import GuardSufficiencyKernelTransport

/-! Residual elimination for the literal typed physical producer. The860
equation lower bound and honest containment are derived, not supplied. The
two source-rank lower bounds are explicitly ADDED algebraic obligations
until guard4's local/aggregate source factorizations are attached. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencyLiteralCoverage
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyKernelEquations PTOP.GuardSufficiencyKernelTransport
open PTOP.GuardSufficiencyLiteralEquations PTOP.GuardSufficiencyEquationResidual
open Module
variable {f K E Ch A : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]
  [FiniteDimensional f K] [FiniteDimensional f E]

theorem instance_equation_residual
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (AddedGeometry : geo pivot c) :
    EquationResidual860 (instanceVd k e graph pivot c) physicalH1 := by
  rcases AddedGeometry with ⟨hz,hg,hc,hl,hcx,hcy,hlx,hly,hlz,h2,h4,hn⟩
  exact literal_equation_residual k e c.w c.alpha c.gamma (weights pivot c)
    c.alpha0 c.alpha1 c.kappa c.queries
    (fun i => c.embedding (c.cx i)) (fun i => c.embedding (c.cy i)) c.lx c.ly graph
    hl hlx hly hlz h2

variable [AddCommGroup A] [Module f A] [FiniteDimensional f A]

/-- End coverage from two explicit source bounds, on the SAME literal map.
R_EEnd/EquationResidual860, honest containment, section injectivity and a
global equation dictionary are absent from the retained premise list.
The2824 and1080 bounds are substantive unproved algebra at the native source. -/
theorem endGuard_from_source_bounds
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
    endGuard (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c) := by
  have complete := EndLinkPivot.typed_homogeneous_complete_direct pivot c base aSource
    AddedSourceTyping AddedLinearSourceShape
    (EndLinkPivot.homogeneousGeometry_of_geo pivot c AddedGeometry) AddedGeometryBase
  have contained : Ed.ker.map Ld ≤ (instanceVd k e graph pivot c).ker ⊓ physicalH1.ker := by
    rintro _ ⟨a,ha,rfl⟩
    have ha0 : Ed a=0 := ha
    rw [AddedRecord a]
    exact typed_kernel_forward k e baseRead graph pivot base c AddedBaseRead AddedEmbedding
      (sL pivot aSource c a) (complete a ((AddedEarlyKernel a).1 ha0))
  have coverage := (coverage_of_equation_residual Ed Ld (instanceVd k e graph pivot c)
    physicalH1 AddedPhysicalLower AddedCompensatedLower contained
    (instance_equation_residual k e graph pivot c AddedGeometry)).1
  have heq : (Ed.ker.map Ld).toAddSubgroup = (sE pivot aSource c).ker.map
      ((physicalEncoding k e baseRead graph).toAddMonoidHom.comp (sL pivot aSource c)) := by
    ext y
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨a,(AddedEarlyKernel a).1 ha,(AddedRecord a).symm.trans h⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨a,(AddedEarlyKernel a).2 ha,(AddedRecord a).trans h⟩
  apply typed_endGuard_literal k e baseRead graph pivot base aSource c
    AddedBaseRead AddedEmbedding AddedSourceTyping AddedLinearSourceShape AddedGeometry AddedGeometryBase
  rw [← heq,coverage]
  rfl

#print axioms instance_equation_residual
#print axioms endGuard_from_source_bounds
end PTOP.GuardSufficiencyLiteralCoverage
