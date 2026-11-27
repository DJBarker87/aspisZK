import GuardSufficiencyKernelEquations
import GuardSufficiencyHonestContainment

/-! Kernel-only transport. A forward implication on VPT's kernel suffices;
no identity factoring all raw terminal residuals through erased slots is
required. The literal physical encoding supplies that implication below.
Coverage of its physical kernel by the same source remains substantive. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardSufficiencyKernelTransport
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyKernelEquations

section Core
variable {A H X Y Q R S : Type*}
  [AddCommGroup A] [AddCommGroup H] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]

theorem containment_kernel (early : A →+ H) (later : A →+ X)
    (VP : H × X →+ Q) (slots : X →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (AddedHonestComplete : ∀ a, early a=0 → VP (0,later a)=0)
    (AddedKernelForward : ∀ x, VP (0,x)=0 → Vd (slots x)=0 ∧ O (slots x)=0) :
    early.ker.map (slots.comp later) ≤ Vd.ker ⊓ O.ker := by
  rintro _ ⟨a,ha,rfl⟩
  exact AddedKernelForward (later a) (AddedHonestComplete a ha)

/-- Only a forward kernel implication is used, not an all-record dictionary.
Honest completeness recovers the converse containment after source lifting. -/
theorem endGuard_kernel (early : A →+ H) (later : A →+ X)
    (VP : H × X →+ Q) (slots : X →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (AddedSectionInjective : Set.InjOn slots {x | VP (0,x)=0})
    (AddedHonestComplete : ∀ a, early a=0 → VP (0,later a)=0)
    (AddedKernelForward : ∀ x, VP (0,x)=0 → Vd (slots x)=0 ∧ O (slots x)=0)
    (AddedCoverage : early.ker.map (slots.comp later)=Vd.ker ⊓ O.ker) :
    endGuard early later VP := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact AddedHonestComplete a ha
  · intro x hx
    have hy : slots x ∈ Vd.ker ⊓ O.ker := AddedKernelForward x hx
    rw [← AddedCoverage] at hy
    obtain ⟨a,ha,he⟩ := hy
    refine ⟨a,ha,?_⟩
    exact AddedSectionInjective (AddedHonestComplete a ha) hx he
end Core

variable {f K E Ch A : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]
  [AddCommGroup A]

/-- Honest containment on the same explicit physical producer. Only source
typing/wire shape/geometry and field dictionaries remain; no added equation
or source-coordinate identity occurs in this statement. -/
theorem typed_literal_containment
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedLinearSourceShape : EndLinkPivot.linearSourceShape pivot c aSource)
    (AddedGeometry : geo pivot c) (AddedGeometryBase : geoBase base c) :
    (sE pivot aSource c).ker.map
      ((physicalEncoding k e baseRead graph).toAddMonoidHom.comp (sL pivot aSource c)) ≤
      (instanceVd k e graph pivot c).toAddMonoidHom.ker ⊓ (physicalH1 (f:=f)).toAddMonoidHom.ker := by
  apply containment_kernel (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c)
    (physicalEncoding k e baseRead graph).toAddMonoidHom
    (instanceVd k e graph pivot c).toAddMonoidHom (physicalH1 (f:=f)).toAddMonoidHom
  · exact EndLinkPivot.typed_homogeneous_complete_direct pivot c base aSource
      AddedSourceTyping AddedLinearSourceShape
      (EndLinkPivot.homogeneousGeometry_of_geo pivot c AddedGeometry) AddedGeometryBase
  · exact typed_kernel_forward k e baseRead graph pivot base c AddedBaseRead AddedEmbedding

/-- Actual specified endGuard, conditional on coverage of this SAME physical
producer. Field inputs and source typing/shape are explicit; no arbitrary
slot map, section premise or all-record equation dictionary is retained. -/
theorem typed_endGuard_literal
    (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (baseRead : K →ₗ[f] f) (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (pivot : Fin 10 → Bool) (base : Subfield K)
    (aSource : A →+ Columns K 10) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (AddedBaseRead : ∀ z : K, z ∈ base → algebraMap f K (baseRead z)=z)
    (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedLinearSourceShape : EndLinkPivot.linearSourceShape pivot c aSource)
    (AddedGeometry : geo pivot c) (AddedGeometryBase : geoBase base c)
    (AddedCoverage : (sE pivot aSource c).ker.map
      ((physicalEncoding k e baseRead graph).toAddMonoidHom.comp (sL pivot aSource c)) =
      (instanceVd k e graph pivot c).toAddMonoidHom.ker ⊓ (physicalH1 (f:=f)).toAddMonoidHom.ker) :
    endGuard (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c) := by
  apply endGuard_kernel (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c)
    (physicalEncoding k e baseRead graph).toAddMonoidHom
    (instanceVd k e graph pivot c).toAddMonoidHom (physicalH1 (f:=f)).toAddMonoidHom
  · exact encoding_kernel_injective k e baseRead graph pivot base c AddedBaseRead
  · exact EndLinkPivot.typed_homogeneous_complete_direct pivot c base aSource
      AddedSourceTyping AddedLinearSourceShape
      (EndLinkPivot.homogeneousGeometry_of_geo pivot c AddedGeometry) AddedGeometryBase
  · exact typed_kernel_forward k e baseRead graph pivot base c AddedBaseRead AddedEmbedding
  · exact AddedCoverage

#print axioms containment_kernel
#print axioms endGuard_kernel
#print axioms typed_literal_containment
#print axioms typed_endGuard_literal
end PTOP.GuardSufficiencyKernelTransport
