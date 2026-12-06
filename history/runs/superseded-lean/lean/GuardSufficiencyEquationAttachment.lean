import GuardSufficiencyPhysicalEquations

/-! Transport the structured860 equation witness. Every physical-coordinate
and equation entry identity remains an ADDED obligation. The conclusion is
conditional redundancy of the rank test, not independence or a native result. -/
noncomputable section
namespace PTOP.GuardSufficiencyEquationAttachment
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.GuardSufficiencyOwnEquations
open PTOP.GuardSufficiencySharedEquations PTOP.GuardSufficiencyPhysicalEquations
open PTOP.GuardSufficiencyEquationResidual Module
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E]
  [FiniteDimensional f K] [FiniteDimensional f E]

section Core
variable {Y X C Q : Type*}
  [AddCommGroup Y] [Module f Y] [FiniteDimensional f Y]
  [AddCommGroup X] [Module f X]
  [AddCommGroup C] [Module f C]
  [AddCommGroup Q] [Module f Q] [FiniteDimensional f Q]

/-- Exact output rows of H inherit a right inverse after a coordinate change.
No inverse to the equation projection or desired rank is assumed. -/
theorem selected_rows_rank_lower (H : Y →ₗ[f] X) (test : C →ₗ[f] Q)
    (coordinates : Y ≃ₗ[f] C) (select : X →ₗ[f] Q)
    (AddedEquationEntries : select.comp H = test.comp coordinates.toLinearMap)
    (testOnto : Function.Surjective test) :
    finrank f Q ≤ finrank f H.range := by
  have hs : Function.Surjective (select.comp H) := by
    intro q
    obtain ⟨c,hc⟩ := testOnto q
    refine ⟨coordinates.symm c,?_⟩
    rw [AddedEquationEntries]
    change test (coordinates (coordinates.symm c))=q
    rw [coordinates.apply_symm_apply,hc]
  have hm := Submodule.finrank_map_le select H.range
  rw [← LinearMap.range_comp,LinearMap.range_eq_top.mpr hs,finrank_top] at hm
  exact hm
end Core

/-- Under the exact physical entry attachment, geometry supplies the old
EquationResidual860. No runtime rank/minor test is retained in this theorem. -/
theorem structured_equation_residual {R S : Type*}
    [AddCommGroup R] [Module f R] [AddCommGroup S] [Module f S]
    (AddedTowerK : finrank f K=4) (AddedTowerE : finrank f E=8)
    (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K)
    (a0 a1 : E) (queries : Fin 22 → ℕ) (lx ly : Fin 22 → E)
    (finalDot : Vec E 64 →ₗ[E] E) (lineDots : Vec E 64 →ₗ[E] (Fin 22 → E))
    (ownContribution : Own f K →ₗ[f] Rows E)
    (graph : (Fin 64 → E) →ₗ[f] (Fin 96 → f))
    (Vd : (Fin 3680 → f) →ₗ[f] R) (O : (Fin 3680 → f) →ₗ[f] S)
    (coordinates : (Fin 3680 → f) ≃ₗ[f] Record f K E)
    (select : R × S →ₗ[f] Checks f K E)
    (AddedEquationEntries : select.comp (Vd.prod O) =
      (checks mask ((equations a0 a1 queries lx ly finalDot lineDots).restrictScalars f)
        ownContribution graph).comp coordinates.toLinearMap)
    (AddedCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0) (AddedTwo : (2:E) ≠ 0) :
    EquationResidual860 Vd O := by
  have hs := equations_onto a0 a1 queries lx ly finalDot lineDots AddedCircle
    AddedLineX AddedLineY AddedLineZ AddedTwo
  have hm := selected_rows_rank_lower (Vd.prod O)
    (checks mask ((equations a0 a1 queries lx ly finalDot lineDots).restrictScalars f)
      ownContribution graph) coordinates select AddedEquationEntries
      (triangular_onto mask _ ownContribution graph hs)
  have hd : finrank f (Checks f K E)=860 := by
    simp [Checks,Padding,Rows,Selected,finrank_pi_fintype,AddedTowerK,AddedTowerE]
  rw [hd] at hm
  exact hm

/-- Downstream rank criterion, with S6 replaced by exact rows/geometry above.
The physical/compensated source bounds and honest containment are still ADDED
unless supplied by g41/g42/g49 on the same producer. -/
theorem coverage_from_selected_rows {Z R S Q : Type*}
    [AddCommGroup Z] [Module f Z] [FiniteDimensional f Z]
    [AddCommGroup R] [Module f R] [AddCommGroup S] [Module f S]
    [AddCommGroup Q] [Module f Q] [FiniteDimensional f Q]
    (Ed : Z →ₗ[f] (Fin 1084 → f)) (Ld : Z →ₗ[f] (Fin 3680 → f))
    (Vd : (Fin 3680 → f) →ₗ[f] R) (O : (Fin 3680 → f) →ₗ[f] S)
    (select : R × S →ₗ[f] Q) (AddedSelectedRowsOnto : Function.Surjective (select.comp (Vd.prod O)))
    (AddedRowDimension : finrank f Q=860)
    (AddedPhysicalLower : 2824 ≤ finrank f Ld.range)
    (AddedCompensatedLower : 1080 ≤ finrank f (Ld.ker.map Ed))
    (AddedHonestContainment : Ed.ker.map Ld ≤ Vd.ker ⊓ O.ker) :
    Ed.ker.map Ld = Vd.ker ⊓ O.ker := by
  have hm := Submodule.finrank_map_le select (Vd.prod O).range
  rw [← LinearMap.range_comp,LinearMap.range_eq_top.mpr AddedSelectedRowsOnto,
    finrank_top,AddedRowDimension] at hm
  exact (coverage_of_equation_residual Ed Ld Vd O AddedPhysicalLower
    AddedCompensatedLower AddedHonestContainment hm).1

#print axioms selected_rows_rank_lower
#print axioms structured_equation_residual
#print axioms coverage_from_selected_rows
end PTOP.GuardSufficiencyEquationAttachment
