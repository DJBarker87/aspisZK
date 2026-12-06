import GuardModelNonVacuityCandidate

/-! The scheduled padding layout at the candidate, checked as 94 small
Boolean-mask facts. No padding-rank recurrence is unfolded. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54
attribute [local instance] Classical.propDecidable Classical.decEq

theorem candidate_padding_index_inactive (j : Fin 94) :
    paddingRows j ∈ R0P.copyInactiveRows := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  fin_cases j <;> decide

theorem candidate_padding_index_nonzero (j : Fin 94) : paddingRows j ≠ 0 := by
  fin_cases j <;> decide

theorem candidate_padding_layout (j : Fin 94) :
    paddingRows j ≠ 0 ∧ inactive candidateIssued (paddingRows j) := by
  refine ⟨candidate_padding_index_nonzero j,?_⟩
  change physicalRow (paddingRows j) ∈ insert (physicalRow 0)
    ((R0P.copyInactiveRows.image physicalRow).erase (physicalRow 0))
  rw [Finset.insert_erase PTOP.TraceLayoutFixtureP.zero_image]
  exact Finset.mem_image.mpr ⟨paddingRows j,candidate_padding_index_inactive j,rfl⟩

theorem fixed_row0Inactive {Ch : Type} (c : Public Ch) :
    PTOP.EndLink.row0Inactive (matricesFixed c) := by
  change decide (inactive c 0) = true
  exact decide_eq_true (Finset.mem_insert_self _ _)

theorem candidate_G4a_layout :
    ∀ j, (matricesFixed candidateIssued).paddingRows j ≠ 0 ∧
      (matricesFixed candidateIssued).inactive
        ((matricesFixed candidateIssued).paddingRows j) = true := by
  intro j
  exact ⟨(candidate_padding_layout j).1,decide_eq_true (candidate_padding_layout j).2⟩

#print axioms candidate_padding_layout
#print axioms fixed_row0Inactive
#print axioms candidate_G4a_layout
end PTOP.GuardModel
