import R2LAttemptExtraEchelon

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Pure rank core: a nonzero scaling preserves the generated row submodule. -/
theorem extra_rowspan_scale {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq I] (rows : I → V) (i : I) (a : K) (ha : a ≠ 0) :
    Submodule.span K (Set.range (Function.update rows i (a • rows i))) =
      Submodule.span K (Set.range rows) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨r, rfl⟩
    change Function.update rows i (a • rows i) r ∈ Submodule.span K (Set.range rows)
    by_cases same : r = i
    · subst r
      rw [Function.update_self]
      exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self i))
    · rw [Function.update_of_ne same]
      exact Submodule.subset_span (Set.mem_range_self r)
  · apply Submodule.span_le.mpr
    rintro v ⟨r, rfl⟩
    change rows r ∈ Submodule.span K (Set.range (Function.update rows i (a • rows i)))
    by_cases same : r = i
    · subst r
      have scaled : a • rows i ∈ Submodule.span K (Set.range (Function.update rows i (a • rows i))) := by
        have h := (Submodule.subset_span (Set.mem_range_self i) :
          Function.update rows i (a • rows i) i ∈ Submodule.span K (Set.range (Function.update rows i (a • rows i))))
        rw [Function.update_self] at h
        exact h
      have h := Submodule.smul_mem _ a⁻¹ scaled
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h
    · have h := (Submodule.subset_span (Set.mem_range_self r) :
        Function.update rows i (a • rows i) r ∈ Submodule.span K (Set.range (Function.update rows i (a • rows i))))
      rw [Function.update_of_ne same] at h
      exact h

/-- Pure rank core: subtracting a multiple of a different retained row preserves
row span. Distinctness is explicit because replacing the pivot itself may lose rank. -/
theorem extra_rowspan_subtract {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq I] (rows : I → V) (target pivot : I) (different : pivot ≠ target) (a : K) :
    Submodule.span K (Set.range (Function.update rows target (rows target - a • rows pivot))) =
      Submodule.span K (Set.range rows) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨r, rfl⟩
    change Function.update rows target (rows target - a • rows pivot) r ∈ Submodule.span K (Set.range rows)
    by_cases same : r = target
    · subst r
      rw [Function.update_self]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self target))
        (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self pivot)))
    · rw [Function.update_of_ne same]
      exact Submodule.subset_span (Set.mem_range_self r)
  · apply Submodule.span_le.mpr
    rintro v ⟨r, rfl⟩
    change rows r ∈ Submodule.span K (Set.range (Function.update rows target (rows target - a • rows pivot)))
    by_cases same : r = target
    · subst r
      have retained : rows pivot ∈ Submodule.span K
          (Set.range (Function.update rows target (rows target - a • rows pivot))) := by
        have h := (Submodule.subset_span (Set.mem_range_self pivot) :
          Function.update rows target (rows target - a • rows pivot) pivot ∈ Submodule.span K
            (Set.range (Function.update rows target (rows target - a • rows pivot))))
        rw [Function.update_of_ne different] at h
        exact h
      have replaced : rows target - a • rows pivot ∈ Submodule.span K
          (Set.range (Function.update rows target (rows target - a • rows pivot))) := by
        have h := (Submodule.subset_span (Set.mem_range_self target) :
          Function.update rows target (rows target - a • rows pivot) target ∈ Submodule.span K
            (Set.range (Function.update rows target (rows target - a • rows pivot))))
        rw [Function.update_self] at h
        exact h
      have h := Submodule.add_mem _ replaced (Submodule.smul_mem _ a retained)
      simpa only [sub_add_cancel] using h
    · have h := (Submodule.subset_span (Set.mem_range_self r) :
        Function.update rows target (rows target - a • rows pivot) r ∈ Submodule.span K
          (Set.range (Function.update rows target (rows target - a • rows pivot))))
      rw [Function.update_of_ne same] at h
      exact h

#print axioms extra_rowspan_scale
#print axioms extra_rowspan_subtract
end PTOP.R2L
end
