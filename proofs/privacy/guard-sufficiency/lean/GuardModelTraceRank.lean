import GuardModelTraceLayout

/-! T2: list scans and linear ranges, without evaluating a concrete scan. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencySearch PTOP.GuardBridgeTraceRaw
open PTOP.GuardSufficiencyOwn
attribute [local instance] Classical.propDecidable Classical.decEq

 theorem eligible_range_list {f : Type*} [Field f]
    (raw : Fin 1024 → Fin 112 → f) (I : Set (Fin 1024)) (d : Fin 1024)
    (rs : List (Fin 1024)) :
    (eligibleMap raw I d rs.toFinset).range =
      Submodule.span f {v | v∈rs.map (balancedColumn raw I d)} := by
  rw [eligibleMap,matrix_range]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    change (fun i => if r∈rs.toFinset then balancedColumn raw I d r i else 0)∈_
    by_cases hr : r∈rs
    · simp only [List.mem_toFinset,if_pos hr]
      exact Submodule.subset_span (List.mem_map.mpr ⟨r,hr,rfl⟩)
    · simp only [List.mem_toFinset,if_neg hr]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    apply Submodule.subset_span
    refine ⟨r,?_⟩
    change (fun i => if r∈rs.toFinset then balancedColumn raw I d r i else 0)=_
    simp only [List.mem_toFinset,if_pos hr]

 theorem trace_private_list_range {Ch : Type} (c : Public Ch)
    (LastInactive : inactive c 1023) :
    (privateMap (raw c) {r | inactive c r} 1023).range =
      Submodule.span M31 {v | v∈privateRows.map (balancedRaw c 1023)} := by
  rw [private_range (raw c) {r | inactive c r} LastInactive]
  congr 1
  ext v
  constructor
  · rintro ⟨r,rfl⟩
    exact List.mem_map.mpr ⟨r, (mem_private_rows r).mpr r.property,rfl⟩
  · intro hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    exact ⟨⟨r,(mem_private_rows r).mp hr⟩,rfl⟩

 theorem trace_guard_rank {Ch : Type} (c : Public Ch)
    (LastInactive : inactive c 1023) (passed : traceGuard c) (i : Fin 16) :
    Module.finrank M31 (eligibleMap (raw c) {r | inactive c r} 1023
      (eligibleRows i).toFinset).range =
    Module.finrank M31 (privateMap (raw c) {r | inactive c r} 1023).range := by
  apply rank_equality_from_lazy_comparison
  intro hlt
  have h := passed i
  have hp : (fun r (k : Fin 112) => balancedRaw c 1023 r (Fin.castLE le_rfl k))=
      balancedRaw c 1023 := rfl
  change (PTOP.EndLink.searchColumns ((eligibleRows i).map _)).rank=112 ∨
    (PTOP.EndLink.searchColumns ((eligibleRows i).map _)).rank=
      (PTOP.EndLink.searchColumns (privateRows.map _)).rank at h
  rw [hp] at h
  simp only [searchColumns_rank_eq] at h
  rw [eligible_range_list] at hlt ⊢
  rw [trace_private_list_range c LastInactive]
  change Module.finrank M31 (Submodule.span M31
      {v | v∈(eligibleRows i).map (balancedColumn (raw c) {r | inactive c r} 1023)})=112 ∨
    Module.finrank M31 (Submodule.span M31
      {v | v∈(eligibleRows i).map (balancedColumn (raw c) {r | inactive c r} 1023)})=
    Module.finrank M31 (Submodule.span M31
      {v | v∈privateRows.map (balancedRaw c 1023)}) at h
  rcases h with h|h
  · omega
  · exact h

#print axioms eligible_range_list
#print axioms trace_private_list_range
#print axioms trace_guard_rank
end PTOP.GuardModel
