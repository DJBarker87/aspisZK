import ColumnShape36a
import I3LaneClaims
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- `ColumnShape` of the columns `semantic_columns` builds, from canonicality of its four inputs (the 26 base columns
of length 1024 with canonical entries; `h1`, `g`, `d` canonical). -/
theorem column_shape36 (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hsem : host_semantic.semantic_columns c1 h1 g d = ok columns)
    (hc1 : ∀ i, i < 26 → (c1[i]!).val.length = 1024 ∧ ∀ y ∈ (c1[i]!).val, CanonM31 y)
    (hh1 : ∀ q ∈ h1.val, CanonQM31 q) (hg : ∀ q ∈ g.val, CanonQM31 q) (hd : ∀ q ∈ d.val, CanonQM31 q) :
    ColumnShape columns := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hlen : columns.val.length = 29 := columns.property
  have hi29 : i < 29 := by omega
  have hread : columns.val[i] = columns[i]! := by
    rw [Array.getElem!_Nat_eq]; exact (getElem!_pos columns.val i hi).symm
  rw [hread]
  have h1len : h1.val.length = 1024 := h1.property
  have glen : g.val.length = 1024 := g.property
  have dlen : d.val.length = 1024 := d.property
  by_cases h26 : i < 26
  · have e := semantic_columns_lane23 c1 h1 g d columns (fun j hj => le_of_eq (hc1 j hj).1) hsem i h26
    obtain ⟨l, cn⟩ := hc1 i h26
    show (columns[i]!).val.length = 1024 ∧ _
    rw [e]
    refine ⟨by simpa using l, ?_⟩
    intro y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
    exact nativeLiftM31_canonical m (cn m hm)
  · have hi' : i = 26 ∨ i = 27 ∨ i = 28 := by omega
    obtain ⟨e27, e28⟩ := semantic_columns_gd36 c1 h1 g d columns hsem
    have e26 := semantic_columns_h1_26 c1 h1 g d columns hsem
    rcases hi' with rfl | rfl | rfl
    · show (columns[26]!).val.length = 1024 ∧ _
      rw [e26]; exact ⟨h1len, hh1⟩
    · show (columns[27]!).val.length = 1024 ∧ _
      rw [e27]; exact ⟨glen, hg⟩
    · show (columns[28]!).val.length = 1024 ∧ _
      rw [e28]; exact ⟨dlen, hd⟩

#print axioms column_shape36
end I3
