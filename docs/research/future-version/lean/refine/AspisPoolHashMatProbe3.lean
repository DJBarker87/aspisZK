import AspisPoolHashMatExact3
/-! Four bounded scalar cells feeding a named linear-helper certificate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1
theorem mat_probe_0_3 : aspis_statement.poseidon2.mat4_lazy_values (736660429#u32) (1074178728#u32) (1451789699#u32) (939883807#u32) = .ok (Array.make 4#usize [645079607#u32,1737819848#u32,1091619035#u32,173266387#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 (736660429#u32) (1074178728#u32) (1451789699#u32) (939883807#u32) (by decide) (by decide) (by decide) (by decide))
  rw [he]
  congr 1
  apply Aeneas.Std.Array.ext
  simp only [matResult3,Array.make_val,List.cons.injEq,and_true]
  repeat' apply And.intro
  all_goals apply UScalar.eq_of_val_eq
  all_goals norm_num [modWord3,UScalar.ofNatCore_val_eq]
#print axioms mat_probe_0_3
theorem mat_probe_1_3 : aspis_statement.poseidon2.mat4_lazy_values (692585440#u32) (1640685314#u32) (899947175#u32) (1969658055#u32) = .ok (Array.make 4#usize [586897464#u32,53521060#u32,1452204681#u32,2115253978#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 (692585440#u32) (1640685314#u32) (899947175#u32) (1969658055#u32) (by decide) (by decide) (by decide) (by decide))
  rw [he]
  congr 1
  apply Aeneas.Std.Array.ext
  simp only [matResult3,Array.make_val,List.cons.injEq,and_true]
  repeat' apply And.intro
  all_goals apply UScalar.eq_of_val_eq
  all_goals norm_num [modWord3,UScalar.ofNatCore_val_eq]
#print axioms mat_probe_1_3
theorem mat_probe_2_3 : aspis_statement.poseidon2.mat4_lazy_values (275460380#u32) (1544665175#u32) (2095855039#u32) (1640914777#u32) = .ok (Array.make 4#usize [331751513#u32,555852389#u32,197161729#u32,1306279967#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 (275460380#u32) (1544665175#u32) (2095855039#u32) (1640914777#u32) (by decide) (by decide) (by decide) (by decide))
  rw [he]
  congr 1
  apply Aeneas.Std.Array.ext
  simp only [matResult3,Array.make_val,List.cons.injEq,and_true]
  repeat' apply And.intro
  all_goals apply UScalar.eq_of_val_eq
  all_goals norm_num [modWord3,UScalar.ofNatCore_val_eq]
#print axioms mat_probe_2_3
theorem mat_probe_3_3 : aspis_statement.poseidon2.mat4_lazy_values (1008203663#u32) (528313886#u32) (409763953#u32) (1635569433#u32) = .ok (Array.make 4#usize [1351715076#u32,634725433#u32,820302813#u32,791376753#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 (1008203663#u32) (528313886#u32) (409763953#u32) (1635569433#u32) (by decide) (by decide) (by decide) (by decide))
  rw [he]
  congr 1
  apply Aeneas.Std.Array.ext
  simp only [matResult3,Array.make_val,List.cons.injEq,and_true]
  repeat' apply And.intro
  all_goals apply UScalar.eq_of_val_eq
  all_goals norm_num [modWord3,UScalar.ofNatCore_val_eq]
#print axioms mat_probe_3_3
end AspisRefine.PoolHash3
end
