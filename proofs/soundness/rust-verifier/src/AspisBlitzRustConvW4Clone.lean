import AspisBlitzRustConvW4Allocation

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisV8R15.ExactTowerBase

theorem qm31_array_clone (n : Usize) (a : Array aspis_core.field.QM31 n) :
    core.array.CloneArray.clone aspis_core.field.QM31.Insts.CoreCloneClone a = .ok a := by
  obtain ⟨ls,hls,els,_⟩ := Final.result_of_spec _ _
    (List.clone_spec (clone := aspis_core.field.QM31.Insts.CoreCloneClone.clone)
      (l := a.val) (by intro x hx; rfl))
  unfold core.array.CloneArray.clone Array.clone
  simp only [hls,bind_tc_eq,bind_ok]
  apply congrArg Result.ok
  apply Aeneas.Std.Array.ext
  simpa only [Array.from_val] using els

#check qm31_array_clone
#print axioms qm31_array_clone
#print Aeneas.Std.Array
#print Aeneas.Std.Array.from
end AspisBlitzRustConvW4
