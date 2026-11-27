import I3SelectorExpandLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem selector_initial {N : Usize} (initial : Array aspis_core.field.QM31 N) (hn : 0 < N.val)
    (success : Array.update (Array.repeat N aspis_core.field.QM31.ZERO) 0#usize aspis_core.field.QM31.ONE=ok initial) :
    (∀ q ∈ initial.val, CanonQM31 q) ∧ absQM31 initial[0]! =1 := by
  refine ⟨array_update_predicate CanonQM31 _ initial _ _
    (I1.array_repeat_preserves _ _ _ qm31_zero_canon) qm31_one_canon success,?_⟩
  have he := I2.update_read_written (Array.repeat N aspis_core.field.QM31.ZERO) initial 0#usize
    aspis_core.field.QM31.ONE (by simpa [Array.length] using hn) success
  simpa only [show (0#usize).val=0 from rfl,absQM31_one] using congrArg absQM31 he

#print axioms selector_initial
end I3
