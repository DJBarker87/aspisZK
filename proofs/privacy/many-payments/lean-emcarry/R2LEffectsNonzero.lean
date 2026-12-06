import R2LEffectsEquality

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Prelude
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

theorem sourceState_val_injective {s t : State}
    (h : (sourceState s).val = (sourceState t).val) : s = t := by
  have hb := congrArg (List.map sourceByte) h
  rw [sourceState_bytes, sourceState_bytes] at hb
  exact List.ofFn_injective hb

theorem sourceState_zero_val :
    (sourceState (fun _ => 0)).val = (Array.repeat 32#usize 0#u8).val := by
  simp [sourceState, Array.make_val, List.ofFn_const, Array.repeat]
  apply UScalar.eq_of_val_eq
  rw [U8.ofNatCore_val_eq]
  rfl

theorem sourceState_eq_zero_iff (s : State) :
    (sourceState s).val = (Array.repeat 32#usize 0#u8).val ↔ ¬nonzero s := by
  rw [← sourceState_zero_val]
  constructor
  · intro h
    have hz := sourceState_val_injective h
    simp [hz, nonzero]
  · intro h
    have hz : s = fun _ => 0 := by
      funext i
      by_contra hi
      exact h ⟨i,hi⟩
    rw [hz]

theorem sourceState_ne_zero (s : State) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      (sourceState s) (Array.repeat 32#usize 0#u8) = ok (decide (nonzero s)) := by
  simp only [byte_array_ne, ne_eq, sourceState_eq_zero_iff, not_not]

#print axioms sourceState_val_injective
#print axioms sourceState_zero_val
#print axioms sourceState_eq_zero_iff
#print axioms sourceState_ne_zero
end PTOP.R2L
end
