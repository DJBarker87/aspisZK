import E2EPortHG1MorningLabelledSemanticBegin
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.SemanticTranscript AspisRefine.SamplerValues
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

private theorem next_row (H : Oracle) (t : T) (row : U8) (framed : Slice U8) :
    (next H t row framed).next_row = U8.wrapping_add t.next_row 1#u8 := rfl

theorem write_slot {A : Type} (a : Array A 10#usize) (i : Usize) (bounded : i.val < 10) :
    Array.index_mut_usize a i =
      .ok (a.val[i.val]'(by have n := a.property; scalar_tac), fun x => a.set i x) := by
  have length : i.val < a.val.length := by
    rw [a.property]
    simpa only [UScalar.ofNatCore_val_eq] using bounded
  have selected : Array.index_usize a i = .ok (a.val[i.val]'length) := by
    simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem length]
  simp only [Array.index_mut_usize, selected, bind_tc_eq, bind_ok]


theorem begin_transition (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (row after : U8) (order : t.next_row = row) (small : row.val ≤ 24)
    (succ : U8.wrapping_add row 1#u8 = after) :
    ∃ word out,
      r1_wire.SemanticTranscript.semantic_validated (dig H) t ⟨row, recordAt p row⟩ =
        .ok (.Ok word, out) ∧ out.next_row = after := by
  obtain ⟨word,run⟩ := semantic_validated_aligned H t ⟨row, recordAt p row⟩ order.symm small
  refine ⟨word,_,run,?_⟩
  rw [next_row,order,succ]

#print axioms begin_transition
#print axioms write_slot
end AspisE2E.PortH.G1.Labelled
