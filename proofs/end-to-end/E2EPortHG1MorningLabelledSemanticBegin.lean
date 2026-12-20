import E2EPortHG1MorningLabelledLateFrontier
import AspisDigSemanticRecordState
import AspisDigSamplerValues

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.SemanticTranscript AspisRefine.SamplerValues
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Actual Prefix reads over its fixed 27 slots return the framed
record. The proof works for any contents of the source array. -/
theorem validated_record_in_bounds (p : r1_wire.Prefix) (row : U8) (small : row.val < 27) :
    r1_wire.Prefix.validated_record p row = .ok (.Ok ⟨row, recordAt p row⟩) := by
  have bound : row.val < p.records.val.length := by
    rw [p.records.property]
    simpa only [UScalar.ofNatCore_val_eq] using small
  have cast : (UScalar.cast .Usize row).val = row.val := by scalar_tac
  have read : Array.index_usize p.records (UScalar.cast .Usize row) = .ok (recordAt p row) := by
    simp only [recordAt, Array.index_usize, Array.getElem?_Usize_eq, cast,
      List.getElem?_eq_getElem bound, Option.getD_some]
  unfold r1_wire.Prefix.validated_record r1_wire.Prefix.record
  simp only [bind_tc_eq, lift, bind_ok, Aeneas.Std.bind_assoc]
  split
  · rename_i rejected
    scalar_tac
  · simp only [read, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

/-- The actual sampler cannot outer-stop on an aligned semantic record.
It returns the exact transition for every digest answer. -/
theorem semantic_validated_aligned (H : Oracle) (t : T)
    (record : r1_wire.ValidatedRecord) (rowOrder : record.row = t.next_row) (small : record.row.val ≤ 24) :
    ∃ q, r1_wire.SemanticTranscript.semantic_validated (dig H) t record =
      .ok (.Ok q, next H t record.row record.framed) := by
  have waveform := sample_block_behavior_of_state H (FinalRows.stateOfBytes t.state)
    t (bytes_stateOfBytes t.state).symm record.row record.framed
  simp only [if_pos rowOrder] at waveform
  have run := waveform.1
  unfold r1_wire.SemanticTranscript.semantic_validated
  simp only [r1_wire.ValidatedRecord.impl.row, r1_wire.ValidatedRecord.impl.framed, bind_tc_eq, bind_ok]
  split
  · rename_i rejected
    scalar_tac
  · rw [run]
    simp only [bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch, lift,
      qm31_sample_total, next]
    exact ⟨_, rfl⟩

#print axioms validated_record_in_bounds
#print axioms semantic_validated_aligned
end AspisE2E.PortH.G1.Labelled
