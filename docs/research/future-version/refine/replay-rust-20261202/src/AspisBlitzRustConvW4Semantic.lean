import AspisBlitzRustConvW2Semantic
import AspisDigCircleSemantic

set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisRefine
open AspisRefine.SemanticTranscript
open AspisV8R19.SourceDuplexStep

/-- Construct successful circle calls at semantic rows 25 and 26. No returned
source result is assumed. The complete semantic arithmetic join is separate. -/
theorem semantic_circle_converse
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (t : T) (record : r1_wire.ValidatedRecord)
    (valid : record.row = 25#u8 ∨ record.row = 26#u8)
    (ordered : record.row = t.next_row) :
    ∃ point out,
      r1_wire.SemanticTranscript.circle_validated (dig H) t record = .ok (.Ok point,out) ∧
      out = next H t record.row record.framed := by
  have h := circle_validated_model contract H (FinalRows.stateOfBytes t.state) t.next_row record
  dsimp only at h
  rw [bytes_stateOfBytes] at h
  have et : (⟨t.state,(),t.next_row⟩ : T) = t := by cases t; rfl
  rw [et] at h
  simp only [if_pos valid,if_pos ordered] at h
  simp only [bind_tc_eq] at h
  rw [Parser.bind_eq_ok_iff] at h
  obtain ⟨⟨r,out⟩,hs,he⟩ := h
  dsimp only at he
  have hr := congrArg Prod.fst (Result.ok_injective he)
  cases r with
  | Err e => cases hr
  | Ok point => exact ⟨point,out,hs,(circle_success H t out record point hs).2⟩

#check semantic_circle_converse
#print axioms semantic_circle_converse
end AspisBlitzRustConvW4
end
