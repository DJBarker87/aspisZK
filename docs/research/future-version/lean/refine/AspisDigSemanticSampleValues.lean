import AspisDigCausalRecords
import AspisDigSamplerValues
import AspisDigCircleSemantic

set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisV8R15.ExactTowerBase

def recordBlock (H : Oracle) (p : r1_wire.Prefix) (row : U8) (t : T) : State :=
  (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes t.state)
    row.val (codecModelBytes (recordAt p row))))).1

theorem semantic_success_value (H : Oracle) (self out : T)
    (record : r1_wire.ValidatedRecord) (q : aspis_core.field.QM31)
    (h : r1_wire.SemanticTranscript.semantic_validated (dig H) self record =
      .ok (.Ok q,out)) :
    CanonQM31 q ∧ absQM31 q = R0P.SemSource.qm31Sample
      (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes self.state)
        record.row.val (codecModelBytes record.framed)))).1 := by
  have ho := (semantic_success H self out record q h).1
  have hb := sample_block_behavior_of_state H (FinalRows.stateOfBytes self.state)
    self (bytes_stateOfBytes self.state).symm record.row record.framed
  simp only [if_pos ho] at hb
  unfold r1_wire.SemanticTranscript.semantic_validated at h
  simp only [r1_wire.ValidatedRecord.impl.row,r1_wire.ValidatedRecord.impl.framed,
    bind_tc_eq,bind_ok] at h
  split at h
  · have he := Result.ok_injective h; cases (Prod.mk.inj he).1
  · rw [hb.1] at h
    obtain ⟨v,hv,he⟩ := SamplerValues.qm31_sample_refines
      (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes self.state)
        record.row.val (codecModelBytes record.framed)))).1
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,lift,bind_tc_eq,bind_ok] at h
    simp only [codecModelBytes,byteOf] at hv h
    have bytes_eq : codecModelBytes record.framed = record.framed.val.map AspisRefine.byteOf := by rfl
    change sampler.qm31_sample (bytesOf (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes self.state) record.row.val (codecModelBytes record.framed)))).1) = .ok v at hv
    simp only [bytes_eq] at hv
    rw [hv] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,lift,bind_tc_eq,bind_ok] at h
    have eq := (Prod.mk.inj (Result.ok_injective h)).1
    have e : v = q := core.result.Result.Ok.inj eq
    subst v
    exact ⟨he.1,he.2⟩

#print axioms semantic_success_value
end AspisRefine.SemanticTranscript
end
