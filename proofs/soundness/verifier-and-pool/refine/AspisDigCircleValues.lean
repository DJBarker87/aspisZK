import AspisDigSemanticSampleValues

set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 CircleMap

def circleRow (r : aspis_core.r0_transcript.CircleRow) : U8 :=
  match r with | .First => 25#u8 | .Second => 26#u8

theorem circle_row_value
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (self out : T) (framed : Slice U8)
    (r : aspis_core.r0_transcript.CircleRow) (q : Point)
    (h : r1_wire.SemanticTranscript.circle_validated (dig H) self ⟨circleRow r,framed⟩ =
      .ok (.Ok q,out)) :
    CanonPoint q ∧ widePoint q = (selectedSample r
      (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes self.state)
        (circleRow r).val (codecModelBytes framed)))).1).val := by
  have ho := (circle_success H self out _ q h).1
  have hb := sample_block_behavior_of_state H (FinalRows.stateOfBytes self.state)
    self (bytes_stateOfBytes self.state).symm (circleRow r) framed
  simp only [if_pos ho] at hb
  obtain ⟨v,hv,hc,he⟩ := circle_sample_model contract
    (step H (H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes self.state)
      (circleRow r).val (codecModelBytes framed)))).1 r
  have bytes_eq : codecModelBytes framed = framed.val.map AspisRefine.byteOf := by rfl
  rw [bytes_eq] at hv
  cases r <;>
    simp only [r1_wire.SemanticTranscript.circle_validated,r1_wire.ValidatedRecord.impl.row,
      r1_wire.ValidatedRecord.impl.framed,circleRow,UScalar.ofNatCore,bind_tc_eq,bind_ok] at h hb hv
  all_goals
    rw [hb.1] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,lift,bind_tc_eq,bind_ok] at h
    rw [hv] at h
    simp only [bind_ok] at h
    have e : v = q := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective h)).1
    subst v
    exact ⟨hc,he⟩

#print axioms circle_row_value
end AspisRefine.SemanticTranscript
end
