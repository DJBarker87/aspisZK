import RplPremB2aFrames
import RplPremB2aInventory

/-! An explicit pure native-wire exposure configuration. Its decoder is an
ordinary byte function; source-derived reconstruction is a separate obligation.
Every successfully decoded tag-2 record exposes all 115 reconstructed points.
No equation to actual simulator output is assumed silently. -/
noncomputable section
open Classical
namespace ManySpend.RplPrem.B2a
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PTOP.ComposeReplayX PTOP.ComposeChallenge40P
abbrev TranscriptDecoder := Bytes → Option (PVSim.Causal.Publication × Reader40)

def transcriptExposure (decode : TranscriptDecoder)
    (wire : ManySpend2.AspisPublication.Publication) : List Bytes :=
  if wire.statement.tag = 2 then
    match decode wire.proofBytes with
    | none => []
    | some (pub,tc) => (transcriptLogX wire.statement pub tc).map Prod.fst
  else []

theorem transcriptExposure_conforms (decode : TranscriptDecoder) :
    ExposureFromTranscript (transcriptExposure decode) := by
  intro wire q hq
  unfold transcriptExposure at hq
  split at hq
  · rename_i tag
    cases hd : decode wire.proofBytes with
    | none => simp only [hd,List.not_mem_nil] at hq
    | some z =>
      obtain ⟨pub,tc⟩ := z
      exact ⟨tag,pub,tc,by simpa only [hd] using hq⟩
  · simp only [List.not_mem_nil] at hq

theorem transcriptExposure_exact (decode : TranscriptDecoder)
    (wire : ManySpend2.AspisPublication.Publication) (tag : wire.statement.tag = 2)
    (pub : PVSim.Causal.Publication) (tc : Reader40) (hd : decode wire.proofBytes = some (pub,tc)) :
    transcriptExposure decode wire = (transcriptLogX wire.statement pub tc).map Prod.fst ∧
    (transcriptExposure decode wire).length = 115 ∧
    (addressTargets (transcriptExposure decode wire)).length ≤ 575 := by
  have he : transcriptExposure decode wire = (transcriptLogX wire.statement pub tc).map Prod.fst := by
    simp only [transcriptExposure,if_pos tag,hd]
  rw [he]
  have hs := actual_transcript_size wire.statement pub tc
  exact ⟨rfl,by simpa only [List.length_map] using hs.1,hs.2⟩

theorem transcriptExposure_cap (decode : TranscriptDecoder)
    (wire : ManySpend2.AspisPublication.Publication) : (transcriptExposure decode wire).length ≤ 115 := by
  unfold transcriptExposure
  split
  · cases hd : decode wire.proofBytes with
    | none => simp
    | some z => simp only [List.length_map,transcriptLogX_length,le_refl]
  · simp
end ManySpend.RplPrem.B2a
end
#print axioms ManySpend.RplPrem.B2a.transcriptExposure_conforms
#print axioms ManySpend.RplPrem.B2a.transcriptExposure_exact
#print axioms ManySpend.RplPrem.B2a.transcriptExposure_cap
