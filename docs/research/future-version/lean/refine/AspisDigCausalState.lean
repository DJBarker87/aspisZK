import AspisDigMsgsAlignment

/-! Causal state normalization through the second opening row. This computes
from the actual msgsOf transcript, without assuming any state alignment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft

/-- One ordinary causal row, including public initialization and the row-26
reseed. The query row is deliberately outside the normalization theorem. -/
def causalStep (H : Bytes → State) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (i : Nat) (s : State) : LiteralTranscript.Challenge :=
  if i = 0 then
    let z := H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b))
    let a := H (RawTranscriptFrameBytes.rowZero z)
    (.ordinary (SelectedChallengeMap.sigma 0 (step H a).1), (step H a).2)
  else
    let a := H (RawTranscriptFrameBytes.absorb s i (rowBytes (storedView b parsed) i))
    let c := step H a
    (.ordinary (SelectedChallengeMap.sigma i c.1),
      if i = 26 then H (RawTranscriptFrameBytes.reseed pub.tag c.2) else c.2)

def causalState (H : Bytes → State) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) : Nat → State
  | 0 => SelectedTranscriptParams.params.iv
  | n+1 => (causalStep H pub b parsed n (causalState H pub b parsed n)).2

/-- The actual causal sampler at any row through 30 is this small symbolic
transition. No generated recurrence is normalized by the kernel. -/
theorem causal_row_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (i : Nat) (hi : i < 31) :
    let P := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
      (msgsOf D E pub b parsed H) i
    (eval H ((AspisR33.protocolR33 D E).samp i P
      ((AspisR33.protocolR33 D E).msg b (msgsOf D E pub b parsed H) i P)).toProgram).2 =
      causalStep H pub b parsed i
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) := by
  dsimp only
  rw [AspisR33.message_off33 D E b _ i _ (by omega)]
  change (eval H (LiteralByteSampler.samp i _ _).toProgram).2 = _
  rw [← Operations.row_eq]
  by_cases h0 : i = 0
  · subst i
    simp [Operations.row, msgsOf_off33 D E pub b parsed H 0 (by omega), baseMsgs,
      LiteralTranscript.erase, Operations.plain, eval, causalStep, step,
      AspisR33.transcriptR33]
  · have he := early_bytes D E pub b parsed H hb i (by omega) (by omega)
    cases i with
    | zero => contradiction
    | succ j =>
      simp only [Operations.row, he]
      by_cases h26 : j+1 = 26
      · simp [h26, eval, causalStep, Operations.plain, step,
          LiteralTranscript.erasePrefix, AspisR33.transcript_statement]
      · simp [h26, show j+1 ≠ 31 by omega, eval, causalStep, Operations.plain, step,
          LiteralTranscript.erasePrefix, AspisR33.transcript_statement]

/-- State after rows 0..30 of the actual transcript equals the explicit
recurrence, including row 26's reseed, for every total oracle. -/
theorem transcript_causal_state (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (n : Nat) (hn : n ≤ 31) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (transcript D E pub b parsed H n) =
      causalState H pub b parsed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hv := congrArg Prod.snd (causal_row_value D E pub b parsed H hb n (by omega))
    change UnifiedSampler.stateOf _ (LiteralTranscript.erasePrefix
      ((AspisR33.transcriptR33 _ b H pub _ n).ext _ _)) = _
    rw [LiteralTranscript.erasePrefix_ext, UnifiedSampler.stateOf_ext]
    rw [hv]
    change (causalStep H pub b parsed n
      (UnifiedSampler.stateOf _ (transcript D E pub b parsed H n))).2 = _
    rw [ih (by omega)]
    rfl

#print axioms causal_row_value
#print axioms transcript_causal_state
end AspisRefine.Messages
end
