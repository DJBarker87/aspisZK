import AspisDigCausalEntries

/-! Exact completed query/rho entries of the actual causal msgsOf transcript. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft
attribute [local irreducible] Q22SamplerProgram.challengeRun causalState

def queryTail (H : Bytes → State) (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) :=
  (Q22SamplerProgram.challengeRun H (H (RawTranscriptFrameBytes.absorb
    (causalState H pub b parsed 31) 31 (rowBytes (storedView b parsed) 31)))).2

def rhoTail (H : Bytes → State) (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) :
    LiteralTranscript.E × State :=
  let qr := queryTail H pub b parsed
  let a := H (RawTranscriptFrameBytes.absorb qr.2 32 (rowBytes (storedView b parsed) 32))
  (R0P.SemSource.semChal (step H a).1,(step H a).2)

theorem msgsOf_tail_payload (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (i : Nat) (hi : i = 31 ∨ i = 32) :
    msgsOf D E pub b parsed H i = .payload (bounded (rowBytes (storedView b parsed) i)) := by
  rw [msgsOf_off33 D E pub b parsed H i (by omega)]
  simp only [baseMsgs,if_neg (by omega : i ≠ 0),if_pos (by omega : i < 33),
    if_neg (by omega : i ≠ 2),if_neg (by omega : i ≠ 30)]

/-- Causal state after a row is precisely the state returned by that row's
actual sampler. This holds even for query exhaustion and derived row 33. -/
theorem state_after_row (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) (i : Nat) :
    let pr := AspisR33.protocolR33 D E
    let P := AspisR33.transcriptR33 pr b H pub (msgsOf D E pub b parsed H) i
    UnifiedSampler.stateOf SelectedTranscriptParams.params (transcript D E pub b parsed H (i+1)) =
      (eval H (pr.samp i P (pr.msg b (msgsOf D E pub b parsed H) i P)).toProgram).2.2 := by
  dsimp only
  change UnifiedSampler.stateOf _ (LiteralTranscript.erasePrefix
    ((AspisR33.transcriptR33 _ b H pub _ i).ext _ _)) = _
  rw [LiteralTranscript.erasePrefix_ext,UnifiedSampler.stateOf_ext]

theorem query_sampler_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) :
    let P := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub (msgsOf D E pub b parsed H) 31
    (eval H (LiteralByteSampler.samp 31 P (msgsOf D E pub b parsed H 31)).toProgram).2 =
      (TranscriptView.Value.queries (queryTail H pub b parsed).1,(queryTail H pub b parsed).2) := by
  dsimp only
  rw [msgsOf_tail_payload D E pub b parsed H 31 (by omega),model_query_value]
  have hs := transcript_causal_state D E pub b parsed H hb 31 (by omega)
  change UnifiedSampler.stateOf _ (LiteralTranscript.erasePrefix _) = _ at hs
  rw [hs,bounded_exact _ (hb 31 (by omega) (by omega))]
  rfl

theorem query_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (n : Nat) (hn : 31 < n) :
    (transcript D E pub b parsed H n).rounds[31]? = some
      (LiteralTranscript.erase (msgsOf D E pub b parsed H 31),
        (TranscriptView.Value.queries (queryTail H pub b parsed).1,(queryTail H pub b parsed).2)) := by
  have he := erased_entry_value D E pub b parsed H n 31 hn (by omega)
  dsimp only at he
  rw [query_sampler_value D E pub b parsed H hb] at he
  exact he

theorem query_state (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (transcript D E pub b parsed H 32) =
      (queryTail H pub b parsed).2 := by
  have hs := state_after_row D E pub b parsed H 31
  dsimp only at hs
  rw [AspisR33.message_off33 D E b _ 31 _ (by omega)] at hs
  change UnifiedSampler.stateOf _ (transcript D E pub b parsed H 32) =
    (eval H (LiteralByteSampler.samp 31 _ (msgsOf D E pub b parsed H 31)).toProgram).2.2 at hs
  rw [query_sampler_value D E pub b parsed H hb] at hs
  exact hs

theorem model_rho_value (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : SelectedTranscriptParams.Message) :
    (eval H (LiteralByteSampler.samp 32 P (.payload m)).toProgram).2 =
      let a := H (RawTranscriptFrameBytes.absorb
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) 32 m.val)
      (TranscriptView.Value.ordinary (R0P.SemSource.semChal (step H a).1),(step H a).2) := by
  rw [← Operations.row_eq]
  simp only [Operations.row,LiteralTranscript.erase,Operations.plain,eval]
  rfl

theorem rho_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (n : Nat) (hn : 32 < n) :
    (transcript D E pub b parsed H n).rounds[32]? = some
      (LiteralTranscript.erase (msgsOf D E pub b parsed H 32),
        (TranscriptView.Value.ordinary (rhoTail H pub b parsed).1,(rhoTail H pub b parsed).2)) := by
  have he := erased_entry_value D E pub b parsed H n 32 hn (by omega)
  dsimp only at he
  rw [msgsOf_tail_payload D E pub b parsed H 32 (by omega),model_rho_value] at he
  have hs := query_state D E pub b parsed H hb
  change UnifiedSampler.stateOf _ (LiteralTranscript.erasePrefix _) = _ at hs
  rw [hs,bounded_exact _ (hb 32 (by omega) (by omega))] at he
  exact he

#print axioms msgsOf_tail_payload
#print axioms state_after_row
#print axioms query_sampler_value
#print axioms query_entry
#print axioms query_state
#print axioms model_rho_value
#print axioms rho_entry
end AspisRefine.Messages
end
