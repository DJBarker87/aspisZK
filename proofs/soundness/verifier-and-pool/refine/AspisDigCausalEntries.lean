import AspisDigCausalState
import AspisDigQueryPointwise

/-! Actual completed-entry challenges and typed-row projection facts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft

/-- Strengthen entry existence to the actual sampler value at its causal
prefix. Later rows cannot replace an earlier challenge. -/
theorem transcript_entry_value (pr : AspisR33.ProtocolR33) (b : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (hi : i < n) :
    let P := AspisR33.transcriptR33 pr b H pub pf i
    (AspisR33.transcriptR33 pr b H pub pf n).rounds[i]? =
      some (pr.msg b pf i P,(eval H (pr.samp i P (pr.msg b pf i P)).toProgram).2) := by
  dsimp only
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · change ((_ ++ [_])[i]?) = _
      rw [List.getElem?_append_left (by rw [AspisR33.transcript_length]; exact h)]
      exact ih h
    · have he : i = n := by omega
      subst i
      change ((_ ++ [_])[n]?) = _
      rw [List.getElem?_append_right (by rw [AspisR33.transcript_length])]
      simp only [AspisR33.transcript_length,Nat.sub_self,List.getElem?_cons_zero]

/-- The erased actual msgsOf entry, with its actual causal sampler value. -/
theorem erased_entry_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (n i : Nat) (hi : i < n) (h33 : i < 33) :
    let P := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
      (msgsOf D E pub b parsed H) i
    (transcript D E pub b parsed H n).rounds[i]? =
      some (LiteralTranscript.erase (msgsOf D E pub b parsed H i),
        (eval H (LiteralByteSampler.samp i P (msgsOf D E pub b parsed H i)).toProgram).2) := by
  dsimp only
  have he := transcript_entry_value (AspisR33.protocolR33 D E) b H pub
    (msgsOf D E pub b parsed H) n i hi
  dsimp only at he
  rw [AspisR33.message_off33 D E b _ i _ (by omega)] at he
  simp only [transcript,LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some]
  rfl

/-- Every completed row through 30 has an ordinary challenge constructor,
including malformed payloads: the sampler's constructor schedule is total. -/
theorem transcript_ordinary (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (n i : Nat) (hi : i < n) (h31 : i < 31) :
    ∃ m x s, (transcript D E pub b parsed H n).rounds[i]? = some (m,(TranscriptView.Value.ordinary x,s)) := by
  have he := transcript_entry_value (AspisR33.protocolR33 D E) b H pub
    (msgsOf D E pub b parsed H) n i hi
  dsimp only at he
  have hv := causal_row_value D E pub b parsed H hb i h31
  dsimp only at hv
  rw [hv] at he
  have he' : (transcript D E pub b parsed H n).rounds[i]? =
      some (LiteralTranscript.erase ((AspisR33.protocolR33 D E).msg b (msgsOf D E pub b parsed H) i
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub (msgsOf D E pub b parsed H) i)),
        causalStep H pub b parsed i
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (transcript D E pub b parsed H i))) := by
    simp only [transcript,LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some]
  unfold causalStep at he'
  split at he'
  all_goals exact ⟨_,_,_,he'⟩

/-- Recover the restored message and preserve its actual challenge at an
indexed typed row. The words are the model's existing byte-derived words. -/
theorem typedRows_entry (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (i : Nat)
    (m : RawCutTranscriptRun.ErasedMessage) (c : LiteralTranscript.Challenge)
    (h : tr.rounds[i]? = some (m,c)) :
    (OraclePortStoredDecisionDraftC4.typedRows parsed q tr)[i]? =
      some (OraclePortStoredDecisionDraftC4.restore (OraclePortStoredDecisionDraftC4.words parsed q) i m,c) := by
  simp only [OraclePortStoredDecisionDraftC4.typedRows,List.getElem?_mapIdx,h,Option.map_some]

#print axioms transcript_entry_value
#print axioms erased_entry_value
#print axioms transcript_ordinary
#print axioms typedRows_entry
end AspisRefine.Messages
end
