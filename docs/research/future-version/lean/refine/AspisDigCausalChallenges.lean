import AspisDigContextQueries
import AspisDigVerifiedValues

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

def causalBlock (H : Oracle) (pub : LiteralTranscript.Public) (b : Bytes)
    (parsed : Parsed) (i : Nat) : State :=
  (step H (H (RawTranscriptFrameBytes.absorb (causalState H pub b parsed i) i
    (rowBytes (storedView b parsed) i)))).1

theorem readRows_challenge (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144) (hb : ParseFact_rowBounds b parsed)
    (i : Nat) (hlo : 0 < i) (hhi : i < 31) :
    LiteralChallengeRead.ordinaryAt (readRows D E pub b parsed H q) i =
      some (SelectedChallengeMap.sigma i (causalBlock H pub b parsed i)) := by
  have he := transcript_entry_value (AspisR33.protocolR33 D E) b H pub
    (msgsOf D E pub b parsed H) 40 i (by omega)
  dsimp only at he
  have hv := causal_row_value D E pub b parsed H hb i hhi
  dsimp only at hv
  rw [hv] at he
  have he' : (transcript D E pub b parsed H 40).rounds[i]? =
      some (LiteralTranscript.erase ((AspisR33.protocolR33 D E).msg b (msgsOf D E pub b parsed H) i
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub (msgsOf D E pub b parsed H) i)),
        causalStep H pub b parsed i
          (UnifiedSampler.stateOf SelectedTranscriptParams.params (transcript D E pub b parsed H i))) := by
    simp only [transcript,LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some]
  rw [transcript_causal_state D E pub b parsed H hb i (by omega)] at he'
  have row := readRows_entry D E pub b parsed H q i (by omega) _ _ he'
  simp only [LiteralChallengeRead.ordinaryAt,row,Option.bind_some,causalStep,
    if_neg (by omega : i ≠ 0)]
  rfl

#print axioms readRows_challenge
end AspisRefine.Messages
end
