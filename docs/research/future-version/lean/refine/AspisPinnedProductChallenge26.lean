import AspisPinnedSpecialChallenges
import AspisPinnedChallenge25
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local irreducible] semanticRows AspisR33.transcriptR33 proofBytes
theorem product_ordinary26_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 26 =
      some (SelectedChallengeMap.sigma 26 reply0080) := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 26 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 26 _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 26 (pinnedTranscript D E H 26) (pinnedInput.proof 26)).toProgram).2.1 with
    | .ordinary v => some v
    | _ => none) = _
  rw [challenge26_of_recorded D E H h]
#print axioms product_ordinary26_of_recorded
end AspisRefine.PinnedArithmetic
