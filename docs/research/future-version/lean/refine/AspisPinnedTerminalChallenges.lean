import AspisPinnedTerminalView
import AspisPinnedChallenge01
import AspisPinnedChallenge02
import AspisPinnedChallenge03
import AspisPinnedChallenge04
import AspisPinnedChallenge05
import AspisPinnedChallenge06
import AspisPinnedChallenge07
import AspisPinnedChallenge08
import AspisPinnedChallenge09
import AspisPinnedChallenge10
import AspisPinnedChallenge11
import AspisPinnedChallenge12
import AspisPinnedChallenge13
import AspisPinnedChallenge14

/-! Ordinary challenges at the actual common opening view. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] AspisR33.transcriptR33 proofBytes

theorem terminal_initial_value (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (root : State) (word : LiteralTranscript.C1Word) (s z b x : State)
    (ha : H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root) = s)
    (hz : H (RawTranscriptFrameBytes.rowZero s) = z)
    (hb : H (bytes z ++ [1]) = b) (hx : H (bytes z ++ [2]) = x) :
    (eval H (LiteralByteSampler.samp 0 P (.initial root word)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 0 b),x) := by
  rw [← AspisRefine.Operations.row_eq]
  simp only [AspisRefine.Operations.row,LiteralTranscript.erase,eval,ha]
  exact plain_value H 0 _ z b x hz hb hx

theorem terminal_ordinary00_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 0 =
      some TerminalPoint00 := by
  have hv : (eval H (LiteralByteSampler.samp 0 (pinnedTranscript D E H 0)
      (pinnedInput.proof 0)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 0 reply0002),reply0003) := by
    rw [pinned_message_zero]
    apply terminal_initial_value H _ root _ reply0000 reply0001 reply0002 reply0003
    · rw [show (pinnedTranscript D E H 0).statement = pinnedInput.statement from AspisR33.transcript_statement ..]
      exact recorded_answer0000 H h
    · exact recorded_answer0001 H h
    · exact recorded_answer0002 H h
    · exact recorded_answer0003 H h
  have entry := AspisRefine.HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 0 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E _ _ _ _ (by omega)] at entry
  rw [LiteralChallengeRead.ordinaryAt,entry]
  change (match (eval H (LiteralByteSampler.samp 0 (pinnedTranscript D E H 0)
    (pinnedInput.proof 0)).toProgram).2.1 with | .ordinary v => some v | _ => none) = _
  rw [hv,TerminalDigits00Value]

theorem terminal_ordinary_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H)
    (j : Fin 25) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds j.val =
      some (TerminalChallenges j) := by
  fin_cases j
  · exact terminal_ordinary00_of_recorded D E H h
  · rw [ordinary01_of_recorded D E H h,TerminalDigits01Value]; rfl
  · rw [ordinary02_of_recorded D E H h,TerminalDigits02Value]; rfl
  · rw [ordinary03_of_recorded D E H h,TerminalDigits03Value]; rfl
  · rw [ordinary04_of_recorded D E H h,TerminalDigits04Value]; rfl
  · rw [ordinary05_of_recorded D E H h,TerminalDigits05Value]; rfl
  · rw [ordinary06_of_recorded D E H h,TerminalDigits06Value]; rfl
  · rw [ordinary07_of_recorded D E H h,TerminalDigits07Value]; rfl
  · rw [ordinary08_of_recorded D E H h,TerminalDigits08Value]; rfl
  · rw [ordinary09_of_recorded D E H h,TerminalDigits09Value]; rfl
  · rw [ordinary10_of_recorded D E H h,TerminalDigits10Value]; rfl
  · rw [ordinary11_of_recorded D E H h,TerminalDigits11Value]; rfl
  · rw [ordinary12_of_recorded D E H h,TerminalDigits12Value]; rfl
  · rw [ordinary13_of_recorded D E H h,TerminalDigits13Value]; rfl
  · rw [ordinary14_of_recorded D E H h,TerminalDigits14Value]; rfl
  · exact SemanticDigits00Actual D E H h
  · exact SemanticDigits01Actual D E H h
  · exact SemanticDigits02Actual D E H h
  · exact SemanticDigits03Actual D E H h
  · exact SemanticDigits04Actual D E H h
  · exact SemanticDigits05Actual D E H h
  · exact SemanticDigits06Actual D E H h
  · exact SemanticDigits07Actual D E H h
  · exact SemanticDigits08Actual D E H h
  · exact SemanticDigits09Actual D E H h

theorem terminal_common_challenges_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H)
    (v : LiteralOpeningView.View) (hv : LiteralOpeningView.read (pinnedReadRows D E H) = some v)
    (j : Fin 25) :
    (v.semantic.map Prod.snd).getD j.val 0 = TerminalChallenges j := by
  have hj := opening_read_challenges (pinnedReadRows D E H) v hv j.val j.isLt
  rw [pinned_read_rows_ordinary D E H j.val (by omega),
    terminal_ordinary_of_recorded D E H h j] at hj
  simpa only [List.getD_eq_getElem?_getD,hj,Option.getD_some] 

#print axioms terminal_initial_value
#print axioms terminal_ordinary00_of_recorded
#print axioms terminal_ordinary_of_recorded
#print axioms terminal_common_challenges_of_recorded
end AspisRefine.PinnedArithmetic
