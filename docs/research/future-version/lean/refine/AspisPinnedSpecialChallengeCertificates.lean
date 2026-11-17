import AspisPinnedChallengeCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedCertificates
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

theorem initial_value (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (root : State) (word : LiteralTranscript.C1Word) (s z b x : State)
    (ha : H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root) = s)
    (hz : H (RawTranscriptFrameBytes.rowZero s) = z)
    (hb : H (bytes z ++ [1]) = b) (hx : H (bytes z ++ [2]) = x) :
    (eval H (LiteralByteSampler.samp 0 P (.initial root word)).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 0 b),x) := by
  rw [← AspisRefine.Operations.row_eq]
  simp only [AspisRefine.Operations.row,LiteralTranscript.erase,eval,ha]
  exact plain_value H 0 _ z b x hz hb hx

theorem reseed_value (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (msg : LiteralTranscript.Message) (m : SelectedTranscriptParams.Message)
    (erase : LiteralTranscript.erase msg = .payload m) (s b x y : State)
    (ha : H (RawTranscriptFrameBytes.absorb
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) 26 m.val) = s)
    (hb : H (bytes s ++ [1]) = b) (hx : H (bytes s ++ [2]) = x)
    (hy : H (RawTranscriptFrameBytes.reseed P.statement.tag x) = y) :
    (eval H (LiteralByteSampler.samp 26 P msg).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma 26 b),y) := by
  rw [← AspisRefine.Operations.row_eq]
  simp only [AspisRefine.Operations.row,erase,ite_true,eval,ha,squeeze,hb,
    AspisV8R19.DuplexFrames.advance,hx,hy]

#print axioms initial_value
#print axioms reseed_value
end AspisRefine.PinnedCertificates
