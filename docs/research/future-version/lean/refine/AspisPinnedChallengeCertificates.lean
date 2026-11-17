import AspisPinnedTranscriptCertificates

/-! Values as well as states of the unchanged sampler. Squeeze and advance
are retained as separate oracle calls on the same absorbed state. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedCertificates
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

theorem plain_value (H : Bytes → State) (i : Nat) (a : Bytes) (s b x : State)
    (ha : H a = s) (hb : H (bytes s ++ [1]) = b) (hx : H (bytes s ++ [2]) = x) :
    (eval H (AspisRefine.Operations.plain i a)).2 =
      (.ordinary (SelectedChallengeMap.sigma i b),x) := by
  simp only [AspisRefine.Operations.plain,eval,ha,squeeze,hb,
    AspisV8R19.DuplexFrames.advance,hx]

theorem payload_value (H : Bytes → State) (i : Nat) (P : LiteralTranscript.Prefix)
    (msg : LiteralTranscript.Message) (m : SelectedTranscriptParams.Message)
    (hi : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (erase : LiteralTranscript.erase msg = .payload m) (s b x : State)
    (ha : H (RawTranscriptFrameBytes.absorb
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) i m.val) = s)
    (hb : H (bytes s ++ [1]) = b) (hx : H (bytes s ++ [2]) = x) :
    (eval H (LiteralByteSampler.samp i P msg).toProgram).2 =
      (.ordinary (SelectedChallengeMap.sigma i b),x) := by
  rw [← AspisRefine.Operations.row_eq]
  cases i with
  | zero => contradiction
  | succ i =>
    simp only [AspisRefine.Operations.row,erase,ite_eq_right h26,ite_eq_right h31]
    exact plain_value H (i+1) _ s b x ha hb hx

#print axioms plain_value
#print axioms payload_value
end AspisRefine.PinnedCertificates
