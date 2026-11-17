import AspisPinnedInput
import AspisDigOperations

/-! Continuation-state equations for the unchanged literal sampler. Challenge
arithmetic remains opaque; these equations track actual state and query order. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedCertificates
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

theorem plain_state (H : Bytes → State) (i : Nat) (a : Bytes) (s x : State)
    (ha : H a = s) (hx : H (bytes s ++ [2]) = x) :
    (eval H (AspisRefine.Operations.plain i a)).2.2 = x := by
  simp only [AspisRefine.Operations.plain, eval, ha,
    AspisV8R19.DuplexFrames.advance, hx]

theorem initial_state (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (root : State) (word : LiteralTranscript.C1Word) (s z x : State)
    (ha : H (RawTranscriptFrameBytes.publicInit P.statement.pubBytes root) = s)
    (hz : H (RawTranscriptFrameBytes.rowZero s) = z)
    (hx : H (bytes z ++ [2]) = x) :
    (eval H (LiteralByteSampler.samp 0 P (.initial root word)).toProgram).2.2 = x := by
  rw [← AspisRefine.Operations.row_eq]
  simp only [AspisRefine.Operations.row, LiteralTranscript.erase, eval, ha]
  exact plain_state H 0 _ z x hz hx

theorem payload_state (H : Bytes → State) (i : Nat) (P : LiteralTranscript.Prefix)
    (msg : LiteralTranscript.Message) (m : SelectedTranscriptParams.Message)
    (hi : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (erase : LiteralTranscript.erase msg = .payload m) (s x : State)
    (ha : H (RawTranscriptFrameBytes.absorb
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) i m.val) = s)
    (hx : H (bytes s ++ [2]) = x) :
    (eval H (LiteralByteSampler.samp i P msg).toProgram).2.2 = x := by
  rw [← AspisRefine.Operations.row_eq]
  cases i with
  | zero => contradiction
  | succ i =>
    simp only [AspisRefine.Operations.row, erase, ite_eq_right h26, ite_eq_right h31]
    exact plain_state H (i+1) _ s x ha hx

theorem reseed_state (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (msg : LiteralTranscript.Message) (m : SelectedTranscriptParams.Message)
    (erase : LiteralTranscript.erase msg = .payload m) (s x y : State)
    (ha : H (RawTranscriptFrameBytes.absorb
      (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) 26 m.val) = s)
    (hx : H (bytes s ++ [2]) = x)
    (hy : H (RawTranscriptFrameBytes.reseed P.statement.tag x) = y) :
    (eval H (LiteralByteSampler.samp 26 P msg).toProgram).2.2 = y := by
  rw [← AspisRefine.Operations.row_eq]
  simp only [AspisRefine.Operations.row, erase, ite_true, eval, ha,
    AspisV8R19.DuplexFrames.advance, hx, hy]

theorem operation_pair_step (H : Bytes → State)
    (out : List State → List State → LiteralTranscript.Challenge)
    (n : Nat) (s b x : State) (bs xs : List State)
    (sq : H (bytes s ++ [1]) = b) (adv : H (bytes s ++ [2]) = x) :
    (eval H (AspisRefine.Operations.pairs out (n+1) s bs xs)).2 =
      (eval H (AspisRefine.Operations.pairs out n x (bs++[b]) (xs++[x]))).2 := by
  simp only [AspisRefine.Operations.pairs, eval,
    AspisV8R19.DuplexFrames.squeeze, AspisV8R19.DuplexFrames.advance, sq, adv]

theorem operation_pair_trace (H : Bytes → State)
    (out : List State → List State → LiteralTranscript.Challenge)
    (n : Nat) (s b x : State) (bs xs : List State)
    (sq : H (bytes s ++ [1]) = b) (adv : H (bytes s ++ [2]) = x) :
    (eval H (AspisRefine.Operations.pairs out (n+1) s bs xs)).1 =
      (bytes s ++ [1],b)::(bytes s ++ [2],x)::
      (eval H (AspisRefine.Operations.pairs out n x (bs++[b]) (xs++[x]))).1 := by
  simp only [AspisRefine.Operations.pairs, eval,
    AspisV8R19.DuplexFrames.squeeze, AspisV8R19.DuplexFrames.advance, sq, adv]

theorem transcript_state_next (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (b : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    let pr := AspisR33.protocolR33 D E
    let P := AspisR33.transcriptR33 pr b H pub pf n
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (AspisR33.transcriptR33 pr b H pub pf (n+1))) =
      (eval H (pr.samp n P (pr.msg b pf n P)).toProgram).2.2 := by
  dsimp only
  rw [AspisR33.transcriptR33, LiteralTranscript.erasePrefix_ext, UnifiedSampler.stateOf_ext]

#print axioms plain_state
#print axioms initial_state
#print axioms payload_state
#print axioms reseed_state
#print axioms operation_pair_step
#print axioms operation_pair_trace
#print axioms transcript_state_next
end AspisRefine.PinnedCertificates
