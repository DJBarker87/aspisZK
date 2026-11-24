import AspisRRKS106Actual
import AspisR33WordRun

/-! The causal row's first frame is the decoder-view frame. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS108
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisR33

theorem actual_frame_eq_decoder_view (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (row : Nat) (hrow : row < 40) (frame : Bytes)
    (hf : firstCell (chainR33 (pr D) (eval H P).2.stored H
      (eval H P).2.statement (eval H P).2.proof row) = some frame) :
    RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) row = frame := by
  rw [WordRun.frameFromView_eq40 D P H row (by omega), AspisRec40.Frames.frame_eq]
  change (firstCell ((AspisRows40.Protocol.protocol D).chain H (eval H P).2.statement
    (effectiveProof D (eval H P).2.stored H (eval H P).2.statement (eval H P).2.proof) row)).getD [] = frame
  rw [← chain_effective, hf]
  rfl

#print axioms actual_frame_eq_decoder_view
end AspisRR.RoundKS108
end
