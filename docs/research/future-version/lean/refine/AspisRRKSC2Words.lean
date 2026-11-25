import AspisRRKSC2Statement
import AspisRRKS19Canon
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
attribute [local instance] Classical.propDecidable

theorem frame_erased_congr (D : LiteralByteProtocol.Decoder)
    (a b : RawCutProverCompiler.RunView) (same : R16CanonExtractor.Same a b) (row : Nat) :
    RawCutWordsFromView.frameFromView D a row = RawCutWordsFromView.frameFromView D b row := by
  unfold RawCutWordsFromView.frameFromView RawCutWordsFromView.frame
  rw [same.log, same.statement]
  unfold Protocol.chain
  change (firstCell (LiteralByteSampler.samp row _ _)).getD [] =
    (firstCell (LiteralByteSampler.samp row _ _)).getD []
  unfold LiteralByteSampler.samp LiteralTranscript.samp
  rw [R16DecisionErasure.erased_transcript_eq D _ _ b.2.1.2 a.2.1.2 same.erased row]
  have msg (pf : LiteralProtocol.Proof) : (LiteralByteProtocol.protocol D).msg pf row = pf row := rfl
  simp only [msg, same.erased row]

theorem words_erased_congr (D : LiteralByteProtocol.Decoder)
    (a b : RawCutProverCompiler.RunView) (same : R16CanonExtractor.Same a b) :
    AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D a =
      AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D b := by
  unfold AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS79.cutMap
  rw [frame_erased_congr D a b same 0, frame_erased_congr D a b same 2,
    frame_erased_congr D a b same 30, same.log]

def nodeFailure (D : LiteralByteProtocol.Decoder) (r : RunView) : ℚ :=
  AspisRR.RoundKS83.failureObservable r.2.1.statement
    (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view r)) r.2.2

theorem nodeFailure_canon (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    nodeFailure D (eval H (HitMass.original D d (canon P))) =
      nodeFailure D (eval H (HitMass.original D d P)) := by
  have same := AspisRR.RoundKS19.same_single_canon D d P H
  have words := words_erased_congr D _ _ same
  unfold nodeFailure
  rw [← words, AspisRR.RoundKS19.original_canon]
  rfl

#print axioms frame_erased_congr
#print axioms words_erased_congr
#print axioms nodeFailure_canon
end AspisRR.RoundKSC2
end
