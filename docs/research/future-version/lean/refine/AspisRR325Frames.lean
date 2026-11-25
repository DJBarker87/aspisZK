import AspisRR325Observable
import AspisRRKS22Clean

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round325
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisR33.Run AspisRR.Round320 AspisRR.Round322
attribute [local instance] Classical.propDecidable

/-- Erased proof data fixes executable frames, independently of node recovery. -/
theorem recordedWords_erasure (node : NodeAddress) (a b : RawCutProverCompiler.RunView)
    (same : R16CanonExtractor.Same a b) : recordedWords node a = recordedWords node b := by
  have states (H : Bytes → State) (n : Nat) :
      RawCommitmentFrameReplay.stateBefore H a.2.1.1 a.2.1.2 n =
        RawCommitmentFrameReplay.stateBefore H b.2.1.1 b.2.1.2 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [RawCommitmentFrameReplay.stateBefore]
      rw [ih,same.statement]
      exact Round34.raw_successor_erasure H _ _ n _ _ (same.erased n)
  have frames (n : Nat) : RawCommitmentFrameReplay.frameFromView a n =
      RawCommitmentFrameReplay.frameFromView b n := by
    unfold RawCommitmentFrameReplay.frameFromView RawCommitmentFrameReplay.frame
    rw [same.log,states,same.statement]
    exact Round34.raw_frameAt_erasure _ _ n _ _ (same.erased n)
  unfold recordedWords
  rw [frames 0,frames 2,frames 30,same.log]

theorem protocolWords_erasure (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (a b : RawCutProverCompiler.RunView) (same : R16CanonExtractor.Same a b) :
    RoundKS79.wordsFromRun (childrenNode node) D a =
      RoundKS79.wordsFromRun (childrenNode node) D b := by
  unfold RoundKS79.wordsFromRun RoundKS79.cutMap
  rw [RoundKSC2.frame_erased_congr D a b same 0,
    RoundKSC2.frame_erased_congr D a b same 2,
    RoundKSC2.frame_erased_congr D a b same 30,same.log]

/-- The selected decision derives the constructor schedule; no validity is assumed. -/
theorem accepted_canonical_valid (verifyNode : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D (RoundKS14.decision verifyNode) P)).2.2 = true) :
    RawCutWordsFromRunExecutableBin.ValidPrefix
      (view (eval H (HitMass.original D (RoundKS14.decision verifyNode) (canon P)))) := by
  have ac : (eval H (HitMass.original D (RoundKS14.decision verifyNode) (canon P))).2.2 = true := by
    rw [RoundKS19.original_canon]
    exact accepted
  obtain ⟨p,q,guard,_,_,_,_,_⟩ := RoundKS22.accepted_parts verifyNode D (canon P) H ac
  rw [reached_take33] at guard
  have shape := D0ScheduleAdmission.shape_of_schedule D H (input (canon P) H).statement
    (input (canon P) H).proof guard.2.1
  have idem : R16CanonReduction.proof (input (canon P) H).proof = (input (canon P) H).proof := by
    simp only [input,canon_eval,canonInput]
    funext i
    exact Checked.message_idem i _
  intro row bound
  have valid := R16CanonReduction.valid_of_shape _ shape row (by omega : row < 33)
  rw [idem] at valid
  simpa only [view,HitMass.original_eval,input] using valid

/-- Raw replay and protocol recovery agree on each actual accepted prefix, at the SAME node. -/
theorem recordedWords_accepted (node : NodeAddress) (verifyNode : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D (RoundKS14.decision verifyNode) P)).2.2 = true) :
    recordedWords node (view (eval H (HitMass.original D (RoundKS14.decision verifyNode) P))) =
      RoundKS79.wordsFromRun (childrenNode node) D
        (view (eval H (HitMass.original D (RoundKS14.decision verifyNode) P))) := by
  have same := RoundKS19.same_single_canon D (RoundKS14.decision verifyNode) P H
  rw [recordedWords_erasure node _ _ same,
    recordedWords_eq node D _ (accepted_canonical_valid verifyNode D P H accepted)]
  exact (protocolWords_erasure node D _ _ same).symm

#print axioms recordedWords_erasure
#print axioms protocolWords_erasure
#print axioms accepted_canonical_valid
#print axioms recordedWords_accepted
end AspisRR.Round325
end
