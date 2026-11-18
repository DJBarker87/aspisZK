import AspisRR86CompletedRoots
import AspisRR77ChainedGuard

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round87
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round85 Round86
attribute [local instance] Classical.propDecidable

/-- The public-input quantifier of the classifier is unrestricted, whereas
its initialization constructor explicitly requires SourcePublic. -/
theorem start_classification_requires_public (x : Public) (root v : State)
    (h : History) (call : JointCall SRun) (log : List (Bytes × State)) (i : Nat)
    (classified : ∃ k, ReadOfKind x h call log i
      (Fixed.semanticStartAddress x root) v k) : SourcePublic x := by
  obtain ⟨k,frame,_⟩ := classified
  have sig : Signature .initial (Fixed.semanticStartAddress x root) := by
    simp [Signature,octet,Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
      RawTranscriptFrameBytes.semanticDomain,RawTranscriptFrameBytes.lengthBytes,bytes_length]
  have eq := signatures_separate k .initial _ (frame_signature frame) sig
  subst k
  cases frame with
  | initial r pub => exact pub

#print axioms start_classification_requires_public
end AspisRR.Round87
end
