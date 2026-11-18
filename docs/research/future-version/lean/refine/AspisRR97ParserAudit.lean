import AspisRR97RootCutAttachment
import AspisRR97PaidTransport

/-! Literal parser-domain audit. These are byte-shape results, not an
accepted-context counterexample or a change to any security event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round97
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired

/-- Absorb marker zero cannot match byte 32 of the public-init domain. -/
theorem absorb_not_initial (s : State) (row : Nat) (payload : Bytes) :
    (RawTranscriptFrameBytes.absorb s row payload).take 38 ≠
      RawTranscriptFrameBytes.semanticDomain := by
  intro eq
  have marker := congrArg (fun a : Bytes => a[32]?) eq
  simp [RawTranscriptFrameBytes.absorb,RawTranscriptFrameBytes.semanticDomain,
    bytes_length,List.getElem?_append,List.getElem?_take] at marker

/-- Q22 squeeze addresses contain the duplex state, not a literal root frame.
A producing-chain decoder is necessary to apply a root-bearing-cut theorem. -/
theorem squeeze_not_root_frame (s : State) :
    Round96.inputRoot (Fixed.challengeInput s) = none := by
  have domain : (Fixed.challengeInput s).take 38 ≠ RawTranscriptFrameBytes.semanticDomain := by
    intro eq
    have marker := congrArg (fun a : Bytes => a[32]?) eq
    simp [Fixed.challengeInput,RawTranscriptFrameBytes.semanticDomain,
      bytes_length,List.getElem?_append,List.getElem?_take] at marker
  rw [Round96.inputRoot,if_neg domain]
  simp [Fixed.challengeInput,bytes_length]

/-- The retained parser does not recognize the actual row-30 folded-root
frame, independently of its state, root or remaining payload bytes. -/
theorem row30_not_root_frame (s : State) (payload : Bytes) :
    Round96.inputRoot (RawTranscriptFrameBytes.absorb s 30 payload) = none := by
  rw [Round96.inputRoot,if_neg (absorb_not_initial s 30 payload)]
  simp [RawTranscriptFrameBytes.absorb,RawTranscriptFrameBytes.label,
    bytes_length,List.drop_append]

/-- The SAME row-30 frame does expose its root to the existing collision
parser. No new target is needed to repair the attachment. -/
theorem row30_existing_target (s root : State) (rest : Bytes) :
    BinRawByteCollisionTargets.pred 3
      (RawTranscriptFrameBytes.absorb s 30
        (RawTranscriptFrameBytes.lengthBytes 256 ++ bytes root ++ rest)) = some root := by
  rw [BinRawByteCollisionTargets.pred_middle]
  have width : (bytes s ++ [0,RawTranscriptFrameBytes.label 30] ++
      RawTranscriptFrameBytes.lengthBytes 256).length = 38 := by
    have lb : (RawTranscriptFrameBytes.lengthBytes 256).length = 4 := List.length_ofFn _
    simp only [List.length_append,List.length_cons,List.length_nil,bytes_length,lb]
  simpa only [RawTranscriptFrameBytes.absorb,List.append_assoc] using
    BinRawByteCollisionTargets.fixed_frame 38
      (bytes s ++ [0,RawTranscriptFrameBytes.label 30] ++ RawTranscriptFrameBytes.lengthBytes 256)
      root rest width


/-- Current imported model definitions: the folded commitment is at offset
7751, in row 30; row 28 is the separate offset-7495 message. -/
theorem folded_root_definition (p : OraclePortCompactDraft.Parsed) :
    OraclePortBatchDraft.committedRoot p 2 =
      (SemanticRecordCodec.decodeState (OraclePortCompactDraft.slice p.wire 7751 32)).getD
        (fun _ => 0) ∧
    OraclePortCompactDraft.rowBytes p 30 =
      OraclePortCompactDraft.framed (OraclePortCompactDraft.slice p.wire 7751 256) ∧
    OraclePortCompactDraft.rowBytes p 28 =
      OraclePortCompactDraft.framed (OraclePortCompactDraft.slice p.wire 7495 32) := by
  exact ⟨rfl,rfl,rfl⟩

#print axioms folded_root_definition

#print axioms absorb_not_initial
#print axioms squeeze_not_root_frame
#print axioms row30_not_root_frame
#print axioms row30_existing_target
end AspisRR.Round97
end
