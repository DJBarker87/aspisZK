import AspisRRSalt76Placement
import AspisRRSalt74Shift
import AspisRRSalt53Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt76
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

-- The declaration elaborates nested campaign and indexed-tree expressions.
set_option maxRecDepth 4096 in
theorem visit_stage_valid {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (mem : completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape v.history m y c id root K) K 18 ∈
        stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩) :
    ∃ before after,
      v.call.privateRun.events = before ++
        (completed nodeC (famT (stageFamily y)) id
          (stageLeaf D tape v.history m y c id root K) K 18).map
            (shiftEvent before.length) ++ after ∧
      valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0
        (RoundSalt47.build nodeC (stageLeaf D tape v.history m y c id root K) K 18 0 before.length) := by
  obtain ⟨before, after, shape⟩ := visit_stage_placement D tape C dec K v hv _ mem
  refine ⟨before, after, shape, ?_⟩
  apply RoundSalt74.embedded_shifted_valid nodeC (famT (stageFamily y)) id root
    (stageLeaf D tape v.history m y c id root K) K v.publicInput v.history v.call.privateRun
  · exact stage_leaf_metadata D tape v.history m y c id root K
  · exact RoundSalt75.visit_received D tape C dec K v hv
  · exact shape

#print axioms visit_stage_valid
end AspisRR.RoundSalt76
end
