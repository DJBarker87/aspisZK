import AspisRRSalt39StageLeaf
import AspisRR89TreeValidity

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt40
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt39

/-- A stage leaf receives its recorded label when the initial table and all
    structured reads agree with the same complete oracle. No freshness or
    distinct-address condition is needed. -/
theorem stage_received_of_agreement (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (x : Public) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1)
    (j i : Nat) :
    let l := stageLeaf D tape h m y c id root K i
    Round50.receivedAt x h r j l.address (K l.address) = l.label := by
  dsimp only
  rw [(stage_leaf_metadata D tape h m y c id root K i).2.2.2]
  exact Round89.raw_received K x h r agree consistent j _

#print axioms stage_received_of_agreement
end AspisRR.RoundSalt40
end
