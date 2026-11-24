import AspisRRSalt58StageNode

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt58
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50

/-- Node receipts and node events coincide for the completed stage. -/
theorem stage_node_coverage (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (j : Nat) (id' : CommitmentId) (t : Tree) (level index : Nat) (left right : State) :
    (∃ le re answer p flag o, (stageRun D tape h m y c id root K n).eventAt j =
      some (.buildNode id' t level index le re left right answer p flag o)) ↔
    NodeReceipt.mk 0 j id' t level index left right ∈
      (RoundSalt47.build nodeC (stageLeaf D tape h m y c id root K)
        K n 0 0).nodes 0 id (famT (stageFamily y)) 0 := by
  constructor
  · rintro ⟨le,re,answer,p,flag,o,hit⟩
    exact stage_node_in_build D tape h m y c id root K n j id' t level index le re
      left right answer p flag o hit
  · intro mem
    have p := RoundSalt54.stage_node_event D tape h start m y c id root K n x agree
      (NodeReceipt.mk 0 j id' t level index left right) mem
    exact p.2

#print axioms stage_node_coverage
end AspisRR.RoundSalt58
end
