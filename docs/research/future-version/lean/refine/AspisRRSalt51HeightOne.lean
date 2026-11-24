import AspisRRSalt51Root

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt51
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

theorem stage_height_one_valid (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (x : Public) (agree : TableAgrees K start.table) :
    let leaf := stageLeaf D tape h m y c id root K
    valid nodeC x start (stageRun D tape h m y c id root K 1)
      id (famT (stageFamily y)) root 0 (RoundSalt47.build nodeC leaf K 1 0 0) := by
  have recvd (j : Nat) (a : Bytes) :
      receivedAt nodeC x start (stageRun D tape h m y c id root K 1) j a (K a) = K a :=
    received nodeC K x start _ agree
      (completed_stage_consistent D tape h m y c id root K 1 x) j a
  have metadata (i : Nat) := stage_leaf_metadata D tape h m y c id root K i
  simp only [RoundSalt47.build, cellCount, Nat.reduceMul, Nat.reduceAdd,
    valid, Round50.TreeBuild.event, Round50.TreeBuild.root, Nat.reduceLT, true_and]
  simp only [stageRun, SRun.eventAt, completed, events, value,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.reduceSub,
    Option.some.injEq, exists_eq_left, exists_const]
  simp only [← (metadata 0).2.2.2, ← (metadata 1).2.2.2] at recvd ⊢
  simp only [stageRun, completed, events, value, cellCount, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at recvd ⊢
  simp_all

#print axioms stage_height_one_valid
end AspisRR.RoundSalt51
end
