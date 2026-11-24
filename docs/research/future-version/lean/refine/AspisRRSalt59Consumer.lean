import AspisRRSalt58NodeCoverage
import AspisRRSalt57StageLeaf
import AspisRRSalt56StageMarker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt59
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

/-- A completed nodeC stage satisfies the whole-tree consumer when its
advertised root is the computed root and its initial cache agrees. -/
theorem stage_wellFormedTree (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (root_eq : value nodeC (stageLeaf D tape h m y c id root K) K n 0 = root) :
    RoundSalt55.WellFormedTree nodeC x start (stageRun D tape h m y c id root K n) := by
  let b := RoundSalt47.build nodeC (stageLeaf D tape h m y c id root K) K n 0 0
  have good := RoundSalt53.stage_marker_valid D tape h start m y c id root K n x agree
  dsimp only at good
  have br : b.root = root := good.2.1.trans root_eq
  have marker : (stageRun D tape h m y c id root K n).eventAt (cellCount n) =
      some (.treeBuilt id (famT (stageFamily y)) n b.event root) := by
    have hm := good.2.2.2.2
    change (stageRun D tape h m y c id root K n).eventAt (cellCount n) =
      some (.treeBuilt id (famT (stageFamily y)) n b.event b.root) at hm
    rw [br] at hm
    exact hm
  refine ⟨?_, ?_, ?_⟩
  · intro t l saved
    obtain ⟨v,p,flag,o,mem⟩ := saved
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    have member : (j,l) ∈ b.leaves :=
      RoundSalt57.stage_commit_in_build D tape h m y c id root K n j t l v p flag o hit
    have receipt := RoundSalt54.stage_leaf_receipt D tape h start m y c id root K n x agree j l member
    obtain ⟨li,lr,v',p',f',o',hit',_⟩ := receipt
    change (stageRun D tape h m y c id root K n).eventAt j = _ at hit
    have teq : t = famT (stageFamily y) := by rw [hit] at hit'; cases hit'; rfl
    subst t
    subst id
    subst root
    refine ⟨n,b,cellCount n,br,good.2.2.1,good.2.2.2.1,marker,?_⟩
    intro j q
    constructor
    · rintro ⟨v,p,f,o,hit,_⟩
      exact RoundSalt57.stage_commit_in_build D tape h m y c l.instanceId l.root K n j _ q v p f o hit
    · intro member
      obtain ⟨qi,_,v,p,f,o,hit,_⟩ := RoundSalt54.stage_leaf_receipt D tape h start m y c l.instanceId l.root K n x agree j q member
      exact ⟨v,p,f,o,hit,qi⟩
  · intro j id' t level index le re left right answer pole commit origin hit
    have mem := RoundSalt58.stage_node_in_build D tape h m y c id root K n j id' t level index le re left right answer pole commit origin hit
    obtain ⟨_,hi,ht⟩ := Round55.nodes_metadata b 0 id (famT (stageFamily y)) 0 _ mem
    change id' = id at hi
    change t = famT (stageFamily y) at ht
    subst id'
    subst t
    exact ⟨n,b,cellCount n,root,br,good.2.2.1,good.2.2.2.1,marker,mem⟩
  · intro done id' t n' event root' hit
    exact RoundSalt56.stage_all_markers_valid D tape h start m y c id root K n x agree root_eq done id' t n' event root' hit

#print axioms stage_wellFormedTree
end AspisRR.RoundSalt59
end
