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

theorem pair_history_valid (x : Public) (h : History) (t : Tree) (l m : Leaf) (root : State)
    (leftRoot : l.root = root) (rightRoot : m.root = root)
    (sameId : m.instanceId = l.instanceId)
    (leftPosition : l.position = 0) (rightPosition : m.position = 1)
    (different : m.address ≠ l.address)
    (lc : (h.table l.address).getD l.label = l.label)
    (mc : (h.table m.address).getD m.label = m.label)
    (rc : (h.table (Fixed.nodeAddress l.label m.label)).getD root = root) :
    (pairBuild l m root).valid x h (pairRun t l m root)
      l.instanceId t root 0 := by
  have leftNode : Fixed.nodeAddress l.label m.label ≠ l.address := by
    intro eq
    have head := congrArg List.head? eq
    simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput] at head
  have rightNode : Fixed.nodeAddress l.label m.label ≠ m.address := by
    intro eq
    have head := congrArg List.head? eq
    simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput] at head
  refine ⟨by change 0 < 2; omega,by change 1 < 2; omega,?_,?_,?_⟩
  · refine ⟨root,false,false,(root,[]),rfl,?_⟩
    simp [receivedAt,pairRun,SEvent.erase,PVSim.Round23.step,readOne,eventReads,
      Provenance.empty,Repaired.frameAddress,Repaired.completeEntry,
      TreeBuild.root,Leaf.address] at leftNode rightNode ⊢
    simpa only [leftNode,rightNode,ite_false] using rc
  · exact ⟨rfl,leftRoot,leftPosition,l.label,false,false,(l.label,[]),rfl,lc⟩
  · refine ⟨sameId,rightRoot,rightPosition,m.label,false,false,(m.label,[]),rfl,?_⟩
    simp [receivedAt,pairRun,SEvent.erase,PVSim.Round23.step,readOne,eventReads,
      Provenance.empty,Repaired.frameAddress,Repaired.completeEntry,Leaf.address] at different ⊢
    simpa only [different,ite_false] using mc

theorem pair_history_wellformed (x : Public) (h : History) (t : Tree) (l m : Leaf) (root : State)
    (lr : l.root = root) (mr : m.root = root)
    (ids : m.instanceId = l.instanceId) (lp : l.position = 0) (mp : m.position = 1)
    (different : m.address ≠ l.address)
    (lc : (h.table l.address).getD l.label = l.label)
    (mc : (h.table m.address).getD m.label = m.label)
    (rc : (h.table (Fixed.nodeAddress l.label m.label)).getD root = root) :
    WellFormedTree x h (pairRun t l m root) := by
  have valid := pair_history_valid x h t l m root lr mr ids lp mp different lc mc rc
  have coverage : ∀ j q,
      (∃ v p c o, (pairRun t l m root).eventAt j = some (.commit t q v p c o) ∧
        q.instanceId = l.instanceId) ↔ (j,q) ∈ (pairBuild l m root).leaves := by
    intro j q
    cases j with
    | zero =>
      simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves,eq_comm]
      intro eq; subst q; rfl
    | succ j => cases j with
      | zero =>
        simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves,eq_comm]
        intro eq; subst q; exact ids.symm
      | succ j => cases j with
        | zero => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
        | succ j => cases j with
          | zero => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
          | succ j => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
  refine ⟨?_,?_,?_⟩
  · intro u q saved
    have eq : u = t ∧ (q = l ∨ q = m) := by
      obtain ⟨v,p,c,o,mem⟩ := saved
      simp only [pairRun,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq | eq | eq | eq <;> cases eq
      · exact ⟨rfl,Or.inl rfl⟩
      · exact ⟨rfl,Or.inr rfl⟩
    obtain ⟨eu,eq⟩ := eq
    subst u
    rcases eq with eq | eq
    · subst q
      refine ⟨1,pairBuild l m root,3,lr.symm,?_,by change 2 < 3; omega,?_,?_⟩
      · simpa only [lr] using valid
      · simpa only [lr,pairBuild,TreeBuild.event] using (show (pairRun t l m root).eventAt 3 =
          some (.treeBuilt l.instanceId t 1 2 root) from rfl)
      · exact coverage
    · subst q
      refine ⟨1,pairBuild l m root,3,mr.symm,?_,by change 2 < 3; omega,?_,?_⟩
      · simpa only [mr,ids] using valid
      · simpa only [mr,ids,pairBuild,TreeBuild.event] using (show (pairRun t l m root).eventAt 3 =
          some (.treeBuilt l.instanceId t 1 2 root) from rfl)
      · simpa only [ids] using coverage
  · intro j id u level index le re a b answer pole commit origin hit
    cases j with
    | zero => simp [pairRun,SRun.eventAt] at hit
    | succ j => cases j with
      | zero => simp [pairRun,SRun.eventAt] at hit
      | succ j => cases j with
        | zero =>
          have eq : l.instanceId = id ∧ t = u ∧ 0 = level ∧ 0 = index ∧
              0 = le ∧ 1 = re ∧ l.label = a ∧ m.label = b ∧ root = answer ∧
              false = pole ∧ false = commit ∧ (root,[]) = origin := by
            simpa [pairRun,SRun.eventAt] using hit
          rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
          exact ⟨1,pairBuild l m root,3,root,rfl,valid,by change 2 < 3; omega,
            rfl,by simp [pairBuild,TreeBuild.nodes,TreeBuild.root]⟩
        | succ j => cases j with
          | zero => simp [pairRun,SRun.eventAt] at hit
          | succ j => simp [pairRun,SRun.eventAt] at hit
  · intro done id u n e value hit
    cases done with
    | zero => simp [pairRun,SRun.eventAt] at hit
    | succ done => cases done with
      | zero => simp [pairRun,SRun.eventAt] at hit
      | succ done => cases done with
        | zero => simp [pairRun,SRun.eventAt] at hit
        | succ done => cases done with
          | zero =>
            have eq : l.instanceId = id ∧ t = u ∧ 1 = n ∧ 2 = e ∧ root = value := by
              simpa [pairRun,SRun.eventAt] using hit
            rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
            exact ⟨pairBuild l m root,rfl,rfl,valid,by omega⟩
          | succ done => simp [pairRun,SRun.eventAt] at hit


 theorem complete_cached (h : History) (H : Bytes → State) (a : Bytes) :
    (h.table a).getD (complete h.table H a) = complete h.table H a := by
  cases hit : h.table a <;> simp [complete,hit]

#print axioms pair_history_valid
#print axioms pair_history_wellformed
#print axioms complete_cached
end AspisRR.Round87
end
