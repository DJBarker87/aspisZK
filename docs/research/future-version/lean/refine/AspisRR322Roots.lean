import AspisRR322Provider

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round322
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round320 AspisRR.Round321
open Round50 (TreeBuild)
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Commit validity uses the same parameterised replay as the call. -/
def WellFormedCommit (node : NodeAddress) (x : Public) (h : History) (r : SRun) : Prop :=
  ∀ before after t l v p c o,
    r.events = before ++ .commit t l v p c o :: after →
    l.label = (((before.flatMap SEvent.erase).foldl (Round320.eventStep node x)
      ⟨h.table,[],[],[],false⟩).table l.address).getD v

/-- A completion and its owning received read, at the same node function. -/
def RootRead (node : NodeAddress) (x : Public) (h : History) (r : SRun) (root : State) : Prop :=
  ∃ done id t height rootEvent,
    r.eventAt done = some (.treeBuilt id t height rootEvent root) ∧
    ((height = 0 ∧ ∃ l v p c o,
        r.eventAt rootEvent = some (.commit t l v p c o) ∧
        l.instanceId = id ∧ l.position = 0 ∧ l.root = root ∧
        receivedAt node x h r rootEvent l.address v = root) ∨
      (∃ level le re a b v p c o, height = level+1 ∧
        r.eventAt rootEvent = some (.buildNode id t level 0 le re a b v p c o) ∧
        receivedAt node x h r rootEvent (node a b) v = root))

def CompletedRootsBody (node : NodeAddress) (x : Public) (h : History) (r : SRun) : Prop :=
  ∀ root, Round54.BuiltRoot r root → RootRead node x h r root

theorem tree_implies_commit (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (good : Round321.WellFormedTree node x h r) : WellFormedCommit node x h r := by
  intro before after t l v p c o split
  have atEvent : r.eventAt before.length = some (.commit t l v p c o) := by
    simp [SRun.eventAt,split]
  have saved : Round49.Saved r t l := ⟨v,p,c,o,by simp [split]⟩
  obtain ⟨n,b,done,root,valid,prior,marker,coverage⟩ := good.1 t l saved
  have mem := (coverage before.length l).mp ⟨v,p,c,o,atEvent,rfl⟩
  obtain ⟨_,_,vv,pp,cc,oo,hit,received⟩ :=
    Round321.covered_leaf_receipt node x h r l.instanceId t l.root b 0 before.length l valid mem
  have eq := Option.some.inj (atEvent.symm.trans hit)
  cases eq
  have take : r.events.take before.length = before := by simp [split]
  simpa only [Round321.receivedAt,take] using received.symm

/-- No root coverage premise: full tree validity supplies the owning root read. -/
theorem built_root_read (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (root : State) (good : Round321.WellFormedTree node x h r)
    (built : Round54.BuiltRoot r root) : RootRead node x h r root := by
  obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  obtain ⟨b,eventEq,rootEq,valid,prior⟩ := good.2.2 done id t height rootEvent root marker
  refine ⟨done,id,t,height,rootEvent,marker,?_⟩
  cases b with
  | leaf j l =>
    left
    change j = rootEvent at eventEq
    change l.label = root at rootEq
    subst j
    obtain ⟨instanceEq,rootField,pos,v,p,c,o,atEvent,received⟩ := valid
    exact ⟨rfl,l,v,p,c,o,atEvent,instanceEq,pos,rootField,received.trans rootEq⟩
  | @node level j a b value =>
    right
    change j = rootEvent at eventEq
    change value = root at rootEq
    subst j
    obtain ⟨v,p,c,o,atEvent,received⟩ := valid.2.2.1
    exact ⟨level,a.event,b.event,a.root,b.root,v,p,c,o,rfl,atEvent,received.trans rootEq⟩

theorem wellformed_completed (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (good : Round321.WellFormedTree node x h r) : CompletedRootsBody node x h r :=
  fun root built => built_root_read node x h r root good built

theorem root_read_logged (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (root : State) (reader : RootRead node x h r root) :
    ∃ address, (address,root) ∈ Round321.sharedLog node x h r := by
  obtain ⟨done,id,t,height,rootEvent,marker,leaf | internal⟩ := reader
  · obtain ⟨_,l,v,p,c,o,atEvent,_,_,_,received⟩ := leaf
    refine ⟨l.address,?_⟩
    simpa only [received] using Round321.commit_logged node x h r rootEvent t l v p c o atEvent
  · obtain ⟨level,le,re,a,b,v,p,c,o,_,atEvent,received⟩ := internal
    refine ⟨node a b,?_⟩
    simpa only [received] using Round321.node_logged node x h r rootEvent id t level 0 le re a b v p c o atEvent

/-- Result publication does not alter event receipts or their tree equations. -/
theorem valid_result (node : NodeAddress) (x : Public) (h : History) (r : SRun) (result : Reply)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n) (i : Nat) :
    b.validAt node x h {r with result := result} id t root i ↔ b.validAt node x h r id t root i := by
  induction b generalizing i with
  | leaf j l => rfl
  | node j a b value ia ib =>
    simp only [TreeBuild.validAt,treeValid] at ia ib ⊢
    simp only [ia,ib]
    rfl

theorem wellformed_result (node : NodeAddress) (x : Public) (h : History) (r : SRun) (result : Reply) :
    Round321.WellFormedTree node x h {r with result := result} ↔
      Round321.WellFormedTree node x h r := by
  unfold Round321.WellFormedTree
  simp only [valid_result]
  rfl

/-- The completed-root provider at an actual genNK visit. -/
theorem genNK_visit_completed_roots (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : Round226.CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (v : Invocation SRun)
    (member : v ∈ (run H (genNK node tape C D d)).2.2.2) :
    CompletedRootsBody node v.publicInput v.history v.call.privateRun := by
  obtain ⟨seed,code⟩ := genNK_visit_code node tape C D d H v member
  rw [code]
  simp only [callCodeN,publishedCode,published_eval,Round163Core.publish]
  apply wellformed_completed
  apply (wellformed_result node _ _ _ _).mpr
  by_cases pub : Round84.SourcePublic v.publicInput
  · simp only [codeAt,jointCode,if_pos pub,joint_eval]
    have wf := joint_wellformed node (Round196.saltsN tape v.history)
      (Round196.baseN v.history.replies.length) 18 v.publicInput v.history H
    rw [complete_agrees H v.history.table (genNK_visit_agree node tape C D d H v member)] at wf
    exact wf
  · simp only [codeAt,jointCode,if_neg pub,eval,Round320.replay]
    refine ⟨?_,?_,?_⟩ <;> intro <;> simp [Round49.Saved,SRun.eventAt] at *

#print axioms tree_implies_commit
#print axioms built_root_read
#print axioms wellformed_completed
#print axioms root_read_logged
#print axioms valid_result
#print axioms wellformed_result
#print axioms genNK_visit_completed_roots
end AspisRR.Round322
end
