import AspisRR334Receipts
import AspisRRKS60Order

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round334
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98

open Round50 (TreeBuild)

/-- The owning root input interpreted with the selected node grammar. -/
def treeAddress (node : NodeAddress) : {n : Nat} → TreeBuild n → Bytes
  | _, .leaf _ l => l.address
  | _, .node _ a b _ => node a.root b.root

/-- Every valid subtree root has its received answer in the containing log. -/
theorem tree_recorded (node : NodeAddress) (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (log : List (Bytes × State)) (consistent : ∀ av ∈ log, av.2 = H av.1)
    (included : ∀ av ∈ Round321.sharedLog node x h r, av ∈ log)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n)
    (i : Nat) (valid : b.validAt node x h r id t root i) :
    (treeAddress node b,b.root) ∈ log ∧ H (treeAddress node b) = b.root := by
  have logged : (treeAddress node b,b.root) ∈ log := by
    cases b with
    | leaf j l =>
      obtain ⟨_,_,_,v,p,c,o,atEvent,received⟩ := valid
      have localRead := Round321.commit_logged node x h r j t l v p c o atEvent
      rw [received] at localRead
      exact included _ localRead
    | @node n j a b value =>
      obtain ⟨v,p,c,o,atEvent,received⟩ := valid.2.2.1
      have localRead := Round321.node_logged node x h r j id t n i a.event b.event a.root b.root v p c o atEvent
      rw [received] at localRead
      exact included _ localRead
  exact ⟨logged,(consistent _ logged).symm⟩

/-- Both left and right inputs precede their parent outside the already
charged nodeC target event. The retained collision complement is separate. -/
theorem item29_children_before (iv : State) (Q : Nat) (H : Bytes → State)
    (log : List (Bytes × State)) (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable log)
    (l r : State) (a b : Bytes) (ra : Read log a) (rb : Read log b)
    (parent : Read log (item29Node l r)) (left : H a = l) (right : H b = r) :
    Before log a (item29Node l r) ∧ Before log b (item29Node l r) := by
  exact ⟨RoundKS60.child_before_nodeC iv H log Q consistent budget noTarget l r 0 a ra parent left,
    RoundKS60.child_before_nodeC iv H log Q consistent budget noTarget l r 1 b rb parent right⟩

/-- Symbolic descent preserves strict first-read order on both edge directions. -/
theorem item29_leaf_before_root (iv : State) (Q : Nat) (H : Bytes → State)
    (log : List (Bytes × State)) (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable log)
    (x : Public) (h : History) (r : SRun)
    (included : ∀ av ∈ Round321.sharedLog item29Node x h r, av ∈ log)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i j : Nat) (l : Leaf)
    (valid : b.validAt item29Node x h r id t root i) (member : (j,l) ∈ b.leaves) :
    l.address = treeAddress item29Node b ∨ Before log l.address (treeAddress item29Node b) := by
  induction b generalizing i with
  | leaf k q =>
    have eq := List.mem_singleton.mp member
    exact Or.inl (congrArg Leaf.address (congrArg Prod.snd eq))
  | @node n k a b value ia ib =>
    have ar := tree_recorded item29Node H x h r log consistent included id t root a (2*i) valid.2.2.2.1
    have br := tree_recorded item29Node H x h r log consistent included id t root b (2*i+1) valid.2.2.2.2
    have pr := tree_recorded item29Node H x h r log consistent included id t root (.node k a b value) i valid
    have edges := item29_children_before iv Q H log consistent budget noTarget a.root b.root
      (treeAddress item29Node a) (treeAddress item29Node b)
      (List.mem_map.mpr ⟨_,ar.1,rfl⟩) (List.mem_map.mpr ⟨_,br.1,rfl⟩)
      (List.mem_map.mpr ⟨_,pr.1,rfl⟩) ar.2 br.2
    rcases List.mem_append.mp member with ma | mb
    · rcases ia (2*i) valid.2.2.2.1 ma with eq | before
      · exact Or.inr (by rw [eq]; exact edges.1)
      · exact Or.inr (before_trans log before edges.1)
    · rcases ib (2*i+1) valid.2.2.2.2 mb with eq | before
      · exact Or.inr (by rw [eq]; exact edges.2)
      · exact Or.inr (before_trans log before edges.2)

/-- Cached root producers route every authenticated leaf into the same strict
prefix. Both existing events are excluded; no new exceptional term is used. -/
theorem cached_tree_prefix (iv : State) (Q : Nat) (H : Bytes → State)
    (log before tail : List (Bytes × State)) (whole : log = before ++ tail)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (noTarget : ¬ hitsBad (AllAddressCollision.bad iv RoundKS60.nodeCTarget Q) emptyTable log)
    (x : Public) (h : History) (r : SRun)
    (included : ∀ av ∈ Round321.sharedLog item29Node x h r, av ∈ log)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (valid : b.validAt item29Node x h r id t root 0)
    (producer : Bytes) (cached : (producer,b.root) ∈ before) :
    ∀ j l, (j,l) ∈ b.leaves →
      firstIdx l.address log < before.length ∧ (l.address,l.label) ∈ before := by
  have rootRead := tree_recorded item29Node H x h r log consistent included id t root b 0 valid
  have cacheRead : (producer,b.root) ∈ log := by rw [whole]; exact List.mem_append_left _ cached
  have same : treeAddress item29Node b = producer :=
    (Round50.recorded_equal_or_collision iv Q H (log,()) consistent budget _ _
      (by simpa only [rootRead.2] using rootRead.1)
      (by simpa only [← consistent _ cacheRead] using cacheRead)
      (rootRead.2.trans (consistent _ cacheRead))).resolve_right noCollision
  obtain ⟨idx,atRead⟩ := List.mem_iff_getElem?.mp cached
  have bound := (List.getElem?_eq_some_iff.mp atRead).1
  have top : firstIdx (treeAddress item29Node b) log < before.length := by
    rw [same]
    exact lt_of_le_of_lt (Round95.firstIdx_le_at log producer b.root idx
      (by rw [whole,List.getElem?_append_left bound]; exact atRead)) bound
  intro j l member
  have order := item29_leaf_before_root iv Q H log consistent budget noTarget x h r included
    id t root b 0 j l valid member
  have earlier : firstIdx l.address log < before.length := by
    rcases order with eq | before
    · rw [eq]; exact top
    · exact lt_trans before.2 top
  obtain ⟨_,_,v,p,c,o,atEvent,received⟩ := Round321.covered_leaf_receipt item29Node x h r
    id t root b 0 j l valid member
  have leafRead := included _ (Round321.commit_logged item29Node x h r j t l v p c o atEvent)
  rw [received] at leafRead
  obtain ⟨answer,first⟩ := Round95.firstIdx_read log l.address (List.mem_map.mpr ⟨_,leafRead,rfl⟩)
  have label : answer = l.label :=
    (consistent _ (List.mem_of_getElem? first)).trans (consistent _ leafRead).symm
  have lookup := congrArg (fun xs : List (Bytes × State) => xs[firstIdx l.address log]?) whole
  rw [List.getElem?_append_left earlier] at lookup
  have localRead := lookup.symm.trans first
  exact ⟨earlier,by simpa only [label] using List.mem_of_getElem? localRead⟩

#print axioms tree_recorded
#print axioms item29_children_before
#print axioms item29_leaf_before_root
#print axioms cached_tree_prefix
end AspisRR.Round334
end
