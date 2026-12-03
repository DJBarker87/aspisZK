import AspisRR323Build

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round323
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321 AspisRR.Round322
attribute [local instance] Classical.propDecidable


open Round50 (TreeBuild RecordedInputs)
open Round51 (position)
open AspisRefine.HonestMerkleTree (appendPath)


/-- Every node receipt lies strictly below its build height. -/
theorem nodes_level {n : Nat} (b : TreeBuild n) (k : Nat) (id : CommitmentId)
    (t : Tree) (i : Nat) (q : NodeReceipt) (member : q ∈ b.nodes k id t i) : q.level < n := by
  induction b generalizing i with
  | leaf => cases member
  | node j a b v ia ib =>
    rcases List.mem_cons.mp member with eq | mem
    · subst q; exact Nat.lt_succ_self _
    · rcases List.mem_append.mp mem with mem | mem
      · exact (ia (2*i) mem).trans (Nat.lt_succ_self _)
      · exact (ib (2*i+1) mem).trans (Nat.lt_succ_self _)

/-- A receipt at the full height is the build's root receipt. -/
theorem nodes_top (node : NodeAddress) (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round321.sharedLog node x h r, q.2 = H q.1)
    {n : Nat} (b : TreeBuild n) (k : Nat) (id : CommitmentId) (t : Tree) (root : State)
    (i : Nat) (valid : b.validAt node x h r id t root i) (q : NodeReceipt)
    (member : q ∈ b.nodes k id t i) (height : q.level+1 = n) :
    b.root = H (nodeAddress node q) ∧ q.index = i := by
  cases b with
  | leaf => cases member
  | @node n j a b value =>
    rcases List.mem_cons.mp member with eq | mem
    · subst q
      obtain ⟨v,p,c,o,hit,received⟩ := valid.2.2.1
      have logged := Round321.node_logged node x h r j id t n i a.event b.event
        a.root b.root v p c o hit
      rw [received] at logged
      exact ⟨consistent _ logged,rfl⟩
    · rcases List.mem_append.mp mem with mem | mem
      · have bound := nodes_level a k id t (2*i) q mem; omega
      · have bound := nodes_level b k id t (2*i+1) q mem; omega

/-- A checked path to a received node value forces the receipt's child height. -/
theorem node_checked_height (node : NodeAddress)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {O : Type} (iv : State) (Q : Nat) (H : Bytes → State) (view : View Bytes State O)
    (consistent : ∀ q ∈ view.1, q.2 = H q.1)
    (budget : firstReads emptyTable view.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q view)
    (x : Public) (h : History) (r : SRun)
    (included : ∀ q ∈ Round321.sharedLog node x h r, q ∈ view.1)
    {n : Nat} (b : TreeBuild n) (k : Nat) (id : CommitmentId) (t : Tree) (root : State)
    (i : Nat) (valid : b.validAt node x h r id t root i)
    (q : NodeReceipt) (member : q ∈ b.nodes k id t i)
    (tag : Fin 256) (packed salt : Bytes) {ss : List (Fin 2)} (p : Path ss)
    (recorded : RecordedInputs H view.1 (fullTrace node H p (BinMerkle32Leaf.leafInput tag packed salt)))
    (same : RoundKS28.fold (childrenNode node) p (H (BinMerkle32Leaf.leafInput tag packed salt)) H =
      H (nodeAddress node q)) : q.level+1 = ss.length := by
  induction b generalizing i with
  | leaf => cases member
  | @node n j a b value ia ib =>
    rcases List.mem_cons.mp member with eq | mem
    · subst q
      obtain ⟨v,po,c,o,hit,received⟩ := valid.2.2.1
      have logged := included _ (Round321.node_logged node x h r j id t n i a.event b.event
        a.root b.root v po c o hit)
      rw [received] at logged
      have valueEq : value = H (node a.root b.root) := consistent _ logged
      have foldEq : RoundKS28.fold (childrenNode node) p
          (H (BinMerkle32Leaf.leafInput tag packed salt)) H = (TreeBuild.node j a b value).root :=
        same.trans valueEq.symm
      rcases build_leaf_alignment node head injective iv Q H view consistent budget x h r included
        id t root (TreeBuild.node j a b value) i valid tag packed salt p recorded foldEq with good | bad
      · exact good.1
      · exact False.elim (clean bad)
    · rcases List.mem_append.mp mem with mem | mem
      · exact ia (2*i) valid.2.2.2.1 mem
      · exact ib (2*i+1) valid.2.2.2.2 mem

#print axioms nodes_level
#print axioms nodes_top
#print axioms node_checked_height
end AspisRR.Round323
end
