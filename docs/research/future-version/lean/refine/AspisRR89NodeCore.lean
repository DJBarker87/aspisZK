import AspisRR89SourceHeights
import AspisRR55AcceptedAlignment

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round89
open FS FS2 AspisV8PairedCommitment AspisR1 BinMerkle32Path
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.UniformStateFirstHit
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round51 Round55 Round84
attribute [local instance] Classical.propDecidable

/-- Extract the subtree of a node receipt. Its height is the CHILD level+1;
if it has the full height, its answer is the full root. -/
theorem node_subtree (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ av ∈ Round49.sharedLog x h r, av.2 = H av.1)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : TreeBuild n)
    (i : Nat) (valid : b.valid x h r id t root i) (q : NodeReceipt)
    (member : q ∈ b.nodes 0 id t i) :
    q.level+1 ≤ n ∧ ∃ sub : TreeBuild (q.level+1),
      sub.valid x h r id t root q.index ∧ sub.root = H (q.address x) ∧
      (q.level+1 = n → b.root = H (q.address x)) := by
  induction b generalizing i with
  | leaf j l => cases member
  | @node n j a b value ia ib =>
    rcases List.mem_cons.mp member with eq | mem
    · subst q
      obtain ⟨v,p,c,o,hit,recv⟩ := valid.2.2.1
      have logged := node_logged x h r j id t n i a.event b.event a.root b.root v p c o hit
      rw [recv] at logged
      have answer : value = H (Fixed.nodeAddress a.root b.root) := consistent _ logged
      exact ⟨by simp,TreeBuild.node j a b value,valid,answer,fun _ => answer⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨bound,sub,sv,sr,_⟩ := ia (2*i) valid.2.2.2.1 mem
        exact ⟨by omega,sub,sv,sr,fun eq => by omega⟩
      · obtain ⟨bound,sub,sv,sr,_⟩ := ib (2*i+1) valid.2.2.2.2 mem
        exact ⟨by omega,sub,sv,sr,fun eq => by omega⟩

/-- A recorded 18-level accepted path ending at an honest node's received
answer forces that node to be the full height18 root, or gives existing Coll.
No leaf duplication or Outside2 alternative is necessary: all kinds are18. -/
theorem node_answer_completed {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (view : View Bytes State O)
    (consistent : ∀ av ∈ view.1, av.2 = H av.1)
    (budget : firstReads emptyTable view.1 ≤ Q)
    (x : Public) (h : History) (r : SRun)
    (included : (Round49.sharedLog x h r).Sublist view.1)
    (good : WellFormedTree x h r) (heights : SourceHeights r)
    (j : Nat) (id : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right fallback : State) (pole commit : Bool) (origin : State × List Bytes)
    (hit : r.eventAt j = some (.buildNode id t level index le re left right fallback pole commit origin))
    (tag : Fin 256) (packed salt : Bytes) (ss : List (Fin 2)) (length : ss.length = 18)
    (path : Path ss)
    (recorded : RecordedInputs H view.1
      (BinMerkle32Leaf.fullTrace H path (BinMerkle32Leaf.leafInput tag packed salt)))
    (same : foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) =
      receivedAt x h r j (Fixed.nodeAddress left right) fallback) :
    Round54.BuiltRoot r (foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt))) ∨
      BinCombinedMerkleCollision.Coll iv Q view := by
  obtain ⟨n,b,done,root,br,valid,prior,marker,member⟩ :=
    good.2.1 j id t level index le re left right fallback pole commit origin hit
  have n18 := (heights done id t n b.event root marker).trans (height_eq t)
  let q : NodeReceipt := ⟨0,j,id,t,level,index,left,right⟩
  have localCons : ∀ av ∈ Round49.sharedLog x h r, av.2 = H av.1 :=
    fun av mem => consistent av (included.subset mem)
  obtain ⟨bound,sub,sv,sr,top⟩ := node_subtree H x h r localCons id t root b 0 valid q member
  have recv : receivedAt x h r j (Fixed.nodeAddress left right) fallback = H (q.address x) :=
    localCons _ (node_logged x h r j id t level index le re left right fallback pole commit origin hit)
  have aligned := build_alignment iv Q H view consistent budget x h r included id t root
    sub q.index sv tag packed salt path recorded (same.trans (recv.trans sr.symm))
  rcases aligned with route | coll
  · have subHeight := (route_positions x h r 0 id t root sub q.index route sv).1
    have eq : q.level+1 = n := subHeight.trans (length.trans n18.symm)
    have rootEq := top eq
    have endRoot : foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) = root :=
      (same.trans recv).trans (rootEq.symm.trans br)
    rw [endRoot]
    exact Or.inl ⟨done,id,t,n,b.event,marker⟩
  · exact Or.inr coll

#print axioms node_subtree
#print axioms node_answer_completed
end AspisRR.Round89
end
