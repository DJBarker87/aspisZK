import AspisRRKS75Table
import AspisRRKS23Auth

/-! The cut table returns the recorded node's own children, or a collision. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS76
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem lookup_node_or_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (log : BinMerkleRecordedLog.Log) (sub : ∀ e ∈ log, e ∈ v.1)
    (c : Children) (entry : (AspisRR.RoundKS23.node c, H (AspisRR.RoundKS23.node c)) ∈ log) :
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
      (H (AspisRR.RoundKS23.node c)) = some c ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  obtain ⟨cs, hs⟩ := AspisRR.RoundKS62.nodeC_present entry
  have mem := BinMerkleTable.lookup_mem hs
  obtain ⟨a, ha, hp⟩ := AspisRR.RoundKS62.mem_nodes.mp mem
  have eqnode := AspisRR.RoundKS62.parseNode_sound _ _ _ hp
  have hvalue : H a = H (AspisRR.RoundKS23.node c) := (consistent _ (sub _ ha)).symm
  rcases recorded_equal_or_collision iv Q H v consistent budget a (AspisRR.RoundKS23.node c)
      (by rw [hvalue]; exact sub _ ha) (sub _ entry) hvalue with same | coll
  · left
    have samecs : cs = c := AspisRR.RoundKS23.node_injective (eqnode.trans same)
    simpa [samecs] using hs
  · exact Or.inr coll

#print axioms lookup_node_or_collision
end AspisRR.RoundKS76
end
