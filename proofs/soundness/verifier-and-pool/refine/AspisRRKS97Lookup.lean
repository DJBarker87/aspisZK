import AspisRRKS96LeafLookup
import AspisRRKS77Leaf

/-! Cut-table lookup disagreements are covered by the recorded collision event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS97
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem node_lookup_or_collision {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (frame : Bytes) (d : State) :
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node
      (TableLogRepresentative.logOf (tableBefore emptyTable v.1 frame))) d =
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node
      (BinRawByteCutRecovery.cut v.1 frame)) d ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  rcases AspisRR.RoundKS96.node_lookup_eq_or_collision node H v.1 frame consistent d with eq | ⟨x,y,ne,hx,hy⟩
  · exact Or.inl eq
  · obtain ⟨a, ha, pa⟩ := AspisRR.RoundKS62.mem_nodes.mp hx
    obtain ⟨b, hb, pb⟩ := AspisRR.RoundKS62.mem_nodes.mp hy
    have ha' := List.mem_of_mem_take ha
    have hb' := List.mem_of_mem_take hb
    have hash : H a = H b := (consistent _ ha').symm.trans (consistent _ hb')
    rcases recorded_equal_or_collision iv Q H v consistent budget a b
        (by rw [← consistent _ ha']; exact ha') (by rw [← consistent _ hb']; exact hb') hash with same | coll
    · subst b
      rw [pa] at pb
      exact False.elim (ne (Option.some.inj pb))
    · exact Or.inr coll

#print axioms node_lookup_or_collision
end AspisRR.RoundKS97
end
