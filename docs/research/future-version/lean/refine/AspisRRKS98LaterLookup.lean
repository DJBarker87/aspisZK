import AspisRRKS97Words

/-! Successful lookup persists across a nested recorded log unless a collision occurs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS98
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem node_lookup_later {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (early late : Log)
    (nested : ∀ e ∈ early, e ∈ late) (recorded : ∀ e ∈ late, e ∈ v.1)
    (d : State) (c : Children)
    (found : BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node early) d = some c) :
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node late) d = some c ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  obtain ⟨a, ha, pa⟩ := AspisRR.RoundKS62.mem_nodes.mp (BinMerkleTable.lookup_mem found)
  have entry : (c, d) ∈ AspisRR.RoundKS62.nodes node late :=
    AspisRR.RoundKS62.mem_nodes.mpr ⟨a, nested _ ha, pa⟩
  obtain ⟨c', hc'⟩ := BinMerkleTable.lookup_exists entry
  obtain ⟨b, hb, pb⟩ := AspisRR.RoundKS62.mem_nodes.mp (BinMerkleTable.lookup_mem hc')
  have ha' := recorded _ (nested _ ha)
  have hb' := recorded _ hb
  have hash : H a = H b := (consistent _ ha').symm.trans (consistent _ hb')
  rcases recorded_equal_or_collision iv Q H v consistent budget a b
      (by rw [← consistent _ ha']; exact ha') (by rw [← consistent _ hb']; exact hb') hash with same | coll
  · subst b
    rw [pa] at pb
    have eq : c = c' := Option.some.inj pb
    subst c'
    exact Or.inl hc'
  · exact Or.inr coll

theorem leaf_lookup_later {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (early late : Log)
    (nested : ∀ e ∈ early, e ∈ late) (recorded : ∀ e ∈ late, e ∈ v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (d : State) (c : BinMerkleLeafRecovery.LeafData)
    (found : BinMerkleLeafRecovery.lookupLeaf (leaves tag width early) d = some c) :
    BinMerkleLeafRecovery.lookupLeaf (leaves tag width late) d = some c ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  obtain ⟨a, ha, pa⟩ := mem_leaves.mp (BinMerkleLeafRecovery.lookupLeaf_mem found)
  have entry : (c, d) ∈ leaves tag width late := mem_leaves.mpr ⟨a, nested _ ha, pa⟩
  obtain ⟨c', hc'⟩ := BinMerkleRecordedLog.lookupLeaf_exists entry
  obtain ⟨b, hb, pb⟩ := mem_leaves.mp (BinMerkleLeafRecovery.lookupLeaf_mem hc')
  have ha' := recorded _ (nested _ ha)
  have hb' := recorded _ hb
  have hash : H a = H b := (consistent _ ha').symm.trans (consistent _ hb')
  rcases recorded_equal_or_collision iv Q H v consistent budget a b
      (by rw [← consistent _ ha']; exact ha') (by rw [← consistent _ hb']; exact hb') hash with same | coll
  · subst b
    rw [pa] at pb
    have eq : c = c' := Option.some.inj pb
    subst c'
    exact Or.inl hc'
  · exact Or.inr coll

#print axioms node_lookup_later
#print axioms leaf_lookup_later
end AspisRR.RoundKS98
end
