import AspisRRKS97Lookup

/-! Leaf-table lookup disagreements are covered by the recorded collision event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS97
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem leaf_lookup_or_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (frame : Bytes)
    (tag : BinMerkle32Path.Byte) (width : Nat) (d : State) :
    BinMerkleLeafRecovery.lookupLeaf (leaves tag width
      (TableLogRepresentative.logOf (tableBefore emptyTable v.1 frame))) d =
    BinMerkleLeafRecovery.lookupLeaf (leaves tag width
      (BinRawByteCutRecovery.cut v.1 frame)) d ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  rcases AspisRR.RoundKS96.leaf_lookup_eq_or_collision H v.1 frame consistent tag width d with eq | ⟨x,y,ne,hx,hy⟩
  · exact Or.inl eq
  · obtain ⟨a, ha, pa⟩ := mem_leaves.mp hx
    obtain ⟨b, hb, pb⟩ := mem_leaves.mp hy
    have ha' := List.mem_of_mem_take ha
    have hb' := List.mem_of_mem_take hb
    have hash : H a = H b := (consistent _ ha').symm.trans (consistent _ hb')
    rcases recorded_equal_or_collision iv Q H v consistent budget a b
        (by rw [← consistent _ ha']; exact ha') (by rw [← consistent _ hb']; exact hb') hash with same | coll
    · subst b
      rw [pa] at pb
      exact False.elim (ne (Option.some.inj pb))
    · exact Or.inr coll

#print axioms leaf_lookup_or_collision
end AspisRR.RoundKS97
end
