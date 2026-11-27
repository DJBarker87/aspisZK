import AspisRRKS96Lookup

/-! A different leaf lookup exposes two entries with the same digest. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS96
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path

theorem leaf_lookup_eq_or_collision (H : Bytes → State)
    (tr : List (Bytes × State)) (frame : Bytes)
    (hcons : ∀ q ∈ tr, q.2 = H q.1) (tag : BinMerkle32Path.Byte)
    (width : Nat) (d : State) :
    let a := BinMerkleRecordedLog.leaves tag width
      (TableLogRepresentative.logOf (tableBefore emptyTable tr frame))
    let b := BinMerkleRecordedLog.leaves tag width (BinRawByteCutRecovery.cut tr frame)
    BinMerkleLeafRecovery.lookupLeaf a d = BinMerkleLeafRecovery.lookupLeaf b d ∨
      ∃ x y, x ≠ y ∧ (x, d) ∈ b ∧ (y, d) ∈ b := by
  dsimp only
  let a := BinMerkleRecordedLog.leaves tag width
      (TableLogRepresentative.logOf (tableBefore emptyTable tr frame))
  let b := BinMerkleRecordedLog.leaves tag width (BinRawByteCutRecovery.cut tr frame)
  have hm (c : BinMerkleLeafRecovery.LeafData) : (c, d) ∈ a ↔ (c, d) ∈ b :=
    leaves_represent_cut H tr frame hcons tag width c d
  cases ha : BinMerkleLeafRecovery.lookupLeaf a d with
  | none =>
    cases hb : BinMerkleLeafRecovery.lookupLeaf b d with
    | none => exact Or.inl rfl
    | some y =>
      have hy := (hm y).mpr (BinMerkleLeafRecovery.lookupLeaf_mem hb)
      obtain ⟨x, hx⟩ := BinMerkleRecordedLog.lookupLeaf_exists hy
      rw [ha] at hx
      cases hx
  | some x =>
    have hx := (hm x).mp (BinMerkleLeafRecovery.lookupLeaf_mem ha)
    cases hb : BinMerkleLeafRecovery.lookupLeaf b d with
    | none =>
      obtain ⟨y, hy⟩ := BinMerkleRecordedLog.lookupLeaf_exists hx
      rw [hb] at hy
      cases hy
    | some y =>
      by_cases he : x = y
      · subst y; exact Or.inl rfl
      · exact Or.inr ⟨x, y, he, hx, BinMerkleLeafRecovery.lookupLeaf_mem hb⟩

#print axioms leaf_lookup_eq_or_collision
end AspisRR.RoundKS96
end
