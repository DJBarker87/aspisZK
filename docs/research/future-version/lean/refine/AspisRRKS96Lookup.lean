import AspisRRKS96Leaves

/-! A different node lookup exposes two entries with the same digest. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS96
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path

theorem node_lookup_eq_or_collision (node : Children → Bytes) (H : Bytes → State)
    (tr : List (Bytes × State)) (frame : Bytes)
    (hcons : ∀ q ∈ tr, q.2 = H q.1) (d : State) :
    let a := AspisRR.RoundKS62.nodes node
      (TableLogRepresentative.logOf (tableBefore emptyTable tr frame))
    let b := AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut tr frame)
    BinMerkleTable.lookup a d = BinMerkleTable.lookup b d ∨
      ∃ x y, x ≠ y ∧ (x, d) ∈ b ∧ (y, d) ∈ b := by
  dsimp only
  let a := AspisRR.RoundKS62.nodes node
      (TableLogRepresentative.logOf (tableBefore emptyTable tr frame))
  let b := AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut tr frame)
  have hm (c : Children) : (c, d) ∈ a ↔ (c, d) ∈ b :=
    nodes_represent_cut node H tr frame hcons c d
  cases ha : BinMerkleTable.lookup a d with
  | none =>
    cases hb : BinMerkleTable.lookup b d with
    | none => exact Or.inl rfl
    | some y =>
      have hy := (hm y).mpr (BinMerkleTable.lookup_mem hb)
      obtain ⟨x, hx⟩ := BinMerkleTable.lookup_exists hy
      rw [ha] at hx
      cases hx
  | some x =>
    have hx := (hm x).mp (BinMerkleTable.lookup_mem ha)
    cases hb : BinMerkleTable.lookup b d with
    | none =>
      obtain ⟨y, hy⟩ := BinMerkleTable.lookup_exists hx
      rw [hb] at hy
      cases hy
    | some y =>
      by_cases he : x = y
      · subst y; exact Or.inl rfl
      · exact Or.inr ⟨x, y, he, hx, BinMerkleTable.lookup_mem hb⟩

#print axioms node_lookup_eq_or_collision
end AspisRR.RoundKS96
end
