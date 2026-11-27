import AspisRRKS97Leaf

/-! Decoder and cut recovery agree outside the recorded collision event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS97
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog
attribute [local instance] Classical.propDecidable

theorem recovery_or_collision {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (frame : Bytes)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State) :
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes node
      (TableLogRepresentative.logOf (tableBefore emptyTable v.1 frame)))
      (leaves tag width (TableLogRepresentative.logOf (tableBefore emptyTable v.1 frame))) slots root =
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 frame))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 frame)) slots root ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases bad : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr bad
  · left
    have hn (d : State) := (node_lookup_or_collision node iv Q H v consistent budget frame d).resolve_right bad
    have hl (d : State) := (leaf_lookup_or_collision iv Q H v consistent budget frame tag width d).resolve_right bad
    have walk : ∀ (ss : List (Fin 2)) (r : State),
        BinMerkleTable.walk (AspisRR.RoundKS62.nodes node
          (TableLogRepresentative.logOf (tableBefore emptyTable v.1 frame))) ss r =
        BinMerkleTable.walk (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 frame)) ss r := by
      intro ss
      induction ss with
      | nil => intro r; rfl
      | cons s ss ih =>
        intro r
        simp only [BinMerkleTable.walk, ih]
        cases h : BinMerkleTable.walk (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 frame)) ss r with
        | none => rfl
        | some d => simp only [Option.bind_some, hn]
    simp only [BinMerkleLeafRecovery.recover, walk]
    cases h : BinMerkleTable.walk (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 frame)) slots root with
    | none => rfl
    | some d => simp only [Option.bind_some, hl]

#print axioms recovery_or_collision
end AspisRR.RoundKS97
end
