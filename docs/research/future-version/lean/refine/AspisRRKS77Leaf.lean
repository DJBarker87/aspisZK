import AspisRRKS77Walk

/-! Fixed-width leaf lookup in a recorded nodeC cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS77
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkle32Leaf
open AspisR1.BinMerkleLeafRecovery AspisR1.BinMerkleRecordedLog AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem lookup_leaf_of_recorded {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (log : Log)
    (sub : ∀ e ∈ log, e ∈ v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (packed salt : Bytes)
    (hw : packed.length = width) (hs : salt.length = 32)
    (entry : (leafInput tag packed salt, H (leafInput tag packed salt)) ∈ log) :
    lookupLeaf (leaves tag width log) (H (leafInput tag packed salt)) = some (packed, salt) ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  obtain ⟨data, found⟩ := leaf_present hw hs entry
  have member := lookupLeaf_mem found
  obtain ⟨a, ha, parsed⟩ := mem_leaves.mp member
  have shape := (BinMerkleLeafCodec.parse_sound tag width a data parsed).2.2
  have hash : H a = H (leafInput tag packed salt) := (consistent _ (sub _ ha)).symm
  rcases recorded_equal_or_collision iv Q H v consistent budget a (leafInput tag packed salt)
      (by rw [hash]; exact sub _ ha) (sub _ entry) hash with same | bad
  · left
    have sizes := (BinMerkleLeafCodec.parse_sound tag width a data parsed).1
    have eq : leafInput tag data.1 data.2 = leafInput tag packed salt := shape.trans same
    have dataeq := leafInput_fixedWidth_injective tag data.1 data.2 packed salt (sizes.trans hw.symm) eq
    rcases data with ⟨p,s⟩
    dsimp only at dataeq
    rcases dataeq with ⟨rfl,rfl⟩
    exact found
  · exact Or.inr bad

#print axioms lookup_leaf_of_recorded
end AspisRR.RoundKS77
end
