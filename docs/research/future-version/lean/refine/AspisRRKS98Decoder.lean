import AspisRRKS98LaterRecovery

/-! A successful cut recovery reaches a decoder at any containing cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS98
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog
attribute [local instance] Classical.propDecidable

theorem decoder_recovery_later {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (earlyFrame lateFrame : Bytes)
    (nested : ∀ e ∈ BinRawByteCutRecovery.cut v.1 earlyFrame,
      e ∈ BinRawByteCutRecovery.cut v.1 lateFrame)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (data : BinMerkleLeafRecovery.LeafData)
    (found : BinMerkleLeafRecovery.recover
      (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 earlyFrame))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 earlyFrame)) slots root = some data) :
    AspisRR.RoundKS95.recoverFromTable node (tableBefore emptyTable v.1 lateFrame)
      tag width slots root = some data ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases bad : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr bad
  · left
    have hl := (recovery_later node iv Q H v consistent budget _ _ nested
      (fun _ h => List.mem_of_mem_take h) tag width slots root data found).resolve_right bad
    have he := (AspisRR.RoundKS97.recovery_or_collision node iv Q H v consistent budget
      lateFrame tag width slots root).resolve_right bad
    exact he.trans hl

#print axioms decoder_recovery_later
end AspisRR.RoundKS98
end
