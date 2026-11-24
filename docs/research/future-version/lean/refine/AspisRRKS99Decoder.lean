import AspisRRKS99CutOrder

/-! Recovery at a decoder cut once first-read ordering is established. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS99
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog

theorem decoder_recovery_of_first_order {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (commitment decoder : Bytes)
    (order : firstIdx commitment v.1 ≤ firstIdx decoder v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (data : BinMerkleLeafRecovery.LeafData)
    (found : BinMerkleLeafRecovery.recover
      (AspisRR.RoundKS62.nodes node (BinRawByteCutRecovery.cut v.1 commitment))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 commitment)) slots root = some data) :
    AspisRR.RoundKS95.recoverFromTable node (tableBefore emptyTable v.1 decoder)
      tag width slots root = some data ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  exact AspisRR.RoundKS98.decoder_recovery_later node iv Q H v consistent budget
    commitment decoder (cut_nested_of_first_index v.1 commitment decoder order)
    tag width slots root data found

#print axioms decoder_recovery_of_first_order
end AspisRR.RoundKS99
end
