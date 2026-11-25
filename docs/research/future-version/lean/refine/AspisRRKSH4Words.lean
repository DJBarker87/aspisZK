import AspisRRKSH4Cut

/-! The decoder's complete recovery map agrees with any earlier predicted cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog

/-- Equality includes every index, without a selected-query restriction. -/
theorem decoder_recovery_eq_commitment_cut {O : Type}
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ e ∈ v.1, e.2 = H e.1) (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (commitment decoder : Bytes) (j : Fin 5) (root : State)
    (read : Read v.1 commitment)
    (prediction : AspisRR.RoundKS60.nodeCTarget j commitment = some root)
    (order : firstIdx commitment v.1 ≤ firstIdx decoder v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) :
    AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
      (tableBefore emptyTable v.1 decoder) tag width slots root =
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
      (BinRawByteCutRecovery.cut v.1 commitment))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 commitment)) slots root := by
  have pin : BeforeDigest H v.1 commitment root := by
    intro a ha
    have hr : Read v.1 a := List.mem_map.mpr ⟨(a,root),ha,rfl⟩
    apply AllAddressCollisionTrace.parsed_target_after iv AspisRR.RoundKS60.nodeCTarget H v.1 Q
      consistent budget clean j a commitment hr read
    simpa only [(consistent _ ha).symm] using prediction
  have laterPin : BeforeDigest H v.1 decoder root := by
    intro a ha
    have h := pin a ha
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2 order⟩
  have decoderEq := (AspisRR.RoundKS97.recovery_or_collision AspisRR.RoundKS23.node iv Q H v
    consistent budget decoder tag width slots root).resolve_right collision
  exact decoderEq.trans
    ((recover_at_predicted_cut iv Q H v consistent budget clean collision decoder root laterPin tag width slots).trans
      (recover_at_predicted_cut iv Q H v consistent budget clean collision commitment root pin tag width slots).symm)

#print axioms decoder_recovery_eq_commitment_cut
end AspisRR.RoundKSH4
end
