import AspisRRKSP4Cut

/-! All nodeC words at an ordered decoder table, including absent paths. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSP4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog
open AspisRR.RoundKS62
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisRR.RoundKS23.node

theorem nodeC_table_later {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (early late : Bytes) (order : firstIdx early v.1 ≤ firstIdx late v.1)
    (j : Fin 5) (root : State) (read : Read v.1 early)
    (pred : AspisRR.RoundKS60.nodeCTarget j early = some root)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) :
    AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
      (tableBefore emptyTable v.1 late) tag width slots root =
    BinMerkleLeafRecovery.recover
      (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut v.1 early))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 early)) slots root := by
  have stable := nodeC_recover_cut iv Q H v consistent budget bad coll early j root read pred
    tag width slots
  have represented := (AspisRR.RoundKS97.recovery_or_collision AspisRR.RoundKS23.node iv Q H v
    consistent budget late tag width slots root).resolve_right coll
  change AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
    (tableBefore emptyTable v.1 late) tag width slots root = _ at represented
  cases found : BinMerkleLeafRecovery.recover
      (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut v.1 early))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 early)) slots root with
  | some data =>
    exact (AspisRR.RoundKS99.decoder_recovery_of_first_order AspisRR.RoundKS23.node iv Q H v
      consistent budget early late order tag width slots root data found).resolve_right coll
  | none =>
    cases later : AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable v.1 late) tag width slots root with
    | none => rfl
    | some data =>
      have cutfound := represented.symm.trans later
      have full := (AspisRR.RoundKS98.recovery_later AspisRR.RoundKS23.node iv Q H v
        consistent budget _ v.1 (fun _ h => List.mem_of_mem_take h) (fun _ h => h)
        tag width slots root data cutfound).resolve_right coll
      rw [← stable, found] at full
      cases full

#print axioms nodeC_table_later
end AspisRR.RoundKSP4
end
