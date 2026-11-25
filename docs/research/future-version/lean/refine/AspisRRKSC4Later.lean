import AspisRRKSC4Stable
import AspisRRKS99CutOrder

/-! Whole-map equality at containing decoder cuts, including missing entries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleLeafRecovery AspisR1.BinMerkleRecordedLog
open AspisR1.BinRawByteCutRecovery
attribute [local instance] Classical.propDecidable

 theorem decoder_recovery_eq_commitment_cut {O : Type} (iv : State) (H : Bytes → State)
    (v : View Bytes State O) (Q : Nat) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (early late : Bytes) (order : firstIdx early v.1 ≤ firstIdx late v.1)
    (j : Fin 5) (earlyRead : Read v.1 early) (root : State)
    (target : AspisRR.RoundKS60.nodeCTarget j early = some root)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) :
    AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
      (tableBefore emptyTable v.1 late) tag width slots root =
    recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node (cut v.1 early))
      (leaves tag width (cut v.1 early)) slots root := by
  unfold AspisRR.RoundKS95.recoverFromTable
  rw [(AspisRR.RoundKS97.recovery_or_collision AspisRR.RoundKS23.node iv Q H v
    consistent budget late tag width slots root).resolve_right collision]
  have stable := nodeC_recover_stable iv H v Q consistent budget clean collision
    tag width slots root early j earlyRead target
  have nested := AspisRR.RoundKS99.cut_nested_of_first_index v.1 early late order
  cases before : recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node (cut v.1 early))
      (leaves tag width (cut v.1 early)) slots root with
  | some data =>
    exact (AspisRR.RoundKS98.recovery_later AspisRR.RoundKS23.node iv Q H v consistent budget
      (cut v.1 early) (cut v.1 late) nested (fun _ h => List.mem_of_mem_take h)
      tag width slots root data before).resolve_right collision
  | none =>
    cases after : recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node (cut v.1 late))
        (leaves tag width (cut v.1 late)) slots root with
    | none => rfl
    | some data =>
      have full := (AspisRR.RoundKS98.recovery_later AspisRR.RoundKS23.node iv Q H v consistent budget
        (cut v.1 late) v.1 (fun _ h => List.mem_of_mem_take h) (fun _ h => h)
        tag width slots root data after).resolve_right collision
      rw [before, full] at stable
      cases stable

/-- Both some and none agree for every coordinate simultaneously. -/
 theorem decoder_map_eq_commitment_cut {O : Type} (iv : State) (H : Bytes → State)
    (v : View Bytes State O) (Q : Nat) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (early late : Bytes) (order : firstIdx early v.1 ≤ firstIdx late v.1)
    (j : Fin 5) (earlyRead : Read v.1 early) (root : State)
    (target : AspisRR.RoundKS60.nodeCTarget j early = some root)
    (tag : BinMerkle32Path.Byte) (width : Nat) :
    (fun i : Nat => (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
      (tableBefore emptyTable v.1 late) tag width (BinMultiproof.slots 18 i) root).map Prod.fst) =
    (fun i => AspisRR.RoundKS79.cutMap AspisRR.RoundKS23.node tag width v.1 early root i) := by
  funext i
  exact congrArg (Option.map Prod.fst) (decoder_recovery_eq_commitment_cut iv H v Q consistent
    budget clean collision early late order j earlyRead root target tag width _)

#print axioms decoder_recovery_eq_commitment_cut
#print axioms decoder_map_eq_commitment_cut
end AspisRR.RoundKSC4
end
