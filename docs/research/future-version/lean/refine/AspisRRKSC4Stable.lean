import AspisRRKSC4Witness
import AspisRRKS70Prediction
import AspisRRKS98Decoder

/-! Whole-word nodeC cut stability, including unrecoverable paths. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkle32Leaf
open AspisR1.BinMerkleLeafRecovery AspisR1.BinMerkleRecordedLog
open AspisR1.BinRawByteCutRecovery
attribute [local instance] Classical.propDecidable

 theorem nodeC_cut_of_full {O : Type} (iv : State) (H : Bytes → State)
    (v : View Bytes State O) (Q : Nat) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (frame : Bytes) (j : Fin 5) (frameRead : Read v.1 frame)
    (target : AspisRR.RoundKS60.nodeCTarget j frame = some root)
    (packed salt : Bytes)
    (found : recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1)
      (leaves tag width v.1) slots root = some (packed, salt)) :
    recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node (cut v.1 frame))
      (leaves tag width (cut v.1 frame)) slots root = some (packed, salt) := by
  obtain ⟨hw, hs, path, fold, reads⟩ := recover_witness_nodeC H v.1 consistent
    tag width slots root packed salt found
  let child := leafInput tag packed salt
  let top := AspisRR.RoundKS70.top path child H
  have topRead : Read v.1 top := reads top (AspisRR.RoundKS70.top_mem path child H)
  have topTarget : AspisRR.RoundKS60.nodeCTarget j frame = some (H top) := by
    change AspisRR.RoundKS60.nodeCTarget j frame = some (H (AspisRR.RoundKS70.top path child H))
    rw [AspisRR.RoundKS70.top_output path child H]
    exact target.trans (congrArg some fold.symm)
  have topCut : Read (cut v.1 frame) top := (read_cut_iff _ _ _).mpr
    (AllAddressCollisionTrace.parsed_target_after iv AspisRR.RoundKS60.nodeCTarget H v.1 Q
      consistent budget clean j top frame topRead frameRead topTarget)
  let chain := (AspisRR.RoundKS23.trace path (H child) H).reverse ++ [child]
  have members (a : Bytes) : a ∈ chain ↔ a ∈ child :: AspisRR.RoundKS23.trace path (H child) H := by
    simp [chain, or_comm]
  have head : ∀ a ∈ chain.take 1, Read (cut v.1 frame) a := by
    intro a ha
    have ht := AspisRR.RoundKS70.top_in_head path child H
    change top ∈ chain.take 1 at ht
    have eq : a = top := by
      cases hc : chain with
      | nil => simp [hc] at ha
      | cons b bs => simp [hc] at ha ht; exact ha.trans ht.symm
    exact eq ▸ topCut
  have all := (AspisRR.RoundKS63.chain_in_cut_or_collision iv H v.1 Q consistent budget frame
    chain (AspisRR.RoundKS68.path_chain_linked H path child)
    (fun a ha => reads a ((members a).mp ha)) head).resolve_left clean
  have result := (AspisRR.RoundKS77.recover_of_recorded iv Q H v consistent budget
    (cut v.1 frame) (fun _ h => List.mem_of_mem_take h) tag width packed salt hw hs path
    (fun a ha => all a ((members a).mpr ha))).resolve_right collision
  rw [fold] at result
  exact result

 theorem nodeC_recover_stable {O : Type} (iv : State) (H : Bytes → State)
    (v : View Bytes State O) (Q : Nat) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (frame : Bytes) (j : Fin 5) (frameRead : Read v.1 frame)
    (target : AspisRR.RoundKS60.nodeCTarget j frame = some root) :
    recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node (cut v.1 frame))
      (leaves tag width (cut v.1 frame)) slots root =
    recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1)
      (leaves tag width v.1) slots root := by
  cases before : recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node (cut v.1 frame))
      (leaves tag width (cut v.1 frame)) slots root with
  | some data =>
    exact ((AspisRR.RoundKS98.recovery_later AspisRR.RoundKS23.node iv Q H v consistent budget
      (cut v.1 frame) v.1 (fun _ h => List.mem_of_mem_take h) (fun _ h => h)
      tag width slots root data before).resolve_right collision).symm
  | none =>
    cases after : recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1)
        (leaves tag width v.1) slots root with
    | none => rfl
    | some data =>
      obtain ⟨packed, salt⟩ := data
      have h := nodeC_cut_of_full iv H v Q consistent budget clean collision tag width slots root
        frame j frameRead target packed salt after
      rw [before] at h
      cases h

#print axioms nodeC_cut_of_full
#print axioms nodeC_recover_stable
end AspisRR.RoundKSC4
end
