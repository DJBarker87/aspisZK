import AspisRRKSW4Witness
import AspisRRKS99Decoder
import AspisRRKS70Chain

/-! Every nodeC recovery option is fixed at its root-predicting commitment cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkle32Leaf
open AspisR1.BinMerkleRecordedLog

def nodeCRecoverLog (log : Log) (tag : BinMerkle32Path.Byte) (width : Nat)
    (slots : List (Fin 2)) (root : State) :=
  BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
    (leaves tag width log) slots root

 theorem nodeC_recovery_cut_of_full {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (frame : Bytes) (j : Fin 5) (frameRead : Read v.1 frame)
    (target : AspisRR.RoundKS60.nodeCTarget j frame = some root)
    (packed salt : Bytes) (found : nodeCRecoverLog v.1 tag width slots root = some (packed, salt)) :
    nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 frame) tag width slots root = some (packed, salt) := by
  obtain ⟨hw, hs, path, fold, reads⟩ := nodeC_recover_witness H v.1 consistent tag width slots root packed salt found
  let child := leafInput tag packed salt
  let chain := (AspisRR.RoundKS23.trace path (H child) H).reverse ++ [child]
  have topRead : Read v.1 (AspisRR.RoundKS70.top path child H) :=
    reads _ (AspisRR.RoundKS70.top_mem path child H)
  have topHash : H (AspisRR.RoundKS70.top path child H) = root :=
    (AspisRR.RoundKS70.top_output path child H).trans fold
  have before := AllAddressCollisionTrace.parsed_target_after iv AspisRR.RoundKS60.nodeCTarget
    H v.1 Q consistent budget clean j (AspisRR.RoundKS70.top path child H) frame topRead frameRead
    (by rw [topHash]; exact target)
  have topCut : Read (BinRawByteCutRecovery.cut v.1 frame) (AspisRR.RoundKS70.top path child H) :=
    (BinRawByteCutRecovery.read_cut_iff _ _ _).mpr ⟨topRead, before.2⟩
  have head : ∀ a ∈ chain.take 1, Read (BinRawByteCutRecovery.cut v.1 frame) a := by
    intro a ha
    have ht := AspisRR.RoundKS70.top_in_head path child H
    change AspisRR.RoundKS70.top path child H ∈ chain.take 1 at ht
    have same : a = AspisRR.RoundKS70.top path child H := by
      cases hc : chain with
      | nil => simp only [hc, List.take_nil, List.not_mem_nil] at ha
      | cons x xs =>
        simp only [hc, List.take_succ_cons, List.take_zero, List.mem_singleton] at ha ht
        exact ha.trans ht.symm
    exact same ▸ topCut
  have chainReads : ∀ a ∈ chain, Read v.1 a := by
    intro a ha
    simp only [chain, List.mem_append, List.mem_reverse, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact reads a (List.mem_cons_of_mem _ ha)
    · exact reads child (List.mem_cons_self ..)
  have inCut := (AspisRR.RoundKS63.chain_in_cut_or_collision iv H v.1 Q consistent budget frame chain
    (AspisRR.RoundKS68.path_chain_linked H path child) chainReads head).resolve_left clean
  have cutReads : ∀ a ∈ child :: AspisRR.RoundKS23.trace path (H child) H,
      Read (BinRawByteCutRecovery.cut v.1 frame) a := by
    intro a ha
    apply inCut
    simp only [chain, List.mem_append, List.mem_reverse, List.mem_singleton]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr rfl
    · exact Or.inl ha
  have recovered := (AspisRR.RoundKS77.recover_of_recorded iv Q H v consistent budget
    (BinRawByteCutRecovery.cut v.1 frame) (fun _ h => List.mem_of_mem_take h)
    tag width packed salt hw hs path cutReads).resolve_right collision
  rw [fold] at recovered
  exact recovered

 theorem nodeC_recovery_stable {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (frame : Bytes) (j : Fin 5) (frameRead : Read v.1 frame)
    (target : AspisRR.RoundKS60.nodeCTarget j frame = some root) :
    nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 frame) tag width slots root =
      nodeCRecoverLog v.1 tag width slots root := by
  cases early : nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 frame) tag width slots root with
  | some data =>
    exact ((AspisRR.RoundKS98.recovery_later AspisRR.RoundKS23.node iv Q H v consistent budget
      (BinRawByteCutRecovery.cut v.1 frame) v.1 (fun _ h => List.mem_of_mem_take h) (fun _ h => h)
      tag width slots root data early).resolve_right collision).symm
  | none =>
    cases full : nodeCRecoverLog v.1 tag width slots root with
    | none => rfl
    | some data =>
      obtain ⟨packed, salt⟩ := data
      have hc := nodeC_recovery_cut_of_full iv Q H v consistent budget clean collision tag width slots root
        frame j frameRead target packed salt full
      rw [early] at hc
      cases hc

 theorem nodeC_decoder_cut_stable {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (commit late : Bytes) (order : firstIdx commit v.1 ≤ firstIdx late v.1)
    (j : Fin 5) (frameRead : Read v.1 commit)
    (target : AspisRR.RoundKS60.nodeCTarget j commit = some root) :
    AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
      (tableBefore emptyTable v.1 late) tag width slots root =
      nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 commit) tag width slots root := by
  have stable := nodeC_recovery_stable iv Q H v consistent budget clean collision tag width slots root
    commit j frameRead target
  have repr := (AspisRR.RoundKS97.recovery_or_collision AspisRR.RoundKS23.node iv Q H v
    consistent budget late tag width slots root).resolve_right collision
  change AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
    (tableBefore emptyTable v.1 late) tag width slots root =
      nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 late) tag width slots root at repr
  rw [repr, stable]
  cases full : nodeCRecoverLog v.1 tag width slots root with
  | none =>
    cases lateFound : nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 late) tag width slots root with
    | none => rfl
    | some data =>
      have hf := (AspisRR.RoundKS98.recovery_later AspisRR.RoundKS23.node iv Q H v consistent budget
        (BinRawByteCutRecovery.cut v.1 late) v.1 (fun _ h => List.mem_of_mem_take h) (fun _ h => h)
        tag width slots root data lateFound).resolve_right collision
      change nodeCRecoverLog v.1 tag width slots root = some data at hf
      rw [full] at hf
      cases hf
  | some data =>
    have early : nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 commit) tag width slots root = some data :=
      stable.trans full
    exact (AspisRR.RoundKS98.recovery_later AspisRR.RoundKS23.node iv Q H v consistent budget
      (BinRawByteCutRecovery.cut v.1 commit) (BinRawByteCutRecovery.cut v.1 late)
      (AspisRR.RoundKS99.cut_nested_of_first_index v.1 commit late order)
      (fun _ h => List.mem_of_mem_take h) tag width slots root data early).resolve_right collision

#print axioms nodeC_recovery_cut_of_full
#print axioms nodeC_recovery_stable
#print axioms nodeC_decoder_cut_stable
end AspisRR.RoundKSW4
end
