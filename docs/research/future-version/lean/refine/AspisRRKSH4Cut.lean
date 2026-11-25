import AspisRRKS99Decoder
import AspisRRKS60Order

/-! All-path stability at a nodeC cut with a recorded prediction of the root. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog

/-- Every recorded preimage of a digest precedes the designated frame. -/
def BeforeDigest (H : Bytes → State) (tr : Log) (frame : Bytes) (d : State) : Prop :=
  ∀ a, (a,d) ∈ tr → Before tr a frame

private theorem entry_cut (H : Bytes → State) (tr : Log) (frame a : Bytes) (d : State)
    (consistent : ∀ e ∈ tr, e.2 = H e.1) (entry : (a,d) ∈ tr)
    (order : Before tr a frame) : (a,d) ∈ BinRawByteCutRecovery.cut tr frame := by
  obtain ⟨⟨b,v⟩, hb, eq⟩ := List.mem_map.mp
    ((BinRawByteCutRecovery.read_cut_iff tr frame a).mpr order)
  dsimp only at eq
  subst b
  have hv : v = d := (consistent _ (List.mem_of_mem_take hb)).trans (consistent _ entry).symm
  simpa only [hv] using hb

section
variable {O : Type} (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
  (consistent : ∀ e ∈ v.1, e.2 = H e.1) (budget : firstReads emptyTable v.1 ≤ Q)
  (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
  (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v) (frame : Bytes)

include consistent budget collision
private theorem node_cut_lookup (d : State) (pinned : BeforeDigest H v.1 frame d) :
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
      (BinRawByteCutRecovery.cut v.1 frame)) d =
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1) d := by
  have later := AspisRR.RoundKS98.node_lookup_later AspisRR.RoundKS23.node iv Q H v
    consistent budget (BinRawByteCutRecovery.cut v.1 frame) v.1
    (fun _ h => List.mem_of_mem_take h) (fun _ h => h) d
  cases hf : BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1) d with
  | none =>
    cases hc : BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
        (BinRawByteCutRecovery.cut v.1 frame)) d with
    | none => rfl
    | some cs =>
      have he := (later cs hc).resolve_right collision
      rw [hf] at he
      cases he
  | some cs =>
    obtain ⟨a, ha, pa⟩ := AspisRR.RoundKS62.mem_nodes.mp (BinMerkleTable.lookup_mem hf)
    have hm := entry_cut H v.1 frame a d consistent ha (pinned a ha)
    obtain ⟨cs', hc⟩ := BinMerkleTable.lookup_exists
      (AspisRR.RoundKS62.mem_nodes.mpr ⟨a, hm, pa⟩)
    have he := (later cs' hc).resolve_right collision
    have eq : cs' = cs := Option.some.inj (he.symm.trans hf)
    simpa only [eq] using hc

include clean
private theorem child_before_digest (d : State) (pinned : BeforeDigest H v.1 frame d)
    (cs : Children)
    (found : BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1) d = some cs)
    (slot : Fin 2) : BeforeDigest H v.1 frame (cs slot) := by
  obtain ⟨a, ha, pa⟩ := AspisRR.RoundKS62.mem_nodes.mp (BinMerkleTable.lookup_mem found)
  have nodeeq := AspisRR.RoundKS62.parseNode_sound _ _ _ pa
  have order := pinned a ha
  intro b hb
  have hr : Read v.1 b := List.mem_map.mpr ⟨(b,cs slot),hb,rfl⟩
  have hn : Read v.1 (AspisRR.RoundKS9.nodeC 255 (cs 0) (cs 1)) := by
    change Read v.1 (AspisRR.RoundKS23.node cs)
    rw [nodeeq]
    exact order.1
  have hv : H b = if slot = 0 then cs 0 else cs 1 := by
    have he := (consistent _ hb).symm
    fin_cases slot <;> simpa using he
  have before := AspisRR.RoundKS60.child_before_nodeC iv H v.1 Q consistent budget clean
    (cs 0) (cs 1) slot b hr hn hv
  have ne : AspisRR.RoundKS9.nodeC 255 (cs 0) (cs 1) = a := nodeeq
  rw [ne] at before
  exact before_trans _ before order

/-- A path walk cannot acquire a new result after a predicted nodeC root. -/
theorem walk_at_predicted_cut (root : State) (pinned : BeforeDigest H v.1 frame root) :
    ∀ slots : List (Fin 2),
    BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
      (BinRawByteCutRecovery.cut v.1 frame)) slots root =
      BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1) slots root ∧
    ∀ d, BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1) slots root = some d →
      BeforeDigest H v.1 frame d := by
  intro slots
  induction slots with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro d hd
    have eq : root = d := Option.some.inj hd
    simpa only [← eq] using pinned
  | cons slot slots ih =>
    cases hw : BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1) slots root with
    | none =>
      simp only [BinMerkleTable.walk, ih.1, hw, Option.bind_none, reduceCtorEq]
      exact ⟨trivial, fun _ h => h.elim⟩
    | some parent =>
      have hp := ih.2 parent hw
      have hl := node_cut_lookup iv Q H v consistent budget collision frame parent hp
      refine ⟨?_, ?_⟩
      · simp only [BinMerkleTable.walk, ih.1, hw, Option.bind_some, hl]
      · intro d hd
        simp only [BinMerkleTable.walk, hw, Option.bind_some] at hd
        obtain ⟨cs,hcs,he⟩ := Option.map_eq_some_iff.mp hd
        subst d
        exact child_before_digest iv Q H v consistent budget clean collision frame parent hp cs hcs slot

omit clean
private theorem leaf_cut_lookup (tag : BinMerkle32Path.Byte) (width : Nat) (d : State)
    (pinned : BeforeDigest H v.1 frame d) :
    BinMerkleLeafRecovery.lookupLeaf (leaves tag width (BinRawByteCutRecovery.cut v.1 frame)) d =
      BinMerkleLeafRecovery.lookupLeaf (leaves tag width v.1) d := by
  have later := AspisRR.RoundKS98.leaf_lookup_later iv Q H v consistent budget
    (BinRawByteCutRecovery.cut v.1 frame) v.1
    (fun _ h => List.mem_of_mem_take h) (fun _ h => h) tag width d
  cases hf : BinMerkleLeafRecovery.lookupLeaf (leaves tag width v.1) d with
  | none =>
    cases hc : BinMerkleLeafRecovery.lookupLeaf (leaves tag width (BinRawByteCutRecovery.cut v.1 frame)) d with
    | none => rfl
    | some data =>
      have he := (later data hc).resolve_right collision
      rw [hf] at he
      cases he
  | some data =>
    obtain ⟨a,ha,pa⟩ := mem_leaves.mp (BinMerkleLeafRecovery.lookupLeaf_mem hf)
    have hm := entry_cut H v.1 frame a d consistent ha (pinned a ha)
    obtain ⟨data',hc⟩ := lookupLeaf_exists (mem_leaves.mpr ⟨a,hm,pa⟩)
    have he := (later data' hc).resolve_right collision
    have eq : data' = data := Option.some.inj (he.symm.trans hf)
    simpa only [eq] using hc

include clean
/-- Entire recovery maps, including unsuccessful entries, are fixed at the predicted cut. -/
theorem recover_at_predicted_cut (root : State) (pinned : BeforeDigest H v.1 frame root)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) :
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
      (BinRawByteCutRecovery.cut v.1 frame))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 frame)) slots root =
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1)
      (leaves tag width v.1) slots root := by
  obtain ⟨walk,pin⟩ := walk_at_predicted_cut iv Q H v consistent budget clean collision frame root pinned slots
  simp only [BinMerkleLeafRecovery.recover, walk]
  cases hw : BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1) slots root with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    exact leaf_cut_lookup iv Q H v consistent budget collision frame tag width d (pin d hw)
end

#print axioms walk_at_predicted_cut
#print axioms recover_at_predicted_cut
end AspisRR.RoundKSH4
end
