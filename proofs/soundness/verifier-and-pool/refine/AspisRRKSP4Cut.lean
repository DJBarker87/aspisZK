import AspisRRKS98LaterLookup
import AspisRRKS99Decoder

/-! Whole-path stability at a nodeC commitment cut. -/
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

private theorem entry_in_cut (H : Bytes → State) (tr : Log) (frame a : Bytes)
    (consistent : ∀ q ∈ tr, q.2 = H q.1) (d : State)
    (before : Before tr a frame) (value : H a = d) :
    (a,d) ∈ BinRawByteCutRecovery.cut tr frame := by
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp ((BinRawByteCutRecovery.read_cut_iff tr frame a).mpr before)
  have out := consistent q (List.mem_of_mem_take hq)
  have pair : q = (a,d) := Prod.ext eq (out.trans (eq ▸ value))
  exact pair ▸ hq

theorem nodeC_walk_cut {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (frame : Bytes) (j : Fin 5) (root : State) (read : Read v.1 frame)
    (pred : AspisRR.RoundKS60.nodeCTarget j frame = some root) :
    ∀ (slots : List (Fin 2)) (d : State),
      BinMerkleTable.walk (nodes AspisRR.RoundKS23.node v.1) slots root = some d →
      BinMerkleTable.walk (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut v.1 frame))
        slots root = some d ∧
      ∀ a, Read v.1 a → H a = d → Before v.1 a frame := by
  intro slots
  induction slots with
  | nil =>
    intro d found
    have eq : root = d := Option.some.inj found
    subst d
    refine ⟨rfl, ?_⟩
    intro a ha value
    apply AllAddressCollisionTrace.parsed_target_after iv AspisRR.RoundKS60.nodeCTarget
      H v.1 Q consistent budget bad j a frame ha read
    rw [value]
    exact pred
  | cons slot slots ih =>
    intro d found
    cases hw : BinMerkleTable.walk (nodes AspisRR.RoundKS23.node v.1) slots root with
    | none => simp [BinMerkleTable.walk, hw] at found
    | some parent =>
      obtain ⟨walk, before⟩ := ih parent hw
      cases hl : BinMerkleTable.lookup (nodes AspisRR.RoundKS23.node v.1) parent with
      | none => simp [BinMerkleTable.walk, hw, hl] at found
      | some cs =>
        have value : cs slot = d := by simpa [BinMerkleTable.walk, hw, hl] using found
        obtain ⟨a,ha,pa⟩ := AspisRR.RoundKS62.mem_nodes.mp (BinMerkleTable.lookup_mem hl)
        have hr : Read v.1 a := List.mem_map.mpr ⟨(a,parent),ha,rfl⟩
        have hv : H a = parent := (consistent _ ha).symm
        have haCut := entry_in_cut H v.1 frame a consistent parent (before a hr hv) hv
        obtain ⟨cs',hc'⟩ := BinMerkleTable.lookup_exists
          (AspisRR.RoundKS62.mem_nodes.mpr ⟨a,haCut,pa⟩ : (cs,parent) ∈ nodes AspisRR.RoundKS23.node
            (BinRawByteCutRecovery.cut v.1 frame))
        have hlater := (AspisRR.RoundKS98.node_lookup_later AspisRR.RoundKS23.node iv Q H v
          consistent budget _ v.1 (fun _ h => List.mem_of_mem_take h) (fun _ h => h)
          parent cs' hc').resolve_right coll
        have eq : cs' = cs := Option.some.inj (hlater.symm.trans hl)
        subst cs'
        refine ⟨?_, ?_⟩
        · simp only [BinMerkleTable.walk, walk, Option.bind_some, hc', Option.map_some, value]
        · intro b hb vb
          have nodeEq := parseNode_sound AspisRR.RoundKS23.node a cs pa
          have bn : Before v.1 b a := by
            rw [← nodeEq]
            unfold AspisRR.RoundKS23.node
            apply AspisRR.RoundKS60.child_before_nodeC iv H v.1 Q consistent budget bad
              (cs 0) (cs 1) slot b hb
              (by simpa only [AspisRR.RoundKS23.node] using (nodeEq.symm ▸ hr : Read v.1 (AspisRR.RoundKS23.node cs)))
            rw [vb, ← value]
            fin_cases slot <;> rfl
          exact before_trans v.1 bn (before a hr hv)

theorem nodeC_recover_cut {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (frame : Bytes) (j : Fin 5) (root : State) (read : Read v.1 frame)
    (pred : AspisRR.RoundKS60.nodeCTarget j frame = some root)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) :
    BinMerkleLeafRecovery.recover
      (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut v.1 frame))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 frame)) slots root =
    BinMerkleLeafRecovery.recover (nodes AspisRR.RoundKS23.node v.1)
      (leaves tag width v.1) slots root := by
  cases full : BinMerkleLeafRecovery.recover (nodes AspisRR.RoundKS23.node v.1)
      (leaves tag width v.1) slots root with
  | none =>
    cases cut : BinMerkleLeafRecovery.recover
        (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut v.1 frame))
        (leaves tag width (BinRawByteCutRecovery.cut v.1 frame)) slots root with
    | none => rfl
    | some data =>
      have h := (AspisRR.RoundKS98.recovery_later AspisRR.RoundKS23.node iv Q H v
        consistent budget _ v.1 (fun _ h => List.mem_of_mem_take h) (fun _ h => h)
        tag width slots root data cut).resolve_right coll
      rw [full] at h
      cases h
  | some data =>
    unfold BinMerkleLeafRecovery.recover at full ⊢
    cases hw : BinMerkleTable.walk (nodes AspisRR.RoundKS23.node v.1) slots root with
    | none => simp [hw] at full
    | some d =>
      obtain ⟨walk,before⟩ := nodeC_walk_cut iv Q H v consistent budget bad coll
        frame j root read pred slots d hw
      have leaf : BinMerkleLeafRecovery.lookupLeaf (leaves tag width v.1) d = some data := by
        simpa [hw] using full
      obtain ⟨a,ha,pa⟩ := mem_leaves.mp (BinMerkleLeafRecovery.lookupLeaf_mem leaf)
      have hr : Read v.1 a := List.mem_map.mpr ⟨(a,d),ha,rfl⟩
      have hv : H a = d := (consistent _ ha).symm
      have haCut := entry_in_cut H v.1 frame a consistent d (before a hr hv) hv
      obtain ⟨data',hc'⟩ := BinMerkleRecordedLog.lookupLeaf_exists
        (mem_leaves.mpr ⟨a,haCut,pa⟩ : (data,d) ∈ leaves tag width
          (BinRawByteCutRecovery.cut v.1 frame))
      have hlater := (AspisRR.RoundKS98.leaf_lookup_later iv Q H v consistent budget
        _ v.1 (fun _ h => List.mem_of_mem_take h) (fun _ h => h) tag width d data' hc').resolve_right coll
      have eq : data' = data := Option.some.inj (hlater.symm.trans leaf)
      subst data'
      rw [walk, Option.bind_some, hc']

#print axioms nodeC_walk_cut
#print axioms nodeC_recover_cut
end AspisRR.RoundKSP4
end
