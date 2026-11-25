import AspisRRKS77Recovery
import AspisRRKS68Chain

/-! Invert arbitrary successful nodeC recovery, including unselected coordinates. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkle32Leaf
open AspisR1.BinMerkleLeafRecovery AspisR1.BinMerkleRecordedLog

 theorem walk_witness_nodeC (H : Bytes → State) (log : Log)
    (consistent : ∀ e ∈ log, e.2 = H e.1) (slots : List (Fin 2)) (root digest : State)
    (found : BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
      slots root = some digest) :
    ∃ path : Path slots, AspisRR.RoundKS23.fold path digest H = root ∧
      ∀ a ∈ AspisRR.RoundKS23.trace path digest H, Read log a := by
  induction slots generalizing digest with
  | nil =>
    have eq : root = digest := Option.some.inj found
    exact ⟨.nil, eq.symm, by simp [AspisRR.RoundKS23.trace]⟩
  | cons slot slots ih =>
    change (BinMerkleTable.walk _ slots root).bind
      (fun parent => (BinMerkleTable.lookup _ parent).map fun cs => cs slot) = some digest at found
    cases hw : BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
        slots root with
    | none => simp only [hw, Option.bind_none, reduceCtorEq] at found
    | some parent =>
      cases hl : BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) parent with
      | none => simp only [hw, Option.bind_some, hl, Option.map_none, reduceCtorEq] at found
      | some cs =>
        have hd : cs slot = digest := by simpa only [hw, Option.bind_some, hl, Option.map_some, Option.some.injEq] using found
        obtain ⟨a, mem, parse⟩ := AspisRR.RoundKS62.mem_nodes.mp (BinMerkleTable.lookup_mem hl)
        have addr := AspisRR.RoundKS62.parseNode_sound _ _ _ parse
        have hp : H (AspisRR.RoundKS23.node cs) = parent := by
          rw [addr]
          exact (consistent _ mem).symm
        have fill : fillChild slot cs digest = cs := by
          funext j
          by_cases eq : j = slot
          · subst j; simp only [fillChild, ↓reduceIte, hd]
          · simp only [fillChild, eq, ↓reduceIte]
        obtain ⟨path, fold, reads⟩ := ih parent hw
        refine ⟨.cons cs path, ?_, ?_⟩
        · simpa only [AspisRR.RoundKS23.fold, fill, hp] using fold
        · intro b hb
          simp only [AspisRR.RoundKS23.trace, fill, hp, List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact List.mem_map.mpr ⟨(a, parent), mem, addr.symm⟩
          · exact reads b hb

 theorem recover_witness_nodeC (H : Bytes → State) (log : Log)
    (consistent : ∀ e ∈ log, e.2 = H e.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (packed salt : Bytes)
    (found : recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
      (leaves tag width log) slots root = some (packed, salt)) :
    packed.length = width ∧ salt.length = 32 ∧
      ∃ path : Path slots,
        AspisRR.RoundKS23.fold path (H (leafInput tag packed salt)) H = root ∧
        ∀ a ∈ leafInput tag packed salt ::
          AspisRR.RoundKS23.trace path (H (leafInput tag packed salt)) H, Read log a := by
  unfold recover at found
  cases hw : BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) slots root with
  | none => simp only [hw, Option.bind_none, reduceCtorEq] at found
  | some digest =>
    have hl : lookupLeaf (leaves tag width log) digest = some (packed, salt) := by
      simpa only [hw, Option.bind_some] using found
    obtain ⟨a, mem, parse⟩ := mem_leaves.mp (lookupLeaf_mem hl)
    obtain ⟨hwid, hsalt, addr⟩ := BinMerkleLeafCodec.parse_sound tag width a (packed, salt) parse
    have hash : H (leafInput tag packed salt) = digest := by
      rw [addr]
      exact (consistent _ mem).symm
    obtain ⟨path, fold, reads⟩ := walk_witness_nodeC H log consistent slots root digest hw
    refine ⟨hwid, hsalt, path, ?_, ?_⟩
    · rw [hash]; exact fold
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_map.mpr ⟨(a, digest), mem, addr.symm⟩
      · rw [hash] at hb
        exact reads b hb

#print axioms walk_witness_nodeC
#print axioms recover_witness_nodeC
end AspisRR.RoundKSC4
end
