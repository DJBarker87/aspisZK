import AspisRRKS77Recovery

/-! Invert a nodeC recovery into a path and its actual recorded inputs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkle32Leaf
open AspisR1.BinMerkleTable AspisR1.BinMerkleRecordedLog

 theorem nodeC_walk_witness (H : Bytes → State) (log : Log)
    (consistent : ∀ e ∈ log, e.2 = H e.1) :
    ∀ {slots : List (Fin 2)} (root leaf : State),
      BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) slots root = some leaf →
      ∃ path : Path slots, AspisRR.RoundKS23.fold path leaf H = root ∧
        ∀ input ∈ AspisRR.RoundKS23.trace path leaf H, Read log input := by
  intro slots
  induction slots with
  | nil =>
    intro root leaf h
    simp only [BinMerkleTable.walk, Option.some.injEq] at h
    subst leaf
    exact ⟨.nil, rfl, by simp only [AspisRR.RoundKS23.trace, List.not_mem_nil, false_implies, implies_true]⟩
  | cons slot slots ih =>
    intro root leaf h
    cases hw : walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) slots root with
    | none => simp only [BinMerkleTable.walk, hw, Option.bind_none, reduceCtorEq] at h
    | some parent =>
      have hm : (lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) parent).map
          (fun cs => cs slot) = some leaf := by simpa only [BinMerkleTable.walk, hw, Option.bind_some] using h
      cases hl : lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) parent with
      | none => simp only [hl, Option.map_none, reduceCtorEq] at hm
      | some cs =>
        have value : cs slot = leaf := by simpa only [hl, Option.map_some, Option.some.injEq] using hm
        obtain ⟨a, entry, parse⟩ := AspisRR.RoundKS62.mem_nodes.mp (lookup_mem hl)
        have addr := AspisRR.RoundKS62.parseNode_sound _ _ _ parse
        have hash : H (AspisRR.RoundKS23.node cs) = parent := by
          rw [addr]
          exact (consistent _ entry).symm
        have nodeRead : Read log (AspisRR.RoundKS23.node cs) :=
          List.mem_map.mpr ⟨(a, parent), entry, addr.symm⟩
        obtain ⟨tail, fold, reads⟩ := ih root parent hw
        have fill : fillChild slot cs leaf = cs := by
          funext j
          by_cases eq : j = slot
          · subst j; simp [fillChild, value]
          · simp [fillChild, eq]
        refine ⟨.cons cs tail, ?_, ?_⟩
        · change AspisRR.RoundKS23.fold tail
            (H (AspisRR.RoundKS23.node (fillChild slot cs leaf))) H = root
          rw [fill, hash]
          exact fold
        · change ∀ input ∈ AspisRR.RoundKS23.node (fillChild slot cs leaf) ::
            AspisRR.RoundKS23.trace tail (H (AspisRR.RoundKS23.node (fillChild slot cs leaf))) H,
              Read log input
          rw [fill, hash]
          intro input mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact nodeRead
          · exact reads input mem

 theorem nodeC_recover_witness (H : Bytes → State) (log : Log)
    (consistent : ∀ e ∈ log, e.2 = H e.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2))
    (root : State) (packed salt : Bytes)
    (found : BinMerkleLeafRecovery.recover
      (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) (leaves tag width log)
      slots root = some (packed, salt)) :
    packed.length = width ∧ salt.length = 32 ∧
      ∃ path : Path slots,
        AspisRR.RoundKS23.fold path (H (leafInput tag packed salt)) H = root ∧
        ∀ input ∈ leafInput tag packed salt ::
          AspisRR.RoundKS23.trace path (H (leafInput tag packed salt)) H, Read log input := by
  unfold BinMerkleLeafRecovery.recover at found
  cases hw : walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) slots root with
  | none => simp only [hw, Option.bind_none, reduceCtorEq] at found
  | some digest =>
    have hl : BinMerkleLeafRecovery.lookupLeaf (leaves tag width log) digest = some (packed, salt) := by
      simpa only [hw, Option.bind_some] using found
    obtain ⟨a, mem, parse⟩ := mem_leaves.mp (BinMerkleLeafRecovery.lookupLeaf_mem hl)
    obtain ⟨hp, hs, addr⟩ := BinMerkleLeafCodec.parse_sound tag width a (packed, salt) parse
    have hash : H (leafInput tag packed salt) = digest := by
      rw [addr]
      exact (consistent _ mem).symm
    obtain ⟨path, fold, reads⟩ := nodeC_walk_witness H log consistent root digest hw
    refine ⟨hp, hs, path, ?_, ?_⟩
    · rw [hash]; exact fold
    · intro input hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact List.mem_map.mpr ⟨(a, digest), mem, addr.symm⟩
      · rw [hash] at hi
        exact reads input hi

#print axioms nodeC_walk_witness
#print axioms nodeC_recover_witness
end AspisRR.RoundKSW4
end
