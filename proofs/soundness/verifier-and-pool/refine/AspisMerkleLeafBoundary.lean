import AspisMerkleLeafLoopModel

/-! Initial key-list and zero-buffer boundary for the proved duplicate scan. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

theorem sourceLeafKey_val (q : Fin 22 → Fin 262144) (kind pos : Nat)
    (bound : pos < 22) : (sourceLeafKey q kind pos).val = modelKey q kind pos := by
  unfold sourceLeafKey
  rw [packKey_val _ _ (by change pos % 22 < 22; omega)]
  change index q kind pos * 256 + pos % 22 = modelKey q kind pos
  simp only [modelKey, Nat.mod_eq_of_lt bound]

theorem merged_keys_leafKeys (q : Fin 22 → Fin 262144) (kind : Nat) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys
      (queriesOf q) (decide (kind = 2)) ⦃ out =>
      out.val = (AspisOneTx.sortedAll q kind).map (sourceLeafKey q kind) ⦄ := by
  apply spec_mono (merged_keys_model q kind)
  intro out hout
  apply (List.map_inj_right (fun (a b : U64) h => UScalar.eq_of_val_eq h)).mp
  change out.val.map UScalar.val = _
  rw [hout]
  simp only [List.map_map]
  apply List.map_congr_left
  intro pos hp
  exact (sourceLeafKey_val q kind pos (by simpa [AspisOneTx.sortedAll] using hp)).symm

/-- Full emitted leaf scan, with initialized buffers and the actual model sort.
The terminal traversal remains verbatim source code, not a refinement premise. -/
theorem merged_tree_hashLeaves (H : Oracle) (proof : Slice U8) (p : Parsed)
    (q : Fin 22 → Fin 262144) (wire : p.wire = proof.val.map byteOf)
    (root : DigestBytes) (tree : Usize) (keys : Keys)
    (keylist : keys.val = (AspisOneTx.sortedAll q tree.val).map (sourceLeafKey q tree.val))
    (readable : 28359 ≤ proof.val.length) :
    match (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
    | none => aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree
        (dig H) proof keys root tree () = .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
    | some live => ∃ idx vals d, d.val ≤ 22 ∧ livePrefix idx vals d.val = live ∧
        aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree
          (dig H) proof keys root tree () = leafFinish H proof root tree idx vals d := by
  let is : LeafIndices := Array.repeat 22#usize 0#u32
  let vs : LeafValues := Array.repeat 22#usize (Array.repeat 32#usize 0#u8)
  let it : LeafIter := ⟨Slice.from keys.val (by scalar_tac), 0⟩
  have h := leaf_loop_hashLeaves H proof p q wire root tree (AspisOneTx.sortedAll q tree.val)
    it is vs 0#usize
    (by simpa [it] using keylist)
    (by intro pos hp; simpa [AspisOneTx.sortedAll] using hp)
    (by
      intro pos hp
      have hp' : pos < 22 := by simpa [AspisOneTx.sortedAll] using hp
      omega)
    (by simp [AspisOneTx.sortedAll])
  have hpref : livePrefix is vs (0#usize).val = [] := by
    change livePrefix is vs 0 = []
    rfl
  rw [hpref] at h
  simp only [List.reverse_nil] at h
  cases he : (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 <;>
    simp only [he] at h ⊢ <;>
    simpa only [aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok, is, vs, it] using h

theorem livePrefix_length (idx : LeafIndices) (vals : LeafValues) (n : Nat)
    (bound : n ≤ 22) : (livePrefix idx vals n).length = n := by
  simp [livePrefix, idx.property, vals.property, Nat.min_eq_left bound]

/-- Literal composition of the two emitted calls used at each tree boundary. -/
def keyTreeCall (H : Oracle) (proof : Slice U8) (q : Fin 22 → Fin 262144)
    (root : DigestBytes) (tree : Usize) : Result MerkleResult := do
  let keys ← aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys
    (queriesOf q) (decide (tree.val = 2))
  aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree (dig H) proof keys root tree ()

/-- Discharges the key-list premise using the actual emitted sorting call. -/
theorem keyTreeCall_hashLeaves (H : Oracle) (proof : Slice U8) (p : Parsed)
    (q : Fin 22 → Fin 262144) (wire : p.wire = proof.val.map byteOf)
    (root : DigestBytes) (tree : Usize) (readable : 28359 ≤ proof.val.length) :
    match (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
    | none => keyTreeCall H proof q root tree = .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
    | some live => ∃ idx vals d, d.val = live.length ∧ d.val ≤ 22 ∧ livePrefix idx vals d.val = live ∧
        keyTreeCall H proof q root tree = leafFinish H proof root tree idx vals d := by
  obtain ⟨keys, hk, hlist⟩ := result_of_total _ _ (merged_keys_leafKeys q tree.val)
  have h := merged_tree_hashLeaves H proof p q wire root tree keys hlist readable
  unfold keyTreeCall
  rw [hk]
  simp only [Bind.bind, bind_ok]
  cases he : (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
  | none => simpa only [he] using h
  | some live =>
    simp only [he] at h ⊢
    obtain ⟨idx, vals, d, hd, hpref, hfinish⟩ := h
    refine ⟨idx, vals, d, ?_, hd, hpref, hfinish⟩
    have hlen := congrArg List.length hpref
    simpa only [livePrefix_length idx vals d.val hd] using hlen

#print axioms sourceLeafKey_val
#print axioms merged_keys_leafKeys
#print axioms merged_tree_hashLeaves
#print axioms livePrefix_length
#print axioms keyTreeCall_hashLeaves
end AspisRefine.Merkle
end
