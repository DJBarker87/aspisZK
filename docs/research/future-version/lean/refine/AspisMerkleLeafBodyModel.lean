import AspisMerkleLeafBody

/-! Join the source opening/hash/duplicate step to existing model preimages. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem openingSlice_model (proof : Slice U8) (p : Parsed) (pos : Nat)
    (wire : p.wire = proof.val.map byteOf) :
    (openingSlice proof pos).val.map byteOf = opening p pos := by
  simp [openingSlice, opening, slice, wire, List.map_take, List.map_drop]

theorem batchInput_opening_model (proof : Slice U8) (p : Parsed) (tree pos : Nat)
    (wire : p.wire = proof.val.map byteOf) :
    batchInput tree ((openingSlice proof pos).val.map byteOf) = leaf p tree pos := by
  rw [openingSlice_model proof p pos wire]
  exact batchInput_model p tree pos

/-- Actual active source step updates/rejects exactly the model accumulator,
with the existing model's leaf preimage and arbitrary oracle H. -/
theorem merged_tree_body_model_step (H : Oracle) (proof : Slice U8) (p : Parsed)
    (wire : p.wire = proof.val.map byteOf) (root : DigestBytes)
    (tree : Usize) (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues)
    (d : Usize) (index : U32) (pos : Usize) (position : pos.val < 22)
    (active : iter.i < iter.slice.val.length)
    (key : iter.slice.val[iter.i] = packKey index pos)
    (complete : 10055 + pos.val*832 + 832 ≤ proof.val.length)
    (capacity : d.val < 22) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
      (dig H) proof root tree () iter idx vals d ⦃ out =>
      match out with
      | .done r => r = .Err aspis_r1_cost_probe.verifier.Error.Merkle ∧
          leafAccStep index.val (H (leaf p tree.val pos.val))
            (livePrefix idx vals d.val) = none
      | .cont (iter', idx', vals', d') =>
          iter' = { iter with i := iter.i+1 } ∧ d'.val ≤ 22 ∧
          leafAccStep index.val (H (leaf p tree.val pos.val))
            (livePrefix idx vals d.val) = some (livePrefix idx' vals' d'.val) ⦄ := by
  rw [merged_tree_body_key H proof root tree iter idx vals d index pos position active key,
    if_pos complete, batchInput_opening_model proof p tree.val pos.val wire]
  apply spec_mono (leafInsertFlow_model { iter with i := iter.i+1 } idx vals d index
    (bytesOf (H (leaf p tree.val pos.val))) capacity)
  intro out hout
  cases out with
  | done r => simpa only [stateOf_bytesOf] using hout
  | cont state =>
    rcases state with ⟨it, is, vs, width⟩
    simpa only [stateOf_bytesOf] using hout

#print axioms openingSlice_model
#print axioms batchInput_opening_model
#print axioms merged_tree_body_model_step
end AspisRefine.Merkle
end
