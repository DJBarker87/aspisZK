import AspisMerkleLeafAccumulator
import AspisMerkleArrayEquality

/-! The duplicate/append suffix of the pinned emitted leaf-loop body. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.SourceDuplexStep
abbrev LeafIter := core.slice.iter.Iter U64
abbrev LeafIndices := Array U32 22#usize
abbrev LeafValues := Array DigestBytes 22#usize
abbrev LeafFlow := ControlFlow (LeafIter × LeafIndices × LeafValues × Usize)
  (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)

/-- Literal suffix after the source hashes the next opening. -/
def leafInsertFlow (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues)
    (d : Usize) (index : U32) (leaf : DigestBytes) : Result LeafFlow := do
  if d > 0#usize then
    let last ← lift (Usize.wrapping_sub d 1#usize)
    let previous ← Array.index_usize idx last
    if previous = index then
      let last ← lift (Usize.wrapping_sub d 1#usize)
      let a ← Array.index_usize vals last
      let differs ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a leaf
      if differs then
        .ok (.done (.Err aspis_r1_cost_probe.verifier.Error.Merkle))
      else .ok (.cont (iter,idx,vals,d))
    else
      let idx' ← Array.update idx d index
      let vals' ← Array.update vals d leaf
      let d' ← lift (Usize.wrapping_add d 1#usize)
      .ok (.cont (iter,idx',vals',d'))
  else
    let idx' ← Array.update idx d index
    let vals' ← Array.update vals d leaf
    let d' ← lift (Usize.wrapping_add d 1#usize)
    .ok (.cont (iter,idx',vals',d'))

/-- Exact factorisation of the pinned body; no hash/opening success is assumed. -/
theorem merged_tree_body_factor {H : Type} (digest : aspis_core.digest.Digest32 H)
    (proof : Slice U8) (root : DigestBytes) (tree : Usize) (hash : H)
    (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues) (d : Usize) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
      digest proof root tree hash iter idx vals d = (do
        let (key, next) ← core.slice.iter.IteratorSliceIter.next iter
        match key with
        | none =>
          let start ← aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset tree
          let tree' ← lift (Usize.wrapping_add tree 1#usize)
          let stop ← aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset tree'
          let nodes ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
            { start := start, «end» := stop }
          let (counted, _, _) ← aspis_r1_cost_probe.multiproof.verify_counting_merged
            digest hash root idx vals d nodes
          let result ← aspis_r1_cost_probe.verifier.candidate.merkle_verdict counted nodes
          .ok (.done result)
        | some key =>
          let high ← lift (U64.wrapping_shr key 8#u32)
          let index ← lift (UScalar.cast .U32 high)
          let low ← lift (key &&& 255#u64)
          let pos ← lift (UScalar.cast .Usize low)
          let opening ← aspis_r1_cost_probe.verifier.candidate.opening proof pos
          let leaf ← aspis_r1_cost_probe.verifier.candidate.batch_leaf digest hash tree opening
          leafInsertFlow next idx vals d index leaf) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
    leafInsertFlow
  rfl

def appendLeaf (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues)
    (d : Usize) (index : U32) (leaf : DigestBytes) : LeafFlow :=
  .cont (iter, Array.from (idx.val.set d.val index) (by simp [idx.property]),
    Array.from (vals.val.set d.val leaf) (by simp [vals.property]),
    Usize.wrapping_add d 1#usize)

theorem leafInsertFlow_exact (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues)
    (d : Usize) (index : U32) (leaf : DigestBytes) (bound : d.val < 22) :
    leafInsertFlow iter idx vals d index leaf
      ⦃ out => out =
        if d.val = 0 then appendLeaf iter idx vals d index leaf
        else if idx.val[d.val-1]! = index then
          if vals.val[d.val-1]! = leaf then .cont (iter,idx,vals,d)
          else .done (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
        else appendLeaf iter idx vals d index leaf ⦄ := by
  unfold leafInsertFlow
  by_cases hz : d.val = 0
  · simp [hz, Array.update, idx.property, vals.property, lift, appendLeaf]
  · have positive : 0 < d.val := by omega
    have hs := insertion_decrement d positive
    have guard : (d > 0#usize) = True := by simp [UScalar.lt_equiv, positive]
    simp only [guard, ↓reduceIte]
    simp only [lift, bind_ok]
    simp [Array.index_usize, hs, show d.val-1 < 22 by omega,
      idx.property, vals.property, getElem!_pos, hz]
    split
    · apply spec_bind (byte_array_ne _ leaf)
      intro differs hd
      cases differs <;> simp_all
    · simp [Array.update, idx.property, vals.property, bound, lift, appendLeaf]

#print axioms merged_tree_body_factor
#print axioms leafInsertFlow_exact
end AspisRefine.Merkle
end
