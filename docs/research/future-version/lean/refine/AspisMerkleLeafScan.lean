import AspisMerkleResult

/-! Symbolic leaf scan, ending at the unchanged emitted traversal call. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

abbrev MerkleResult := core.result.Result Unit aspis_r1_cost_probe.verifier.Error

def leafFinish (H : Oracle) (proof : Slice U8) (root : DigestBytes)
    (tree : Usize) (idx : LeafIndices) (vals : LeafValues) (d : Usize) : Result MerkleResult := do
  let start ← aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset tree
  let tree' ← lift (Usize.wrapping_add tree 1#usize)
  let stop ← aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset tree'
  let nodes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    proof { start := start, «end» := stop }
  let (counted, _, _) ← aspis_r1_cost_probe.multiproof.verify_counting_merged
    (dig H) () root idx vals d nodes
  aspis_r1_cost_probe.verifier.candidate.merkle_verdict counted nodes

theorem leaf_loop_unfold (H : Oracle) (proof : Slice U8) (root : DigestBytes)
    (tree : Usize) (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues) (d : Usize) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
      (dig H) iter proof root tree () idx vals d = (do
        let flow ← aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
          (dig H) proof root tree () iter idx vals d
        match flow with
        | .done r => .ok r
        | .cont (it, is, vs, width) =>
          aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
            (dig H) it proof root tree () is vs width) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
  rw [loop]
  apply congrArg (fun k => Std.bind
    (aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
      (dig H) proof root tree () iter idx vals d) k)
  funext flow
  cases flow with
  | done r => rfl
  | cont state => rcases state with ⟨it, is, vs, width⟩; rfl

theorem leaf_body_finish (H : Oracle) (proof : Slice U8) (root : DigestBytes)
    (tree : Usize) (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues) (d : Usize)
    (finished : iter.slice.val.length ≤ iter.i) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
      (dig H) proof root tree () iter idx vals d = (do
        let result ← leafFinish H proof root tree idx vals d
        .ok (.done result)) := by
  rw [merged_tree_body_factor]
  have inactive : ¬ iter.i < iter.slice.len := by simpa using (show ¬ iter.i < iter.slice.val.length by omega)
  simp only [core.slice.iter.IteratorSliceIter.next, dif_neg inactive, bind_ok]
  change (do
    let start ← aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset tree
    let tree' ← lift (Usize.wrapping_add tree 1#usize)
    let stop ← aspis_r1_cost_probe.verifier.candidate.one_tx.format.slot_offset tree'
    let nodes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      proof { start := start, «end» := stop }
    let (counted, _, _) ← aspis_r1_cost_probe.multiproof.verify_counting_merged
      (dig H) () root idx vals d nodes
    let result ← aspis_r1_cost_probe.verifier.candidate.merkle_verdict counted nodes
    (Result.ok (ControlFlow.done result) : Result LeafFlow)) = _
  simp only [leafFinish, Bind.bind, Std.bind_assoc]
  congr 1

theorem leaf_loop_finish (H : Oracle) (proof : Slice U8) (root : DigestBytes)
    (tree : Usize) (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues) (d : Usize)
    (finished : iter.slice.val.length ≤ iter.i) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
      (dig H) iter proof root tree () idx vals d = leafFinish H proof root tree idx vals d := by
  rw [leaf_loop_unfold, leaf_body_finish H proof root tree iter idx vals d finished]
  simp [Bind.bind, Std.bind_assoc, Std.bind_pure]

def modelIndex (q : Fin 22 → Fin 262144) (kind pos : Nat) : U32 :=
  U32.ofNatCore (index q kind pos) (by
    have h := (q ⟨pos % 22, Nat.mod_lt _ (by omega)⟩).isLt
    unfold index
    split <;> dsimp only <;> simp only [UScalarTy.U32_numBits_eq] <;> omega)

def sourceLeafKey (q : Fin 22 → Fin 262144) (kind pos : Nat) : U64 :=
  packKey (modelIndex q kind pos) (Usize.ofNat (pos % 22) (by have h := Nat.mod_lt pos (by omega : 0 < 22); scalar_tac))

theorem leaf_body_width (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues)
    (d : Usize) (index : U32) (leaf : DigestBytes) (bound : d.val < 22) :
    leafInsertFlow iter idx vals d index leaf ⦃ flow =>
      match flow with
      | .done _ => True
      | .cont (_, _, _, width) => width.val ≤ d.val+1 ⦄ := by
  apply spec_mono (leafInsertFlow_exact iter idx vals d index leaf bound)
  intro flow hflow
  rw [hflow]
  have inc : (Usize.wrapping_add d 1#usize).val = d.val+1 := by
    rw [Usize.wrapping_add_val_eq]
    change (d.val+1) % UScalar.size .Usize = _
    have hs : 22 < UScalar.size .Usize := by simpa using (22#usize).hSize
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hz : d.val = 0
  · simp only [hz, ↓reduceIte, appendLeaf, inc]
    omega
  · simp only [hz, ↓reduceIte]
    by_cases hi : idx.val[d.val-1]! = index
    · simp only [hi, ↓reduceIte]
      by_cases hv : vals.val[d.val-1]! = leaf
      · simp only [hv, ↓reduceIte]; omega
      · simp only [hv, ↓reduceIte]
    · simp only [hi, ↓reduceIte, appendLeaf, inc]
      omega

#print axioms leaf_loop_unfold
#print axioms leaf_body_finish
#print axioms leaf_loop_finish
#print axioms leaf_body_width
end AspisRefine.Merkle
end
