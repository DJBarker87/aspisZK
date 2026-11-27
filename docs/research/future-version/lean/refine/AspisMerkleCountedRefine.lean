import AspisMerkleCountedBoundary

/-! The actual counted multiproof call: malformed, short, root and byte count. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

theorem verify_counting_merged_model (H : Oracle) (root : DigestBytes)
    (idx : Indices) (val : Digests) (n : Usize) (slot : Slice U8) (bound : n.val ≤ 22) :
    if AspisOneTx.wellFormedB 22 ((livePrefix idx val n.val).map Prod.fst) then
      match (eval H (runLevels 18 (livePrefix idx val n.val) (slot.val.map byteOf))).2 with
      | none => ∃ idx' val',
          aspis_r1_cost_probe.multiproof.verify_counting_merged
            (dig H) () root idx val n slot = .ok (aspis_r1_cost_probe.multiproof.Counted.Short,idx',val')
      | some (out,remaining) => ∃ (idx' : Indices) (val' : Digests) (n' used : Usize),
          aspis_r1_cost_probe.multiproof.verify_counting_merged (dig H) () root idx val n slot =
            .ok (aspis_r1_cost_probe.multiproof.Counted.Done (rootMatches (stateOf root) out) used,idx',val') ∧
          livePrefix idx' val' n'.val = out ∧ n'.val = out.length ∧ n'.val ≤ 22 ∧
          used.val ≤ slot.val.length ∧
          used.val = 32 * nodeCount 18 ((livePrefix idx val n.val).map Prod.fst) ∧
          remaining = (slot.val.map byteOf).drop used.val
    else aspis_r1_cost_probe.multiproof.verify_counting_merged (dig H) () root idx val n slot =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Malformed,idx,val) := by
  rw [verify_counting_factor]
  by_cases zero : n = 0#usize
  · simp [zero, livePrefix, AspisOneTx.wellFormedB]
  · have nonzero : n.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (by simpa using h))
    have prefixEq := livePrefix_indices idx val n bound
    have validated := well_formed_merged_model (indicesPrefix idx n)
    rw [← prefixEq] at validated
    simp only [zero, ↓reduceIte, aspis_r1_cost_probe.multiproof.MAX_MERGED,
      UScalar.lt_equiv, show (22#usize).val = 22 by rfl, show ¬ 22 < n.val by omega]
    rw [indices_prefix_read idx n bound]
    simp only [bind_ok]
    rw [validated]
    simp only [bind_ok]
    by_cases good : AspisOneTx.wellFormedB 22 ((livePrefix idx val n.val).map Prod.fst)
    · simp only [good, decide_true, ↓reduceIte]
      have traversal := all_levels_model H idx val scratchDigests n slot bound good.2.2.1
      cases outcome : (eval H (runLevels 18 (livePrefix idx val n.val) (slot.val.map byteOf))).2 with
      | none =>
        rw [outcome] at traversal
        obtain ⟨idx',val',n',used,sourceEq⟩ := traversal
        refine ⟨idx',val',?_⟩
        simp [sourceEq, Bind.bind, bind_ok]
      | some result =>
        rcases result with ⟨out,remaining⟩
        simp only [outcome]
        rw [outcome] at traversal
        obtain ⟨idx',val',n',used,sourceEq,represented,lengthEq,bound',cursor,countEq,bytesEq⟩ := traversal
        refine ⟨idx',val',n',used,?_,represented,lengthEq,bound',cursor,countEq,bytesEq⟩
        simp only [sourceEq, bind_ok, Bool.false_eq_true, ↓reduceIte]
        simp only [Aeneas.Std.uncurry, Bool.false_eq_true, ↓reduceIte]
        rw [rootFinish_model root idx' val' n' used bound']
        rw [represented]
    · simp [good]

#print axioms verify_counting_merged_model
end AspisRefine.Merkle
end
