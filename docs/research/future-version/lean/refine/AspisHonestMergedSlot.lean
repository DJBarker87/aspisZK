import AspisHonestSparseInPlace
import AspisHonestMergedOrder

/-! Forward join into the unchanged merged verifier. The three explicit byte
linkage premises are caller obligations, not acceptance or collision premises. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMergedSlot
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortFrozenOrder
open HonestSparseTree
attribute [local instance] Classical.propDecidable

theorem construct (H : Bytes → State) (preimage : Nat → Bytes) (kind : Fin 3) :
    ∃ slot : Bytes, slot.length = 32*AspisOneTx.mergedCapacity kind.val ∧
      ∀ p : Parsed,
      (∀ pos : Fin 22, leaf p kind.val pos.val =
        preimage (index HonestMergedOrder.queries kind.val pos.val)) →
      committedRoot p kind.val = layer H (fun i => H (preimage i)) 18 0 →
      slice p.wire (AspisOneTx.mergedStart kind.val)
        (32*AspisOneTx.mergedCapacity kind.val) = slot →
      (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries kind.val)).2 = true := by
  let is := (AspisOneTx.sortedAll HonestMergedOrder.queries kind.val).map
    (index HonestMergedOrder.queries kind.val)
  have shape := HonestMergedOrder.indices_shape kind.val
  have capacity : nodeCount 18 is ≤ AspisOneTx.mergedCapacity kind.val := by
    fin_cases kind
    · exact HonestSparseBudget.capacity296 is shape.2.2.1 shape.2.2.2.1 shape.2.1
    · exact HonestSparseBudget.capacity296 is shape.2.2.1 shape.2.2.2.1 shape.2.1
    · exact HonestSparseBudget.capacity254 is shape.1 shape.2.2.1 (shape.2.2.2.2 rfl) shape.2.1
  obtain ⟨slot,len,pad,run⟩ := HonestSparseInPlace.honest_padded H
    (fun i => H (preimage i)) is (AspisOneTx.mergedCapacity kind.val)
    shape.1 shape.2.2.1 shape.2.2.2.1 shape.2.1 capacity
  refine ⟨slot,len,?_⟩
  intro p leaves root wire
  have hash := HonestSparseLeaves.hashLeaves_forward H p HonestMergedOrder.queries kind.val
    (AspisOneTx.sortedAll HonestMergedOrder.queries kind.val) [] shape.2.2.1 (by simp)
  have live_eq : (AspisOneTx.sortedAll HonestMergedOrder.queries kind.val).map
      (fun pos => (index HonestMergedOrder.queries kind.val pos, H (leaf p kind.val pos))) =
      live (fun i => H (preimage i)) is := by
    simp only [live, is, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro pos hp
    have bound : pos < 22 := by
      rw [HonestMergedOrder.frozen_order] at hp
      exact List.mem_range.mp hp
    rw [leaves ⟨pos,bound⟩]
  simp only [List.reverse_nil, List.nil_append, live_eq] at hash
  have formed : AspisOneTx.wellFormedB 22 ((live (fun i => H (preimage i)) is).map Prod.fst) := by
    rw [live_indices]
    exact ⟨shape.1,shape.2.1,shape.2.2.1,shape.2.2.2.1⟩
  rw [live_indices] at formed
  simp only [AspisOneTx.verifyMerged, AspisOneTx.slotB, eval_bind, hash]
  simp only [AspisOneTx.tailB, if_pos formed, live_indices, wire,
    if_pos (And.intro capacity (And.intro len pad)), root]
  exact run

#print axioms construct
end AspisRefine.HonestMergedSlot
