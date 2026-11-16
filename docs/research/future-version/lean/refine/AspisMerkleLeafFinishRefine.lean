import AspisMerkleRangeRead
import AspisMerkleSlotLayout
import AspisMerkleTailRefine

/-! The terminal source slot read, with complete-slot refinement and short panic. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

theorem leafFinish_slot (H : Oracle) (proof : Slice U8) (root : DigestBytes)
    (tree : Usize) (idx : Indices) (val : Digests) (n : Usize) (kindBound : tree.val ≤ 2) :
    leafFinish H proof root tree idx val n =
      if (layoutStop tree).val ≤ proof.val.length then
        countedVerdictCall H root idx val n
          (rangeSlice proof (layoutStart tree).val (layoutStop tree).val)
      else .fail .panic := by
  obtain ⟨start,stop,startEq,stopEq⟩ := source_slot_layout tree kindBound
  have ordered : (layoutStart tree).val ≤ (layoutStop tree).val := by omega
  unfold leafFinish
  rw [start]
  simp only [bind_ok,lift]
  rw [stop]
  simp only [bind_ok]
  rw [range_slice_read]
  simp only [ordered,true_and]
  by_cases available : (layoutStop tree).val ≤ proof.val.length
  · simp only [if_pos available,bind_ok,countedVerdictCall]
  · simp [available,Bind.bind,bind_fail]

theorem tailB_short_slot (H : Oracle) (proof : Slice U8) (p : Parsed)
    (wire : p.wire = proof.val.map byteOf) (tree : Usize) (live : Live)
    (kindBound : tree.val ≤ 2) (short : ¬ (layoutStop tree).val ≤ proof.val.length) :
    (eval H (AspisOneTx.tailB 22 (AspisOneTx.mergedCapacity tree.val)
      (AspisOneTx.mergedStart tree.val) p tree.val live)).2 = false := by
  obtain ⟨_,_,startEq,stopEq⟩ := source_slot_layout tree kindBound
  have positive : 0 < AspisOneTx.mergedCapacity tree.val := by
    rcases tree_cases tree kindBound with rfl | rfl | rfl <;>
      simp [AspisOneTx.mergedCapacity]
  have shortLength : (slice p.wire (AspisOneTx.mergedStart tree.val)
      (32*AspisOneTx.mergedCapacity tree.val)).length ≠ 32*AspisOneTx.mergedCapacity tree.val := by
    simp only [slice,wire,List.length_take,List.length_drop,List.length_map]
    omega
  unfold AspisOneTx.tailB
  by_cases good : AspisOneTx.wellFormedB 22 (live.map Prod.fst)
  · simp only [if_pos good,shortLength,and_false,false_and,↓reduceIte,eval]
  · simp only [if_neg good,eval]

theorem leafFinish_domain
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (proof : Slice U8) (p : Parsed) (wire : p.wire = proof.val.map byteOf)
    (tree : Usize) (idx : Indices) (val : Digests) (n : Usize)
    (kindBound : tree.val ≤ 2) (widthBound : n.val ≤ 22) :
    if (layoutStop tree).val ≤ proof.val.length then
      (leafFinish H proof (bytesOf (committedRoot p tree.val)) tree idx val n = .ok (.Ok ())) ↔
        (eval H (AspisOneTx.tailB 22 (AspisOneTx.mergedCapacity tree.val)
          (AspisOneTx.mergedStart tree.val) p tree.val (livePrefix idx val n.val))).2 = true
    else leafFinish H proof (bytesOf (committedRoot p tree.val)) tree idx val n = .fail .panic ∧
      (eval H (AspisOneTx.tailB 22 (AspisOneTx.mergedCapacity tree.val)
        (AspisOneTx.mergedStart tree.val) p tree.val (livePrefix idx val n.val))).2 = false := by
  obtain ⟨start,stop,startEq,stopEq⟩ := source_slot_layout tree kindBound
  have ordered : (layoutStart tree).val ≤ (layoutStop tree).val := by omega
  by_cases available : (layoutStop tree).val ≤ proof.val.length
  · simp only [if_pos available]
    rw [leafFinish_slot H proof _ tree idx val n kindBound,if_pos available]
    apply countedVerdictCall_tailB ContractAny H p tree.val
      (AspisOneTx.mergedCapacity tree.val) (AspisOneTx.mergedStart tree.val)
      idx val n _ widthBound
    · simp [rangeSlice,slice,wire,stopEq,startEq,List.map_take,List.map_drop]
    · rw [rangeSlice_length proof _ _ ordered available,stopEq]
      omega
  · simp only [if_neg available]
    constructor
    · rw [leafFinish_slot H proof _ tree idx val n kindBound,if_neg available]
    · exact tailB_short_slot H proof p wire tree (livePrefix idx val n.val) kindBound available

#print axioms leafFinish_slot
#print axioms tailB_short_slot
#print axioms leafFinish_domain
end AspisRefine.Merkle
end
