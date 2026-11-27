import AspisMerklePingPong

/-! All eighteen emitted levels and the successful byte cursor's exact unit. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

theorem all_levels_model (H : Oracle) (idx : Indices) (val other : Digests)
    (n : Usize) (slot : Slice U8) (bound : n.val ≤ 22)
    (ordered : ((livePrefix idx val n.val).map Prod.fst).Pairwise (· < ·)) :
    match (eval H (runLevels 18 (livePrefix idx val n.val) (slot.val.map byteOf))).2 with
    | none => ∃ idx' val' n' used,
        aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
          (dig H) () idx val n slot other 0#usize false 0#i32 = .ok (idx',val',n',used,true)
    | some (out,remaining) => ∃ idx' val' n' used,
        aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
          (dig H) () idx val n slot other 0#usize false 0#i32 = .ok (idx',val',n',used,false) ∧
        livePrefix idx' val' n'.val = out ∧ n'.val = out.length ∧ n'.val ≤ 22 ∧
        used.val ≤ slot.val.length ∧
        used.val = 32 * nodeCount 18 ((livePrefix idx val n.val).map Prod.fst) ∧
        remaining = (slot.val.map byteOf).drop used.val := by
  have traversal := pairs_loop_model 9 H idx val other n slot 0#usize 0#i32
    (by decide) (by simp) bound (by simp) ordered
  simp only [show 2*9 = 18 by rfl, show (0#usize).val = 0 by rfl, List.drop_zero] at traversal
  cases outcome : (eval H (runLevels 18 (livePrefix idx val n.val) (slot.val.map byteOf))).2 with
  | none =>
    rw [outcome] at traversal
    exact traversal
  | some result =>
    rcases result with ⟨out,remaining⟩
    rw [outcome] at traversal
    obtain ⟨idx',val',n',used,sourceEq,prefixEq,lengthEq,bound',cursor,bytesEq⟩ := traversal
    have accounting := runLevels_exact_bytes 18 H (livePrefix idx val n.val)
      (slot.val.map byteOf) out remaining outcome
    rw [bytesEq, List.length_drop, List.length_map] at accounting
    refine ⟨idx',val',n',used,sourceEq,prefixEq,lengthEq,bound',cursor,?_,bytesEq⟩
    omega

#print axioms all_levels_model
end AspisRefine.Merkle
end
