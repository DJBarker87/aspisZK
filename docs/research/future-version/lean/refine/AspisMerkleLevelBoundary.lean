import AspisMerkleLevelLoop

/-! Initialize the symbolic invariant at the actual merged_level call. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

theorem bufferRange_prefix (idx : Indices) (cur : Digests) (n : Nat) (bound : n ≤ 22) :
    bufferRange idx cur 0 n = livePrefix idx cur n := by
  apply List.ext_getElem
  · simp [bufferRange, livePrefix, idx.property, cur.property, Nat.min_eq_left bound]
  · intro j hj hk
    have jn : j < n := by simpa [bufferRange] using hj
    have jb : j < 22 := by omega
    simp [bufferRange, livePrefix, List.getElem_zip, List.getElem_take,
      idx.property, cur.property, jn, jb, getElem!_pos]

theorem merged_level_loop_start (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) :
    aspis_r1_cost_probe.multiproof.merged_level (dig H) () idx cur nxt n slot at_ =
    aspis_r1_cost_probe.multiproof.merged_level_loop (dig H) () idx cur nxt n slot at_
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) 0#usize 0#usize
      (if 0 < n.val then idx.val[0]! else 0#u32) := by
  unfold aspis_r1_cost_probe.multiproof.merged_level
  by_cases positive : 0 < n.val <;>
    simp [UScalar.lt_equiv, positive, Array.index_usize, idx.property, getElem!_pos]

/-- One full actual level, with recomputed parent digests and exact remaining
node bytes. The input is the live prefix; the other buffer is arbitrary scratch. -/
theorem merged_level_model (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (bound : n.val ≤ 22)
    (cursor : at_.val ≤ slot.val.length)
    (ordered : ((livePrefix idx cur n.val).map Prod.fst).Pairwise (· < ·)) :
    match (eval H (runLevel n.val (livePrefix idx cur n.val)
        ((slot.val.map byteOf).drop at_.val))).2 with
    | none => ∃ idx' nxt', aspis_r1_cost_probe.multiproof.merged_level
        (dig H) () idx cur nxt n slot at_ = .ok (none,idx',nxt')
    | some (out,remaining) => ∃ idx' nxt' w at',
        aspis_r1_cost_probe.multiproof.merged_level
          (dig H) () idx cur nxt n slot at_ = .ok (some (w,at'),idx',nxt') ∧
        livePrefix idx' nxt' w.val = out ∧ w.val = out.length ∧ w.val ≤ 22 ∧
        at'.val ≤ slot.val.length ∧ remaining = (slot.val.map byteOf).drop at'.val := by
  let carried := if 0 < n.val then idx.val[0]! else 0#u32
  have init : pendingLive idx cur n.val 0 carried = livePrefix idx cur n.val := by
    by_cases positive : 0 < n.val
    · simp only [carried, if_pos positive]
      rw [pendingLive_range, Nat.sub_zero, bufferRange_prefix idx cur n.val bound]
    · have zero : n.val = 0 := by omega
      simp [pendingLive, carried, zero, livePrefix]
  have recursiveResult := level_loop_model n.val H idx cur nxt n slot at_ 0#usize 0#usize carried
    (by simp) (by simp) bound (by simp) cursor (by simpa only [show (0#usize).val = 0 by rfl, init] using ordered)
  rw [merged_level_loop_start]
  have empty : livePrefix idx nxt 0 = [] := by simp [livePrefix]
  cases outcome : (eval H (runLevel n.val (livePrefix idx cur n.val)
      ((slot.val.map byteOf).drop at_.val))).2 with
  | none =>
    simpa only [show (0#usize).val = 0 by rfl, init, empty,
      List.nil_append, Nat.zero_add, carried, outcome] using recursiveResult
  | some value =>
    rcases value with ⟨out,remaining⟩
    simpa only [show (0#usize).val = 0 by rfl, init, empty,
      List.nil_append, Nat.zero_add, carried, outcome] using recursiveResult

#print axioms bufferRange_prefix
#print axioms merged_level_loop_start
#print axioms merged_level_model
end AspisRefine.Merkle
end
