import compose6.PWrite
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace V2.Compose.Codec.P
open Aeneas Aeneas.Std
open AspisV2Pool AspisV2Pool.aspis_statement.pool_v1.f5w24_types

/-- Symbolic layout of `PairForestLaneState24.encode`: an 80-byte header
followed by the 848-byte `IncrementalMerkleTree24.encode` output. -/
def laneHeaderBytes (self : PairForestLaneState24) : List U8 :=
  MAGIC_LANE_24.val ++ [LANE_ACCOUNT_24_VERSION, self.lane_id, self.bump] ++
    List.replicate 29 0#u8 ++ self.master.val ++ List.replicate 8 0#u8

private theorem laneHeaderBytes_length (self : PairForestLaneState24) :
    (laneHeaderBytes self).length = 80 := by
  simp only [laneHeaderBytes, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, Array.property]
  rfl

private theorem array_index_mut_range {n : Usize} (a : Array U8 n) (lo hi : Usize)
    (src : Slice U8) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ n.val)
    (hlen : src.val.length = hi.val - lo.val) :
    ∃ dst back,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) a { start := lo, «end» := hi } =
        .ok (dst, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = .ok src ∧
      (back src).val = a.val.take lo.val ++ src.val ++ a.val.drop hi.val := by
  have ok1 : lo ≤ hi := hlo
  have ok2 : hi.val ≤ a.to_slice.length := by
    change hi.val ≤ a.to_slice.val.length
    rw [Array.val_to_slice, Array.property]; exact hhi
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    ok1, ok2, and_self, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · unfold core.slice.Slice.copy_from_slice
    apply ite_eq_left
    apply UScalar.val_eq_imp
    simp only [Slice.len_val, Slice.length, Slice.from_val, List.slice,
      List.length_take, List.length_drop, Array.val_to_slice, Array.property]
    omega
  · have hset : a.to_slice.val.setSlice! lo.val src.val = a.val.take lo.val ++ src.val ++ a.val.drop hi.val := by
      rw [Array.val_to_slice, List.setSlice!]
      have hmin : min src.val.length (a.val.length - lo.val) = src.val.length := by
        rw [Array.property]; omega
      rw [hmin, List.take_length, show lo.val + src.val.length = hi.val by omega]
    have hlenOut : (a.val.take lo.val ++ src.val ++ a.val.drop hi.val).length = n.val := by
      simp only [List.length_append, List.length_take, List.length_drop, Array.property]; omega
    simp only [Array.from_slice, Slice.from_val, hset, hlenOut, ↓reduceDIte, Array.from_val]

private theorem array_index_mut_from {n : Usize} (a : Array U8 n) (lo : Usize)
    (src : Slice U8) (hlo : lo.val ≤ n.val)
    (hlen : src.val.length = n.val - lo.val) :
    ∃ dst back,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := lo } =
        .ok (dst, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = .ok src ∧
      (back src).val = a.val.take lo.val ++ src.val := by
  have ok : lo.val ≤ a.to_slice.length := by
    change lo.val ≤ a.to_slice.val.length
    rw [Array.val_to_slice, Array.property]; exact hlo
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
    ok, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · unfold core.slice.Slice.copy_from_slice
    apply ite_eq_left
    apply UScalar.val_eq_imp
    simp only [Slice.len_val, Slice.length, Slice.from_val, Slice.drop,
      List.length_drop, Array.val_to_slice, Array.property]
    omega
  · have hset : a.to_slice.val.setSlice! lo.val src.val = a.val.take lo.val ++ src.val := by
      rw [Array.val_to_slice, List.setSlice!]
      have hmin : min src.val.length (a.val.length - lo.val) = src.val.length := by
        rw [Array.property]; omega
      have hdrop : lo.val + src.val.length = a.val.length := by rw [Array.property]; omega
      rw [hmin, List.take_length, hdrop, List.drop_length, List.append_nil]
    have hlenOut : (a.val.take lo.val ++ src.val).length = n.val := by
      simp only [List.length_append, List.length_take, Array.property]; omega
    simp only [Array.from_slice, Slice.from_val, hset, hlenOut, ↓reduceDIte, Array.from_val]

private theorem array_update_eq {n : Usize} (a : Array U8 n) (i : Usize) (v : U8)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = .ok a' ∧ a'.val = a.val.set i.val v := by
  have hlt : i.val < a.val.length := by rw [Array.property]; exact hi
  refine ⟨Array.from (a.val.set i.val v) (by rw [List.length_set, Array.property]), ?_, Array.from_val _ _⟩
  have hget : a[i]? = some (a.val[i.val]'hlt) := List.getElem?_eq_getElem hlt
  unfold Array.update
  rw [hget]

/-- Symbolic equation for `PairForestLaneState24.encode` from the tree encoding alone. -/
theorem encode_lane_of_tree (self : PairForestLaneState24) (treeBytes : Array U8 848#usize)
    (htree : IncrementalMerkleTree24.encode self.tree = .ok treeBytes) :
    PairForestLaneState24.encode self =
      .ok (Array.from (laneHeaderBytes self ++ treeBytes.val) (by
        rw [List.length_append, laneHeaderBytes_length, treeBytes.property]; rfl)) := by
  have hhdr : LANE_HEADER_24_BYTES = 80#usize := by unfold LANE_HEADER_24_BYTES; rfl
  let out0 : Array U8 928#usize := Array.repeat 928#usize 0#u8
  obtain ⟨s0, b0, h0, c0, e0⟩ := array_index_mut_range out0 0#usize 8#usize MAGIC_LANE_24.to_slice
    (by decide) (by decide) (by rw [Array.val_to_slice, MAGIC_LANE_24.property]; rfl)
  let out1 := b0 MAGIC_LANE_24.to_slice
  obtain ⟨out2, h2, e2⟩ := array_update_eq out1 8#usize LANE_ACCOUNT_24_VERSION (by decide)
  obtain ⟨out3, h3, e3⟩ := array_update_eq out2 9#usize self.lane_id (by decide)
  obtain ⟨out4, h4, e4⟩ := array_update_eq out3 10#usize self.bump (by decide)
  obtain ⟨s3, b1, h5, c5, e5⟩ := array_index_mut_range out4 40#usize 72#usize self.master.to_slice
    (by decide) (by decide) (by rw [Array.val_to_slice, self.master.property]; rfl)
  let out5 := b1 self.master.to_slice
  obtain ⟨s6, b2, h6, c6, e6⟩ := array_index_mut_from out5 80#usize treeBytes.to_slice
    (by decide) (by rw [Array.val_to_slice, treeBytes.property]; rfl)
  have h1val : out1.val = MAGIC_LANE_24.val ++ List.replicate 920 0#u8 := by
    rw [e0]; simp [out0, Array.repeat_val, Array.val_to_slice]
  have h4val : out4.val = MAGIC_LANE_24.val ++
      [LANE_ACCOUNT_24_VERSION, self.lane_id, self.bump] ++ List.replicate 917 0#u8 := by
    have hmlen : MAGIC_LANE_24.val.length = 8 := MAGIC_LANE_24.property
    have hrep : List.replicate 920 (0#u8) = 0#u8 :: 0#u8 :: 0#u8 :: List.replicate 917 (0#u8) := rfl
    rw [e4, e3, e2, h1val, hrep]
    change (((MAGIC_LANE_24.val ++ 0#u8 :: 0#u8 :: 0#u8 :: List.replicate 917 0#u8).set 8
      LANE_ACCOUNT_24_VERSION).set 9 self.lane_id).set 10 self.bump = _
    simp only [List.set_append, hmlen, show ¬ (8 < 8) by omega, show ¬ (9 < 8) by omega,
      show ¬ (10 < 8) by omega, ↓reduceIte, show 8 - 8 = 0 by omega, show 9 - 8 = 1 by omega,
      show 10 - 8 = 2 by omega, List.set_cons_zero, List.set_cons_succ, List.append_assoc,
      List.cons_append, List.nil_append]
  have h5take : out5.val.take 80 = laneHeaderBytes self := by
    have hpre : (MAGIC_LANE_24.val ++ [LANE_ACCOUNT_24_VERSION, self.lane_id, self.bump]).length = 11 := by
      rw [List.length_append, MAGIC_LANE_24.property]; rfl
    have h4take : out4.val.take 40 =
        MAGIC_LANE_24.val ++ [LANE_ACCOUNT_24_VERSION, self.lane_id, self.bump] ++ List.replicate 29 0#u8 := by
      rw [h4val, List.take_append, List.take_of_length_le (by omega), hpre, List.take_replicate]
      rfl
    have h4drop : out4.val.drop 72 = List.replicate 856 0#u8 := by
      rw [h4val, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpre,
        List.drop_replicate]
    rw [e5]
    simp only [UScalar.ofNatCore_val_eq, h4take, h4drop, Array.val_to_slice]
    have hl72 : ((MAGIC_LANE_24.val ++ [LANE_ACCOUNT_24_VERSION, self.lane_id, self.bump] ++
        List.replicate 29 0#u8) ++ self.master.val).length = 72 := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
        Array.property]; rfl
    rw [List.take_append, List.take_of_length_le (by omega), hl72, List.take_replicate]
    simp [laneHeaderBytes, List.append_assoc]
  unfold PairForestLaneState24.encode
  rw [hhdr]
  simp only [out0] at h0
  simp only [h0, h2, h3, h4, h5, h6, htree, c0, c5, c6, bind_ok, lift, out1, out5, Aeneas.Std.uncurry]
  apply congrArg Result.ok
  apply (Array.eq_iff _ _).mpr
  rw [e6, Array.from_val, Array.val_to_slice]
  exact congrArg (· ++ treeBytes.val) h5take

theorem writeLane : PairForestLaneState24.encode lane1 = .ok newLane := by
  rw [encode_lane_of_tree lane1 after writeTree]
  apply congrArg Result.ok
  apply (Array.eq_iff _ _).mpr
  rw [Array.from_val]
  have hhead : newLane.val.take 80 = laneHeaderBytes lane1 := by
    unfold laneHeaderBytes lane1 MAGIC_LANE_24 LANE_ACCOUNT_24_VERSION r8 newLane
    rfl
  have htail : newLane.val.drop 80 = after.val := by
    unfold newLane after
    rfl
  rw [← hhead, ← htail, List.take_append_drop]

#print axioms encode_lane_of_tree
#print axioms writeLane
end V2.Compose.Codec.P
