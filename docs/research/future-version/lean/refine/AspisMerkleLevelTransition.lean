import AspisMerkleLevelHeadBuffers

/-! One actual emitted step advances the existing runLevel head equation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

/-- An output relation, proved below; it is never an assumed input contract. -/
def levelStepRelation (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ w i : Usize) (index : U32) (flow : LevelFlow) : Prop :=
  match flow with
  | .done r => r.1 = none ∧
      levelHead H (pendingLive idx cur n.val i.val index) ((slot.val.map byteOf).drop at_.val) = none
  | .cont (idx', nxt', at', w', i', carried') =>
    ∃ (parent : Nat × State) (tail : Live) (remaining : Bytes),
      levelHead H (pendingLive idx cur n.val i.val index) ((slot.val.map byteOf).drop at_.val) =
        some (parent, tail, remaining) ∧
      livePrefix idx' nxt' w'.val = livePrefix idx nxt w.val ++ [parent] ∧
      pendingLive idx' cur n.val i'.val carried' = tail ∧
      remaining = (slot.val.map byteOf).drop at'.val ∧
      w'.val = w.val+1 ∧ w'.val ≤ i'.val ∧ i'.val ≤ n.val ∧ i.val < i'.val ∧
      at'.val ≤ slot.val.length

theorem level_body_model_step (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (bound : n.val ≤ 22) (active : i.val < n.val)
    (cursor : at_.val ≤ slot.val.length)
    (ordered : ((pendingLive idx cur n.val i.val index).map Prod.fst).Pairwise (· < ·)) :
    ∃ flow,
      aspis_r1_cost_probe.multiproof.merged_level_loop.body
        (dig H) () cur n slot
        (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) idx nxt at_ w i index =
        .ok flow ∧ levelStepRelation H idx cur nxt n slot at_ w i index flow := by
  have iw : w.val < 22 := by omega
  have h1 := read_step_no_wrap i n active
  have hw := level_width_no_wrap w iw
  have headEq := levelHead_pending H idx cur n.val i.val index
    ((slot.val.map byteOf).drop at_.val) active ordered
  by_cases both : occupied idx n.val i.val index
  · have pairActive := both.1
    have h2 := pair_step_no_wrap i n pairActive
    refine ⟨_, level_body_paired H idx cur nxt n slot at_ w i index width bound both.1 both.2, ?_⟩
    simp only [levelStepRelation]
    refine ⟨(index.val/2, stateOf (parentDigest H cur.val[i.val]! cur.val[i.val+1]!)),
      bufferRange idx cur (i.val+2) (n.val-(i.val+2)),
      (slot.val.map byteOf).drop at_.val, ?_, ?_, ?_, rfl, ?_⟩
    · simpa only [if_pos both] using headEq
    · simpa only [putIndex, putDigest, hw, parent_index_val] using
        livePrefix_append idx nxt w.val (U32.wrapping_shr index 1#u32)
          (parentDigest H cur.val[i.val]! cur.val[i.val+1]!) iw
    · simpa only [putIndex, h2] using pendingLive_write_next idx cur n.val
        (i.val+2) w.val (U32.wrapping_shr index 1#u32) (by omega)
    · simp only [hw, h2]
      exact ⟨by trivial, by omega, by omega, by omega, cursor⟩
  · have unpaired : i.val+1 < n.val → idx.val[i.val+1]! ≠ index ^^^ 1#u32 := by
      intro more eq; exact both ⟨more,eq⟩
    have body := level_body_unpaired H idx cur nxt n slot at_ w i index width bound active unpaired
    by_cases enough : at_.val+32 ≤ slot.val.length
    · have read : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
          slot {start := at_, «end» := Usize.wrapping_add at_ 32#usize} =
          .ok (some (siblingSlice slot at_.val)) := by
        rw [sibling_get_exact, if_pos enough]
      have ha := sibling_read_no_wrap slot at_ (siblingSlice slot at_.val) read
      rw [if_pos enough] at body
      refine ⟨_, body, ?_⟩
      simp only [levelStepRelation]
      let pd := if index &&& 1#u32 = 0#u32 then
          hashSlices H (Array.to_slice cur.val[i.val]!) (siblingSlice slot at_.val)
        else hashSlices H (siblingSlice slot at_.val) (Array.to_slice cur.val[i.val]!)
      refine ⟨(index.val/2, stateOf pd), bufferRange idx cur (i.val+1) (n.val-(i.val+1)),
        (slot.val.map byteOf).drop (at_.val+32), ?_, ?_, ?_, ?_, ?_⟩
      · rw [headEq, if_neg both]
        simp only [decode_sibling, dif_pos enough]
        by_cases even : index &&& 1#u32 = 0#u32
        · simp [pd, even, (index_even index).mp even, hashSlices_sibling_right H _ slot _ enough,
            parentDigest, stateOf_bytesOf]
        · have odd : index.val % 2 ≠ 0 := fun h => even ((index_even index).mpr h)
          simp [pd, even, odd, hashSlices_sibling_left H _ slot _ enough,
            parentDigest, stateOf_bytesOf]
      · simpa only [putIndex, putDigest, hw, parent_index_val, pd] using
          livePrefix_append idx nxt w.val (U32.wrapping_shr index 1#u32) pd iw
      · simpa only [putIndex, h1] using pendingLive_write_next idx cur n.val
          (i.val+1) w.val (U32.wrapping_shr index 1#u32) (by omega)
      · simp [List.drop_drop, ha.1, Nat.add_comm]
      · simp only [hw, h1, ha.1]
        exact ⟨by trivial, by omega, by omega, by omega, enough⟩
    · rw [if_neg enough] at body
      refine ⟨_, body, rfl, ?_⟩
      rw [headEq, if_neg both]
      simp [decode_sibling, enough]

#print axioms level_body_model_step
end AspisRefine.Merkle
end
