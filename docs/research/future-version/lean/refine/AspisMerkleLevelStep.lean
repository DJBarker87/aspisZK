import AspisMerkleSiblingDomain

/-! The occupied sibling branch, including the saved next index. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem fixed_read {α : Type} [Inhabited α] (a : Array α 22#usize)
    (i : Usize) (bound : i.val < 22) :
    Array.index_usize a i = .ok a.val[i.val]! := by
  simp [Array.index_usize, a.property, bound, getElem!_pos]

theorem fixed_mut {α : Type} [Inhabited α] (a : Array α 22#usize)
    (i : Usize) (bound : i.val < 22) :
    Array.index_mut_usize a i = .ok (a.val[i.val]!, Aeneas.Std.Array.set a i) := by
  simp only [Array.index_mut_usize, fixed_read a i bound, Bind.bind, bind_ok]

theorem fixed_update {α : Type} [Inhabited α] (a : Array α 22#usize)
    (i : Usize) (v : α) (bound : i.val < 22) :
    Array.update a i v = .ok (Aeneas.Std.Array.set a i v) := by
  simp [Array.update, a.property, bound, Aeneas.Std.Array.set]

def putIndex (idx : Indices) (w : Nat) (index : U32) : Indices :=
  Array.from (idx.val.set w index) (by simp [idx.property])
def putDigest (vals : Digests) (w : Nat) (value : DigestBytes) : Digests :=
  Array.from (vals.val.set w value) (by simp [vals.property])

def parentDigest (H : Oracle) (left right : DigestBytes) : DigestBytes :=
  bytesOf (H (AspisR1.BinMerkle32Path.nodeInput
    (AspisR1.OracleDecisionMultiTree.children (stateOf left) (stateOf right))))

theorem level_body_paired (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (bound : n.val ≤ 22) (active : i.val+1 < n.val)
    (sibling : idx.val[i.val+1]! = index ^^^ 1#u32) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) idx nxt at_ w i index =
      .ok (.cont (putIndex idx w.val (U32.wrapping_shr index 1#u32),
        putDigest nxt w.val (parentDigest H cur.val[i.val]! cur.val[i.val+1]!),
        at_, Usize.wrapping_add w 1#usize, Usize.wrapping_add i 2#usize,
        if i.val+2 < n.val then idx.val[i.val+2]! else 0#u32)) := by
  have hi : i.val < n.val := by omega
  have h1 := read_step_no_wrap i n hi
  have h2 := pair_step_no_wrap i n active
  have iw : w.val < 22 := by omega
  have ib : i.val < 22 := by omega
  have ib1 : i.val+1 < 22 := by omega
  have idxlen : idx.val.length = 22 := by simpa using idx.property
  have curlen : cur.val.length = 22 := by simpa using cur.property
  have nxtlen : nxt.val.length = 22 := by simpa using nxt.property
  unfold aspis_r1_cost_probe.multiproof.merged_level_loop.body
  simp only [UScalar.lt_equiv, hi, ↓reduceIte, lift, bind_ok, h1, active]
  have hs : i.val+1 < Usize.size := by
    have hs : 22 < Usize.size := by simpa using (22#usize).hSize
    omega
  have frame (a b : DigestBytes) : flatten (parentParts a b) =
      AspisR1.BinMerkle32Path.nodeInput
        (AspisR1.OracleDecisionMultiTree.children (stateOf a) (stateOf b)) := by
    simpa only [bytesOf_stateOf] using parent_frame (stateOf a) (stateOf b)
  dsimp only [parentParts] at frame
  by_cases more : i.val+2 < n.val
  all_goals
    simp (disch := (simp only [idx.property, cur.property, nxt.property]; omega)) [Array.index_usize, idx.property, ib1, getElem!_pos, sibling,
      cur.property, ib, Array.index_mut_usize, nxt.property, iw,
      Array.update, parentDigest, putIndex, putDigest, h2, h1,
      dig_into_total, Nat.mod_eq_of_lt hs, List.getElem?_eq_getElem,
      more, Aeneas.Std.Array.set,
      frame]
  all_goals simp_all [getElem!_pos, List.getElem?_eq_getElem, Aeneas.Std.Array.set]
  all_goals simp (disch := omega) [List.getElem?_eq_getElem, getElem!_pos, Aeneas.Std.Array.set]


def nodeSlices (left right : Slice U8) : Parts :=
  Array.to_slice (Array.make 4#usize [
    Array.to_slice (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG]),
    left, Array.to_slice (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]), right])

def hashSlices (H : Oracle) (left right : Slice U8) : DigestBytes :=
  bytesOf (H (flatten (nodeSlices left right)))

theorem level_body_unpaired (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (w i : Usize) (index : U32)
    (width : w.val ≤ i.val) (bound : n.val ≤ 22) (active : i.val < n.val)
    (unpaired : i.val+1 < n.val → idx.val[i.val+1]! ≠ index ^^^ 1#u32) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_TAG])
      (Array.make 1#usize [aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP]) idx nxt at_ w i index =
      if at_.val+32 ≤ slot.val.length then
        .ok (.cont (putIndex idx w.val (U32.wrapping_shr index 1#u32),
          putDigest nxt w.val (if index &&& 1#u32 = 0#u32 then
            hashSlices H (Array.to_slice cur.val[i.val]!) (siblingSlice slot at_.val)
            else hashSlices H (siblingSlice slot at_.val) (Array.to_slice cur.val[i.val]!)),
          Usize.wrapping_add at_ 32#usize, Usize.wrapping_add w 1#usize,
          Usize.wrapping_add i 1#usize,
          if i.val+1 < n.val then idx.val[i.val+1]! else 0#u32))
      else .ok (.done (none, idx, nxt)) := by
  have h1 := read_step_no_wrap i n active
  have iw : w.val < 22 := by omega
  have ib : i.val < 22 := by omega
  have hs : i.val+1 < Usize.size := by
    have hs : 22 < Usize.size := by simpa using (22#usize).hSize
    omega
  have idxlen : idx.val.length = 22 := by simpa using idx.property
  have curlen : cur.val.length = 22 := by simpa using cur.property
  have nxtlen : nxt.val.length = 22 := by simpa using nxt.property
  unfold aspis_r1_cost_probe.multiproof.merged_level_loop.body
  simp only [UScalar.lt_equiv, active, ↓reduceIte, lift, bind_ok, h1]
  by_cases more : i.val+1 < n.val <;>
    by_cases enough : at_.val+32 ≤ slot.val.length <;>
    by_cases even : index &&& 1#u32 = 0#u32
  all_goals
    simp (disch := omega) only [fixed_read, fixed_mut, fixed_update,
      Bind.bind, lift, bind_ok, h1, UScalar.lt_equiv, more, ↓reduceIte, unpaired,
      sibling_get_exact, enough, even, putIndex, putDigest, hashSlices, nodeSlices,
      dig_into_total, Aeneas.Std.Array.set]
  all_goals erw [Aeneas.Std.bind_ok]
  all_goals rfl

#print axioms fixed_read
#print axioms fixed_mut
#print axioms fixed_update
#print axioms level_body_paired
#print axioms level_body_unpaired
end AspisRefine.Merkle
end
