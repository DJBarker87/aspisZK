import AcceptedTranscript
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_types

def SliceSizes (c : CanonicalPublicSlices) :=
  c.pay_bytes.val.length = 316 ∧ c.live_tree_bytes.val.length = 848 ∧
  c.afterstate_bytes.val.length = 848

def total (c : CanonicalPublicSlices) :=
  let i := Usize.wrapping_add 8#usize (Slice.len c.pay_bytes)
  let j := Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_add i 1#usize) 8#usize) 8#usize
  UScalar.cast .U32 (Usize.wrapping_add (Usize.wrapping_add j (Slice.len c.live_tree_bytes))
    (Slice.len c.afterstate_bytes))

theorem total_length {c : CanonicalPublicSlices} (e : SliceSizes c) : total c = 2037#u32 := by
  rw [total,show Slice.len c.pay_bytes = 316#usize from UScalar.val_eq_imp _ _ e.1,
    show Slice.len c.live_tree_bytes = 848#usize from UScalar.val_eq_imp _ _ e.2.1,
    show Slice.len c.afterstate_bytes = 848#usize from UScalar.val_eq_imp _ _ e.2.2,
    usize_wrapping_add_eq 8#usize 316#usize 324#usize rfl,
    usize_wrapping_add_eq 324#usize 1#usize 325#usize rfl,
    usize_wrapping_add_eq 325#usize 8#usize 333#usize rfl,
    usize_wrapping_add_eq 333#usize 8#usize 341#usize rfl,
    usize_wrapping_add_eq 341#usize 848#usize 1189#usize rfl,
    usize_wrapping_add_eq 1189#usize 848#usize 2037#usize rfl]
  apply UScalar.val_eq_imp
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ 2037#usize (by decide)

def identifier : Array U8 8#usize :=
  Array.make 8#usize [65#u8,83#u8,70#u8,50#u8,52#u8,86#u8,48#u8,49#u8]

def laneBytes (pub : PairForestTerminalStatement24) :=
  [pub.transition.output_lane] ++ (core.num.U64.to_le_bytes pub.transition.checkpoint_sequence).val ++
    (core.num.U64.to_le_bytes pub.transition.live_snapshot.sequence).val

def supplied (pub : PairForestTerminalStatement24) (c : CanonicalPublicSlices) :=
  bytes identifier.val ++ bytes c.pay_bytes.val ++ bytes (laneBytes pub) ++
    bytes c.live_tree_bytes.val ++ bytes c.afterstate_bytes.val

theorem supplied_length (pub : PairForestTerminalStatement24) {c : CanonicalPublicSlices}
    (e : SliceSizes c) : (supplied pub c).length = 2037 := by
  simp [supplied,bytes_length,laneBytes,e.1,e.2.1,e.2.2]

theorem write_prefix {n : Usize} (x : Array U8 n) (i j : Usize) (y : Slice U8)
    (p : List U8) (eq : x.val.take i.val = p)
    (le : i.val + y.val.length = j.val) (lt : j.val ≤ n.val) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) x {start := i,«end» := j}
        = Result.ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a y = Result.ok y ∧
      (back y).val.take j.val = p ++ y.val := by
  have sub : j.val - i.val = y.val.length := by omega
  have size : (x.val.take i.val).length = i.val := by simp; omega
  simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,core.slice.Slice.copy_from_slice,
    Slice.len,Slice.length,List.slice,show i.val ≤ j.val by omega,lt,sub]
  have small : y.val.length ≤ n.val - i.val := by omega
  have sl : p.length = i.val := by rw [← eq,size]
  simp [List.setSlice!,List.take_append,sub,eq,sl,small,
    List.take_of_length_le (show p.length ≤ j.val by omega)]

#print axioms total_length
#print axioms supplied_length
#print axioms write_prefix
end
end V2.Refine
