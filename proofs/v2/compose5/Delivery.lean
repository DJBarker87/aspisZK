import compose5.Sysvar
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture
open AspisV2Pool.pair_forest AspisV2Pool.aspis_statement.pool_v1.delivery_digest
open core.slice.index

def body : Array U8 400#usize :=
  Array.from ((data18.val.drop 75).take 400)
    (by rw [List.length_take,List.length_drop,Array.property]; rfl)

theorem segment {i j : Usize} {x : Slice U8} (a : i ≤ j) (b : j ≤ 1573#usize)
    (z : (data18.val.drop i.val).take (j.val-i.val) = x.val) :
    part data18.to_slice i j = .ok x := by
  have le : j.val ≤ data18.to_slice.length := by
    change j.val ≤ data18.to_slice.val.length
    rw [Array.val_to_slice,Array.property]; exact b
  unfold part core.slice.index.Slice.index SliceIndexRangeUsizeSlice SliceIndexRangeUsizeSlice.index
  simp only [le,a,true_and,↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  rw [Slice.from_val,List.slice,Array.val_to_slice,z]

theorem currentID : part data18.to_slice 1104#usize 1136#usize = .ok program.to_slice := by
  apply segment (by decide) (by decide)
  unfold data18
  rw [Array.from_val,Array.val_to_slice]
  simp only [List.append_assoc]
  rfl

theorem priorID : part data18.to_slice 41#usize 73#usize = .ok POOL_V1_DELIVERY_CARRIER_PROGRAM.to_slice := by
  apply segment (by decide) (by decide)
  unfold POOL_V1_DELIVERY_CARRIER_PROGRAM data18
  rw [Array.from_val,Array.val_to_slice]
  simp only [List.append_assoc]
  rfl

theorem fullBody : part data18.to_slice 75#usize 475#usize = .ok body.to_slice := by
  apply segment (by decide) (by decide)
  rw [Array.val_to_slice,body,Array.from_val]
  rfl

theorem notDifferent (x : Slice U8) :
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
      x x = .ok false := by
  change (do let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x x
             Result.ok (decide (¬ b = true))) = Result.ok false
  simp only [sliceEqual,bind_ok,not_true_eq_false,decide_false]

theorem allBytes {n} (x : Array U8 n) :
    core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeFullSlice U8)) x () =
      .ok x.to_slice := by rfl

theorem magic : core.slice.index.Slice.index (SliceIndexRangeToUsizeSlice U8)
    body.to_slice {«end» := 4#usize} = .ok POOL_V1_DELIVERY_CARRIER_MAGIC.to_slice := by
  have le : (4#usize).val ≤ body.to_slice.length := by
    change (4#usize).val ≤ body.to_slice.val.length
    rw [Array.val_to_slice,Array.property]; decide
  unfold core.slice.index.Slice.index SliceIndexRangeToUsizeSlice SliceIndexRangeToUsizeSlice.index
  simp only [le,↓reduceIte]
  apply congrArg Result.ok
  apply (Slice.eq_iff _ _).mpr
  unfold POOL_V1_DELIVERY_CARRIER_MAGIC body data18
  simp only [Slice.from_val,List.slice,Array.val_to_slice,Array.from_val,List.append_assoc]
  rfl

theorem sub (x y z : Usize) (e : x.val = z.val+y.val) : Usize.wrapping_sub x y = z := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_sub_val_eq]
  have b := UScalar.hSize y
  rw [show x.val + (UScalar.size .Usize - y.val) = z.val + UScalar.size .Usize by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (UScalar.hSize z)]

#print axioms currentID
end V2.Compose.Step3.Capture
