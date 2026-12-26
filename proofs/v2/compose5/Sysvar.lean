import compose5.Marker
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
open AspisV2Pool.pair_forest

theorem plus (x y z : Usize) (e : x.val+y.val=z.val) : Usize.wrapping_add x y = z := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_add_val_eq,e,Nat.mod_eq_of_lt (UScalar.hSize _)]
theorem addOpt (x y z : Usize) (e : x.val+y.val=z.val) : Usize.checked_add x y = some z := by
  unfold Usize.checked_add core.num.checked_add_UScalar
  rw [usize_add_eq_ok x y z e]; rfl
theorem mulOpt (x y z : Usize) (e : x.val*y.val=z.val) : Usize.checked_mul x y = some z := by
  unfold Usize.checked_mul core.num.checked_mul_UScalar
  have z' : UScalar.mul x y = .ok z := V2.Refine.usize_mul_result x y z e
  rw [z']; rfl

theorem read16 (i j k n : Usize) (lo hi : U8) (p : i.val+1=j.val) (q : i.val+2=k.val)
    (b : ¬ k > 1573#usize) (l : data18.to_slice.index_usize i = .ok lo)
    (r : data18.to_slice.index_usize j = .ok hi)
    (num : (core.num.U16.from_le_bytes (Array.make 2#usize [lo,hi])).val = n.val) :
    sysvar_u16_v1 data18.to_slice i = .ok (some n) := by
  unfold sysvar_u16_v1
  simp only [addOpt i 2#usize k q,lift,bind_ok,sizeOfArray,b,↓reduceIte,l,plus i 1#usize j p,r]
  apply congrArg Result.ok
  apply congrArg some
  apply UScalar.val_eq_imp
  let t := core.num.U16.from_le_bytes (Array.make 2#usize [lo,hi])
  change (UScalar.cast .Usize t).val = n.val
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  · exact num
  · have hx := t.hBounds
    have hS := UScalar.hSize 65536#usize
    rw [UScalar.size_def] at hS
    change 65536 < 2 ^ UScalarTy.Usize.numBits at hS
    change t.val < 2 ^ UScalarTy.Usize.numBits
    change t.val < 65536 at hx
    omega

theorem byteAt (i : Usize) (v : U8) (hit : data18.val[i.val]? = some v) :
    data18.to_slice.index_usize i = .ok v := by
  unfold Slice.index_usize
  have h : data18.to_slice[i]? = some v := by
    change data18.to_slice.val[i.val]? = _
    rw [Array.val_to_slice,hit]
  rw [h]

macro "atChunk" : tactic => `(tactic| (
  apply byteAt
  unfold data18
  simp only [Array.from_val,List.append_assoc]
  repeat rw [List.getElem?_append_right (by rw [Array.property]; decide),Array.property]
  try rw [List.getElem?_append_left (by rw [Array.property]; decide)]
  rfl))

theorem sys1571 : sysvar_u16_v1 data18.to_slice 1571#usize = .ok (some 1#usize) :=
  read16 _ 1572#usize 1573#usize _ 1#u8 0#u8 rfl rfl (by decide) (by atChunk) (by atChunk) rfl
theorem sys0 : sysvar_u16_v1 data18.to_slice 0#usize = .ok (some 2#usize) :=
  read16 _ 1#usize 2#usize _ 2#u8 0#u8 rfl rfl (by decide) (by atChunk) (by atChunk) rfl
theorem sys4 : sysvar_u16_v1 data18.to_slice 4#usize = .ok (some 475#usize) :=
  read16 _ 5#usize 6#usize _ 219#u8 1#u8 rfl rfl (by decide) (by atChunk) (by atChunk) rfl
theorem sys475 : sysvar_u16_v1 data18.to_slice 475#usize = .ok (some 19#usize) :=
  read16 _ 476#usize 477#usize _ 19#u8 0#u8 rfl rfl (by decide) (by atChunk) (by atChunk) rfl
theorem sys1136 : sysvar_u16_v1 data18.to_slice 1136#usize = .ok (some 433#usize) :=
  read16 _ 1137#usize 1138#usize _ 177#u8 1#u8 rfl rfl (by decide) (by atChunk) (by atChunk) rfl
theorem sys2 : sysvar_u16_v1 data18.to_slice 2#usize = .ok (some 6#usize) :=
  read16 _ 3#usize 4#usize _ 6#u8 0#u8 rfl rfl (by decide) (by atChunk) (by atChunk) rfl
theorem sys6 : sysvar_u16_v1 data18.to_slice 6#usize = .ok (some 1#usize) :=
  read16 _ 7#usize 8#usize _ 1#u8 0#u8 rfl rfl (by decide) (by atChunk) (by atChunk) rfl
theorem sys73 : sysvar_u16_v1 data18.to_slice 73#usize = .ok (some 400#usize) :=
  read16 _ 74#usize 75#usize _ 144#u8 1#u8 rfl rfl (by decide) (by atChunk) (by atChunk) rfl

theorem ix1 :
    sysvar_instruction_ranges_v1 data18.to_slice 1#usize = .ok (some (1104#usize,1138#usize,433#usize)) := by
  unfold sysvar_instruction_ranges_v1
  simp only [sys0,sys4,sys475,sys1136,bind_ok,lift,show ¬ (1#usize ≥ 2#usize) by decide,↓reduceIte,
    mulOpt 1#usize 2#usize 2#usize rfl,mulOpt 19#usize 33#usize 627#usize rfl,
    addOpt 2#usize 2#usize 4#usize rfl,
    addOpt 475#usize 2#usize 477#usize rfl,
    addOpt 477#usize 627#usize 1104#usize rfl,
    addOpt 1104#usize 32#usize 1136#usize rfl,
    addOpt 1104#usize 34#usize 1138#usize rfl,
    addOpt 1138#usize 433#usize 1571#usize rfl,
    sizeOfArray,show ¬ (1571#usize > 1573#usize) by decide,show ¬ (1136#usize > 1573#usize) by decide]

theorem ix0 :
    sysvar_instruction_ranges_v1 data18.to_slice 0#usize = .ok (some (41#usize,75#usize,400#usize)) := by
  unfold sysvar_instruction_ranges_v1
  simp only [sys0,sys2,sys6,sys73,bind_ok,lift,show ¬ (0#usize ≥ 2#usize) by decide,↓reduceIte,
    mulOpt 0#usize 2#usize 0#usize rfl,mulOpt 1#usize 33#usize 33#usize rfl,
    addOpt 2#usize 0#usize 2#usize rfl,
    addOpt 6#usize 2#usize 8#usize rfl,
    addOpt 8#usize 33#usize 41#usize rfl,
    addOpt 41#usize 32#usize 73#usize rfl,
    addOpt 41#usize 34#usize 75#usize rfl,
    addOpt 75#usize 400#usize 475#usize rfl,
    sizeOfArray,show ¬ (475#usize > 1573#usize) by decide,show ¬ (73#usize > 1573#usize) by decide]
#print axioms ix0
#print axioms ix1
end V2.Compose.Step3.Capture
