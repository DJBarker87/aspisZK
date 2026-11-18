import AspisPoolHashEmptyShapeFinding2
import AspisPoolDigestInverse

/-! Byte-layout lemmas only: no whole decoder is simplified here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12

def requestWire2 (owner salt : Array U8 32#usize) (amount : U32) : Slice U8 :=
  Slice.from ([65#u8,83#u8,56#u8,68#u8,1#u8,0#u8,0#u8,0#u8] ++
    owner.val ++ (core.num.U32.to_le_bytes amount).val ++ List.replicate 4 (0#u8) ++ salt.val)
    (by simp; scalar_tac)

theorem request_wire_length2 (owner salt : Array U8 32#usize) (amount : U32) :
    (requestWire2 owner salt amount).val.length = 80 := by simp [requestWire2]

theorem request_bytes_returns2 (owner salt : Digest12) (amount : U32) :
    RequestBytes12 owner salt amount = .ok (requestWire2
      (AspisRefine.Pool.digestEncoderBytes owner) (AspisRefine.Pool.digestEncoderBytes salt) amount) := by
  unfold RequestBytes12
  rw [AspisRefine.Pool.digest_encoder_returns]
  simp only [bind_ok]
  rw [AspisRefine.Pool.digest_encoder_returns]
  simp only [bind_ok]
  split_ifs with h
  · rfl
  · exfalso
    apply h
    simp
    scalar_tac

abbrev rangeSlice2 (bytes : Slice U8) (i j : Usize) : Result (Slice U8) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    bytes {start := i, «end» := j}

theorem request_wire_parts2 (owner salt : Array U8 32#usize) (amount : U32) :
    rangeSlice2 (requestWire2 owner salt amount) 8#usize 40#usize = .ok (Array.to_slice owner) ∧
    rangeSlice2 (requestWire2 owner salt amount) 48#usize 80#usize = .ok (Array.to_slice salt) ∧
    rangeSlice2 (requestWire2 owner salt amount) 40#usize 44#usize =
      .ok (Array.to_slice (core.num.U32.to_le_bytes amount)) ∧
    rangeSlice2 (requestWire2 owner salt amount) 44#usize 48#usize =
      .ok (Array.to_slice (Array.repeat 4#usize (0#u8))) ∧
    rangeSlice2 (requestWire2 owner salt amount) 6#usize 8#usize =
      .ok (Array.to_slice (Array.repeat 2#usize (0#u8))) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (requestWire2 owner salt amount) {«end» := 4#usize} =
      .ok (Array.to_slice pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC) ∧
    Slice.index_usize (requestWire2 owner salt amount) 4#usize = .ok (1#u8) ∧
    Slice.index_usize (requestWire2 owner salt amount) 5#usize = .ok (0#u8) := by
  have ol := owner.length_eq
  have sl := salt.length_eq
  have al := (core.num.U32.to_le_bytes amount).length_eq
  repeat' constructor
  all_goals simp [rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    requestWire2,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    List.take_append,List.drop_append,ol,sl,al,
    pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC,Slice.index_usize]

#print axioms request_wire_length2
#print axioms request_bytes_returns2
#print axioms request_wire_parts2
end AspisRefine.PoolHash2
end
