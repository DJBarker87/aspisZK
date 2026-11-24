import AspisMasterStep64
import AspisPoolHashCheckpointReadStep4

/-! The emitted master reader recovers a just-written sequence word. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix63
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

theorem master_read_range64 (bytes : Array U8 384#usize) (i : Usize) (hi : i.val < 8) (word : U64) :
    rangeSlice2 (Array.to_slice (masterPut64 bytes i.val word))
      (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i))
      (Usize.wrapping_add (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i)) 8#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes word)) := by
  obtain ⟨mul,start,stop,next⟩ := master_indices3 i hi
  have guard :
      Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i) ≤
        Usize.wrapping_add (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i)) 8#usize ∧
      (Usize.wrapping_add (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i)) 8#usize).val ≤ 384 := by
    simp only [UScalar.le_equiv,start,stop]
    omega
  have len : (masterPut64 bytes i.val word).val.length = 384 := by simp
  simp only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Array.to_slice,Slice.length,Slice.from_val,Array.from_val,len,guard,UScalar.le_equiv,start,stop,
    show 328+8*i.val ≤ 384 from by omega,and_true,true_and,ite_true]
  apply congrArg Result.ok
  apply Slice.ext
  have endpoint : 320 + 8*i.val + 8 = 328 + 8*i.val := by omega
  simpa only [Slice.from_val, masterPut64, Array.from_val, endpoint] using
    word_write_slice63 bytes.val (320+8*i.val) word (by simp; omega)

theorem master_read_cell64 (bytes : Array U8 384#usize) (state : Array U64 8#usize)
    (i : Usize) (hi : i.val < 8) (word : U64) :
    lane_sequences_at_loop.body (Array.to_slice (masterPut64 bytes i.val word)) 320#usize state i =
      .ok (.cont (Aeneas.Std.Array.set state i word,Usize.wrapping_add i 1#usize)) := by
  have update : Array.update state i word = .ok (Aeneas.Std.Array.set state i word) := by
    simp [Array.update,hi]
    rfl
  unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
  simp only [show i < 8#usize from by scalar_tac,ite_true,lift,bind_ok,
    master_read_range64 bytes i hi word,copy_array_slice10,core.result.Result.unwrap,
    u64_bytes_roundtrip,update]

#print axioms master_read_range64
#print axioms master_read_cell64
end AspisRefine.BorrowFix64
end
