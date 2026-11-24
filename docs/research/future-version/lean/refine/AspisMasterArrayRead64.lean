import AspisMasterArray64
import AspisPoolHashCheckpointRead4

/-! Decode the symbolic eight-word master suffix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open aspis_statement.pool_v1.pair_forest_accounts

theorem master_sequence_range64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (i : Fin 8) :
    (masterImage64 head hlen words).val.slice (320+8*i.val) (328+8*i.val) =
      (core.num.U64.to_le_bytes words[i.val]!).val := by
  fin_cases i <;>
    simp [-List.reduceReplicate,masterImage64,masterPartial64,Array.make_val,
      sequenceBytes4,List.slice,List.take_append,List.drop_append,List.take_take,List.append_assoc,hlen]

theorem master_array_read_range64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (i : Usize) (hi : i.val < 8) :
    rangeSlice2 (Array.to_slice (masterImage64 head hlen words))
      (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i))
      (Usize.wrapping_add (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i)) 8#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes words[i.val]!)) := by
  obtain ⟨mul,start,stop,next⟩ := master_indices3 i hi
  have len : (masterImage64 head hlen words).val.length = 384 := by simp
  have guard :
      Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i) ≤
        Usize.wrapping_add (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i)) 8#usize ∧
      (Usize.wrapping_add (Usize.wrapping_add 320#usize (Usize.wrapping_mul 8#usize i)) 8#usize).val ≤ 384 := by
    simp only [UScalar.le_equiv,start,stop]
    omega
  simp only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Array.to_slice,Slice.length,Slice.from_val,len,guard,UScalar.le_equiv,start,stop,
    show 328+8*i.val ≤ 384 from by omega,and_true,true_and,ite_true]
  apply congrArg Result.ok
  apply Slice.ext
  simpa only [Slice.from_val] using master_sequence_range64 head hlen words ⟨i.val,hi⟩

theorem master_array_read_cell64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (state : Array U64 8#usize) (i : Usize) (hi : i.val < 8) :
    lane_sequences_at_loop.body (Array.to_slice (masterImage64 head hlen words)) 320#usize state i =
      .ok (.cont (Aeneas.Std.Array.set state i words[i.val]!,Usize.wrapping_add i 1#usize)) := by
  have update : Array.update state i words[i.val]! = .ok (Aeneas.Std.Array.set state i words[i.val]!) := by
    simp [Array.update,hi]
    rfl
  unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
  simp only [show i < 8#usize from by scalar_tac,ite_true,lift,bind_ok,
    master_array_read_range64 head hlen words i hi,copy_array_slice10,core.result.Result.unwrap,
    u64_bytes_roundtrip,update]

theorem master_array_read_loop64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) (state : Array U64 8#usize) (i : Usize) (hi : i.val ≤ 8)
    (previous : ∀ j : Fin 8, j.val < i.val → state[j.val]! = words[j.val]!) :
    lane_sequences_at_loop (Array.to_slice (masterImage64 head hlen words)) 320#usize state i =
      .ok words := by
  have hs : state.val.length = 8 := by simp
  have ha : words.val.length = 8 := by simp
  by_cases small : i.val < 8
  · have next := (master_indices3 i small).2.2.2
    unfold lane_sequences_at_loop
    rw [loop.eq_1]
    dsimp only
    rw [master_array_read_cell64 head hlen words state i small,bind_ok]
    dsimp only
    apply master_array_read_loop64 head hlen words _ _ (by omega)
    intro j hj
    by_cases same : i.val = j.val
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨same,by change j.val < state.val.length; omega⟩]
      simp only [Array.getElem!_Nat_eq]
      have bound : j.val < words.val.length := by omega
      simpa only [same,getElem!_pos,bound]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
      exact previous j (by omega)
  · have equal : state = words := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem
      · rw [hs,ha]
      · intro j hj hj'
        have eq := previous ⟨j,by omega⟩ (by omega)
        simpa only [Array.getElem!_Nat_eq,getElem!_pos,hj,hj'] using eq
    subst state
    have hlt : ¬ i < 8#usize := by scalar_tac
    unfold lane_sequences_at_loop
    rw [loop.eq_1]
    dsimp only
    unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
    simp only [ite_true,hlt,ite_false,bind_ok]
termination_by 8-i.val
decreasing_by
  have next := (master_indices3 i small).2.2.2
  omega

theorem master_array_read64 (head : List U8) (hlen : head.length = 320)
    (words : Array U64 8#usize) :
    lane_sequences_at (Array.to_slice (masterImage64 head hlen words)) 320#usize = .ok words := by
  apply master_array_read_loop64 head hlen words _ 0#usize (by scalar_tac)
  intro j hj
  scalar_tac

#print axioms master_sequence_range64
#print axioms master_array_read_range64
#print axioms master_array_read_cell64
#print axioms master_array_read_loop64
#print axioms master_array_read64
end AspisRefine.BorrowFix64
end
