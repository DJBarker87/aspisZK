import AspisPoolHashCheckpointImage4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

def sequencePut4 (bytes : Array U8 192#usize) (i : Nat) (word : U64) : Array U8 192#usize :=
  Array.make 192#usize (List.setSlice! bytes.val (112+8*i) (core.num.U64.to_le_bytes word).val) (by simp)

theorem sequence_indices4 (i : Usize) (hi : i.val < 8) :
    (Usize.wrapping_mul 8#usize i).val = 8*i.val ∧
    (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i)).val = 112+8*i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i)) 8#usize).val = 120+8*i.val ∧
    (Usize.wrapping_add i 1#usize).val = i.val+1 := by
  have size : 192 < UScalar.size .Usize := by simpa only [Usize.size,UScalar.size,UScalar.ofNatCore_val_eq] using (192#usize).hSize
  have mul : (Usize.wrapping_mul 8#usize i).val = 8*i.val := by
    rw [Usize.wrapping_mul_val_eq]
    simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have start : (Usize.wrapping_add 112#usize (Usize.wrapping_mul 8#usize i)).val = 112+8*i.val := by
    rw [Usize.wrapping_add_val_eq,mul]
    simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨mul,start,?_,?_⟩
  · rw [Usize.wrapping_add_val_eq,start]
    simp only [UScalar.ofNatCore_val_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact index_next3 i 8#usize (by scalar_tac)

theorem checkpoint_write_cell4 (a : Array U64 8#usize) (bytes : Array U8 192#usize)
    (i : Usize) (hi : i.val < 8) :
    encode_pool_v1_pair_forest_checkpoint_v1_loop.body a bytes i =
      .ok (.cont (sequencePut4 bytes i.val a[i.val]!,Usize.wrapping_add i 1#usize)) := by
  obtain ⟨mul,start,stop,next⟩ := sequence_indices4 i hi
  have len : a.val.length = 8 := by simp
  have bytesLen : bytes.val.length = 192 := by simp
  have size : 192 < Usize.size := by simpa using (192#usize).hSize
  have read : Array.index_usize a i = .ok a[i.val]! := by
    simp [Array.index_usize,Array.getElem!_Nat_eq,hi,len]
  have hs : encode_pool_v1_pair_forest_checkpoint_v1_loop.body a bytes i
      ⦃ fun out => out = .cont (sequencePut4 bytes i.val a[i.val]!,Usize.wrapping_add i 1#usize) ⦄ := by
    unfold encode_pool_v1_pair_forest_checkpoint_v1_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT CHECKPOINT_LANE_SEQUENCES_OFFSET
    simp only [show i < 8#usize from by scalar_tac,ite_true,lift,bind_ok,read]
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice,start,stop,mul,next]; scalar_tac)
    congr 2
    apply Aeneas.Std.Array.ext
    simp_all only [Array.set_val_eq]
    simp [sequencePut4,Array.make_val,start,stop,List.slice,List.setSlice!,bytesLen,
      List.take_append,List.drop_append,List.take_take,List.append_assoc]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms sequence_indices4
#print axioms checkpoint_write_cell4
end AspisRefine.PoolHash4
