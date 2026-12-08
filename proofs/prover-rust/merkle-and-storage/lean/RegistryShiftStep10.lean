import RegistryForestModel10
import RegistryWords10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem shift_loop_step10 (platform : I1.PlatformWord64)
    (buf : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (i : Usize) (hi : i.val < buf.val.length) :
    build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body buf i =
      ok (.cont (buf.set i (shiftScheduled10 (buf.val[i.val])),i.wrapping_add 1#usize)) := by
  have mul : Usize.wrapping_mul 54#usize 16#usize = 864#usize := by
    apply UScalar.eq_of_val_eq
    exact PlatformWord.usize_wrapping_mul_val 54#usize 16#usize (by decide)
  have add : U16.wrapping_mul 3#u16 (UScalar.cast .U16 16#usize) = 48#u16 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.cast_val_eq,U16.size,U16.numBits]
  have hlt : i < alloc.vec.Vec.len buf := by simpa [alloc.vec.Vec.len] using hi
  unfold build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body
  simp only [hlt,↓reduceIte,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS,
    alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_mut_slice_index,
    alloc.vec.Vec.index_usize,alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.getElem?_Nat_eq,
    List.getElem?_eq_getElem hi,bind_tc_eq,bind_ok,lift,mul,add]
  by_cases hp : 864 ≤ (buf.val[i.val]).producer_row.val <;>
    by_cases hc : 864 ≤ (buf.val[i.val]).consumer_row.val
  all_goals
    simp only [alloc.vec.Vec.val] at hp hc hi
    simp [alloc.vec.Vec.getElem?_Nat_eq,alloc.vec.Vec.getElem_Nat_eq,shiftScheduled10,hp,hc,bind_tc_eq,bind_ok,lift,
      alloc.vec.Vec.set,alloc.vec.Vec.val,alloc.vec.Vec.from,Slice.from_val,Slice.set,Slice.setAtNat,
      core.convert.num.FromUsizeU16.from_val_eq,hi]

  all_goals
    apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.val,Slice.from_val]
    change buf.slice.val = buf.slice.val.set i.val (buf.slice.val[i.val])
    exact (List.set_getElem_self hi).symm

#print axioms shift_loop_step10
end I2
