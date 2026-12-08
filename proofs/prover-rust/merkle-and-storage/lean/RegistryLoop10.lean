import RegistryLists10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
theorem carry_prefix10 (platform : I1.PlatformWord64) :
    build_pool_v1_pair_copy_row_schedule_v1_loop0
      (alloc.vec.Vec.with_capacity PoolV1PairCopyRowLinkV1 127#usize)
      carryPairs10 0#usize = ok carryVec10 := by
  unfold carryVec10 carryRows10
  simp only [carryPairs10, Array.make, Array.from_val]
  unfold build_pool_v1_pair_copy_row_schedule_v1_loop0
  rcases platform with hbits | hbits <;>
    repeat' (rw [loop]; simp [build_pool_v1_pair_copy_row_schedule_v1_loop0.body, link, lift,
      alloc.vec.Vec.with_capacity, alloc.vec.Vec.push, Array.index_usize, Slice.index_usize,
      Slice.len, U32.max, Usize.max, Usize.size, Usize.numBits, hbits,
      carryRow10, U32.numBits])
#print axioms carry_prefix10
end I2
