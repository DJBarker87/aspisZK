import RegistryPathPrefix10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def legacyStartVec10 : alloc.vec.Vec PoolV1PairCopyRowLinkV1 :=
  alloc.vec.Vec.from (legacyRows10.take 11) (by simp [legacyRows10]; scalar_tac)

theorem legacy_schedule_start10 (platform : I1.PlatformWord64) :
    build_pool_v1_pair_copy_row_schedule_v1 =
      build_pool_v1_pair_copy_row_schedule_v1_loop1 {start := 0#usize, «end» := 21#usize} legacyStartVec10 := by
  have hc := carry_prefix10 platform
  unfold carryPairs10 at hc
  unfold build_pool_v1_pair_copy_row_schedule_v1
  simp only [POOL_V1_PAIR_COPY_ROW_LINKS_V1]
  rw [hc]
  rcases platform with hbits | hbits <;>
  · simp [link,lift,bind_tc_eq,bind_ok,alloc.vec.Vec.push,carryVec10,carryRows10,carryPairs10,
      Array.make,U32.max,Usize.max,U32.numBits,Usize.numBits,hbits,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PRIVATE_DIRECTIONS]
    congr 1
    apply alloc.vec.Vec.ext
    simp [legacyStartVec10,legacyRows10,rowNat10,carryRow10,scalar_equal_values10,
      UScalar.cast_val_eq,u16n9,Usize.size,Usize.numBits,hbits]

#print axioms legacy_schedule_start10
end I2
