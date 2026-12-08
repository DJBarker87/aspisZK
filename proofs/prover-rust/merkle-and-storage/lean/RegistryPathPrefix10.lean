import RegistryStep10
import RegistryDimensions10
import RegistryModel10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem scalar_equal_values10 {ty : UScalarTy} (x y : UScalar ty) :
    x = y ↔ x.val = y.val := ⟨UScalar.val_eq_of_eq,UScalar.eq_of_val_eq⟩

theorem legacy_path_prefix10 (platform : I1.PlatformWord64)
    (input : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (hi : input.val.length = 11) :
    ∃ out, build_pool_v1_pair_copy_row_schedule_v1_loop1 {start := 0#usize, «end» := 21#usize} input =
      build_pool_v1_pair_copy_row_schedule_v1_loop1 {start := 21#usize, «end» := 21#usize} out ∧
      out.val = input.val ++ (legacyRows10.drop 11).take 63 := by
  rcases platform with hbits | hbits <;>
  · eapply Exists.intro
    constructor
    · unfold build_pool_v1_pair_copy_row_schedule_v1_loop1
      iterate 21
        eapply loop_cont_step10
        · simp [build_pool_v1_pair_copy_row_schedule_v1_loop1.body,link,
            aspis_statement.pool_v1.pair_tree_profile.pool_v1_pair_path_base_row_v1,
            legacy_aux_start10,
            aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PRIVATE_DIRECTIONS,
            aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK,
            aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET,
            aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS,
            lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry,alloc.vec.Vec.push,
            core.iter.range.IteratorRange.next,core.iter.range.StepUsize,core.iter.range.UScalarStep,
            core.iter.range.UScalarStep.forward_checked,core.cmp.impls.PartialOrdUsize.lt,
            Array.index_usize,Slice.len,UScalar.max,UScalar.cMax,U32.max,Usize.max,U32.numBits,
            UScalarTy.numBits,Usize.size,Usize.numBits,hbits,
            usize_div_four10,usize_rem_four10,usizen9_val,hi]
          try rfl
      rfl
    · simp [legacyRows10,rowNat10,scalar_equal_values10,UScalar.cast_val_eq,
        Usize.size,Usize.numBits,hbits,u16n9,usizen9]


#print axioms legacy_path_prefix10
end I2
