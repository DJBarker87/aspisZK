import RegistryPathPrefix10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem legacy_append_rows10 (platform : I1.PlatformWord64)
    (input : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (hi : input.val.length = 87) :
    ∃ out, build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1
      {start := 0#usize, «end» := 20#usize} input = ok out ∧
      out.val = input.val ++ legacyRows10.drop 87 := by
  rcases platform with hbits | hbits <;>
  · eapply Exists.intro
    constructor
    · unfold build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1
      iterate 20
        eapply loop_cont_step10
        · simp [build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1.body,link,
            lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry,alloc.vec.Vec.push,
            core.iter.range.IteratorRange.next,core.iter.range.StepUsize,core.iter.range.UScalarStep,
            core.iter.range.UScalarStep.forward_checked,core.cmp.impls.PartialOrdUsize.lt,
            Slice.len,UScalar.max,U32.max,Usize.max,U32.numBits,UScalarTy.numBits,
            Usize.numBits,hbits,hi]
          try rfl
      rw [loop]
      simp [build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1.body,
        core.iter.range.IteratorRange.next,core.iter.range.StepUsize,core.iter.range.UScalarStep,
        core.cmp.impls.PartialOrdUsize.lt,bind_tc_eq,bind_ok]
      try rfl
    · simp [legacyRows10,rowNat10,scalar_equal_values10,UScalar.cast_val_eq,
        Usize.size,Usize.numBits,hbits,u16n9]

#print axioms legacy_append_rows10
end I2
