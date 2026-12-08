import RegistryPathPrefix10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def valueRowsArgs10 : Array (U8 × Usize × Usize) 3#usize :=
  Array.make 3#usize [(0#u8,44#usize,960#usize),(1#u8,460#usize,962#usize),(2#u8,508#usize,964#usize)]

theorem legacy_source_rows10 (platform : I1.PlatformWord64)
    (input : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (hi : input.val.length = 74) :
    ∃ out, build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0 input valueRowsArgs10 0#usize = ok out ∧
      out.val = input.val ++ (legacyRows10.drop 74).take 3 := by
  rcases platform with hbits | hbits <;>
  · eapply Exists.intro
    constructor
    · unfold build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0
      iterate 3
        eapply loop_cont_step10
        · simp [build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0.body,link,valueRowsArgs10,
            lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry,alloc.vec.Vec.push,
            Array.index_usize,Slice.len,U32.max,Usize.max,U32.numBits,
            Usize.size,Usize.numBits,hbits,hi]
          try rfl
      rw [loop]
      simp [build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0.body,valueRowsArgs10,
        lift,Slice.len,bind_tc_eq,bind_ok,Usize.size,Usize.numBits,hbits]
      try rfl
    · simp [legacyRows10,rowNat10,scalar_equal_values10,UScalar.cast_val_eq,u16n9]

#print axioms legacy_source_rows10
end I2
