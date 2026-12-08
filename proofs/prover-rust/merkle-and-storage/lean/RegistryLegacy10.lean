import RegistryStages10
import RegistrySuffixDimensions10
import RegistryPush10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem legacy_schedule_returns10 (platform : I1.PlatformWord64) :
    build_pool_v1_pair_copy_row_schedule_v1 = ok (.Ok legacyVec10) := by
  obtain ⟨pc,hcounts⟩ := endpoint_counts_total10 (alloc.vec.Vec.deref legacyVec10)
    (by simpa [alloc.vec.Vec.deref,legacyVec10] using legacy_endpoint_safe10)
  have hbody : build_pool_v1_pair_copy_row_schedule_v1_loop1.body
      {start := 21#usize, «end» := 21#usize} (legacyPrefixVec10 74) =
        ok (.done (.Ok legacyVec10)) := by
    unfold build_pool_v1_pair_copy_row_schedule_v1_loop1.body
    simp only [
      core.iter.range.IteratorRange.next,core.iter.range.StepUsize,core.iter.range.UScalarStep,
      core.cmp.impls.PartialOrdUsize.lt,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
    simp only [show ¬(21#usize).val < (21#usize).val by omega,decide_false,Bool.false_eq_true,↓reduceIte]
    simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
    have hs := legacy_source_concrete10 platform
    unfold valueRowsArgs10 at hs
    rw [hs]
    simp only [bind_tc_eq,bind_ok]
    have hp77 := legacy_prefix_push10 77 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp77
    have hp78 := legacy_prefix_push10 78 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp78
    have hp79 := legacy_prefix_push10 79 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp79
    have hp80 := legacy_prefix_push10 80 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp80
    have hp81 := legacy_prefix_push10 81 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp81
    have hp82 := legacy_prefix_push10 82 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp82
    have hp83 := legacy_prefix_push10 83 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp83
    have hp84 := legacy_prefix_push10 84 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp84
    have hp85 := legacy_prefix_push10 85 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp85
    have hp86 := legacy_prefix_push10 86 (by decide)
    simp [legacyRows10,rowNat10,u16n9] at hp86
    have hlen : legacyVec10.val.length = 127 := by rfl
    have happ := legacy_append_concrete10 platform
    rcases platform with hbits | hbits <;>
      simp [link,legacy_input_occupancy10,legacy_output_occupancy10,
        aspis_statement.pool_v1.pair_tree_profile.pool_v1_pair_path_base_row_v1,
        aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PRIVATE_DIRECTIONS,
        aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK,
        aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET,
        aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS,
        legacy_aux_start10,usize_div_four10,usize_rem_four10,
        lift,bind_tc_eq,bind_ok,cast_u16_word10,cast_u8_word10,usizen9,u8n9,u16n9,
        Usize.size,Usize.numBits,hbits,alloc.vec.Vec.len,hlen,POOL_V1_PAIR_COPY_ROW_LINKS_V1,
        core.result.Result.Insts.CoreOpsTry.branch,happ,hcounts,
        hp77,hp78,hp79,hp80,hp81,hp82,hp83,hp84,hp85,hp86]

  rw [legacy_schedule_to_tail10 platform]
  unfold build_pool_v1_pair_copy_row_schedule_v1_loop1
  rw [loop]
  simp only [Aeneas.Std.uncurry,hbody,bind_tc_eq,bind_ok]

#print axioms legacy_schedule_returns10
end I2
