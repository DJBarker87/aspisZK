import R2LGlueMaskCellCount
import R2LGlueActiveCount
import R2LGlueFirstInactive

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_prover.state_only_hiding

/-- Frozen `pin3` mask-layout counts derived directly from `ProverAspis`:
`3773` relation-free mask cells, `active[0] = false`, `first_inactive_row active = ok 0#usize`,
and `809` non-dependent inactive rows, yielding `3773 + 10*1024 + 4*1024 + 4*809 = 21345` M31 samples. -/
theorem pin3_mask_layout_counts
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem) :
    (∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cells) ∧
      cells.val.length = 3773) ∧
    (∃ active : Aeneas.Std.Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      first_inactive_row active = ok 0#usize ∧
      (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) = 809) := by
  refine ⟨forest_relation_free_mask_cells_ok platform contents reserve72 hrange hpair, ?_⟩
  obtain ⟨active, hok, h0, hcnt⟩ :=
    forest_copy_active_rows_count platform contents reserve72 sortTotal sortPerm dedupTotal dedupMem
  exact ⟨active, hok, h0, first_inactive_row_eq_zero platform active h0, hcnt⟩

#print axioms pin3_mask_layout_counts

end PTOP.R2L.Glue
