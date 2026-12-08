import R2LGlueActiveRowsList
import R2LGlueMarkRowWalk

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_prover.state_only_hiding
open PTOP.R2L.Material

/-- Frozen `pin3` `pool_v1_pair_forest_copy_active_rows` succeeds with row `0` inactive
and exactly `809` non-dependent inactive rows (`214` active rows out of `1024`). -/
theorem forest_copy_active_rows_count
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem) :
    ∃ active : Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      countInactiveNonDep active 0#usize = 809 := by
  obtain ⟨rows2, hactive_rows_v1, hrows2_mem, hrows2_len⟩ :=
    pool_v1_pair_forest_copy_active_rows_v1_spec platform contents reserve72
      sortTotal sortPerm dedupTotal dedupMem
  obtain ⟨active, hwalk, hactive0, hcount⟩ :=
    active_rows_mark_set_count platform rows2 forestActiveNatSet
      forestActiveNatSet_nodup forestActiveNatSet_lt forestActiveNatSet_no0
      hrows2_mem hrows2_len
  refine ⟨active, ?_, hactive0, by rw [hcount, forestActiveNatSet_length]⟩
  rw [Material.forest_active]
  unfold forestActive
  rw [hactive_rows_v1]
  simp only [bind_ok]
  rw [hwalk]
  simp only [bind_ok]

#print axioms forest_copy_active_rows_count

end PTOP.R2L.Glue
