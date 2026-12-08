import SchedulePrefix8
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false

/-- Every row in the actual consumed try_reserve_exact output survives into the successful
schedule. This is an attachment fact, not an extra standard-library hypothesis. -/
theorem schedule_reserved_rows_survive8 schedule
    (h : aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok schedule)) :
    ∃ before reserved count,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global before count = ok (.Ok (), reserved) ∧
      ∀ x ∈ reserved.val, x ∈ schedule.val := by
  obtain ⟨before,reserved,count,hr,hl⟩ := schedule_reserve_boundary8 schedule h
  exact ⟨before,reserved,count,hr,schedule_loop_keeps_prefix8 _ _ _ _ _ hl⟩

theorem injected_kind_outside_inventory8 :
    ¬ ∃ (side : PathSide7) (level : U8), level.val < 24 ∧ badScheduled8.kind = pathKind7 side level := by
  rintro ⟨side,level,hl,hk⟩
  cases side <;> simp only [badScheduled8,pathKind7,PoolV1PairCopyRowLinkKindV1.PrivatePathCurrent.injEq,
    reduceCtorEq] at hk
  have v := congrArg UScalar.val hk
  change 255 = level.val at v
  omega

#print axioms schedule_reserved_rows_survive8
#print axioms injected_kind_outside_inventory8
end I2
