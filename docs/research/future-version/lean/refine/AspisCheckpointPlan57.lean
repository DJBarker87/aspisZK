import AspisGlobalRoot57

/-! Round 57, part 2. What the emitted checkpoint plan stores.

`plan_checkpoint57`: every successful run of the emitted `plan_pool_v1_pair_forest_checkpoint_v1` returns a checkpoint whose `global_root` is exactly the digest the caller passed
(the Rust comment: "the caller supplies the global root computed by the separately reviewed forest combiner"), whose `checkpoint_sequence` is the master's `next_checkpoint_sequence`, whose `bump` is
the passed bump, and whose `master` is the master identity's pool key; the next master has `has_checkpoint = true`, and the master's lane mask was the all-lanes mask. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash57
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2

theorem bind_eq_ok_iff57 {α β : Type} (m : Result α) (f : α → Result β) (y : β) :
    Aeneas.Std.bind m f = .ok y ↔ ∃ x, m = .ok x ∧ f x = .ok y := by
  cases h : m <;> simp

theorem from_residual_not_ok57 {T E F : Type} (inst : core.convert.From F E) (residual : core.result.Result Never E)
    (p : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst residual ≠ .ok (.Ok p) := by
  rcases residual with n | e
  · cases n
  · intro h
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    cases hf : inst.from e <;> simp [hf] at h

theorem plan_checkpoint57
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lanes : Array aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1 8#usize)
    (global_root : Digest12) (bump : U8)
    (plan : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointPlanV1)
    (h : aspis_statement.pool_v1.pair_forest_accounts.plan_pool_v1_pair_forest_checkpoint_v1 master lanes global_root bump =
      .ok (.Ok plan)) :
    plan.checkpoint.global_root = global_root ∧ plan.checkpoint.bump = bump ∧
      plan.checkpoint.checkpoint_sequence = master.next_checkpoint_sequence ∧
      plan.checkpoint.master = master.identity.pool ∧ plan.next_master.has_checkpoint = true ∧
      master.initialized_lane_mask = aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_ALL_LANES_MASK := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.plan_pool_v1_pair_forest_checkpoint_v1 at h
  repeat' (first
    | (rw [bind_eq_ok_iff57] at h; obtain ⟨_, _, h⟩ := h)
    | split at h
    | exact absurd h (from_residual_not_ok57 _ _ _)
    | (simp at h; done)
    | (simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
       refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> first | (apply UScalar.eq_of_val_eq; simp_all; done) | simp_all))

#print axioms plan_checkpoint57

end AspisRefine.PoolHash57
end
