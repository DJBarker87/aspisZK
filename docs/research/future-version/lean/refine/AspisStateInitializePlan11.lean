import AspisStateInitializeLog11

/-! Status: target not yet established. The vault planner is connected to
the actual AS8I root indices. No result about physical WRITE predecessors. -/
noncomputable section
namespace AspisRefine.State.Initialize11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

private theorem read_branch11
    (f : Result (core.result.Result processor.VaultPreparationV1 solana_program_error.ProgramError))
    (r : core.result.Result processor.VaultPreparationV1 solana_program_error.ProgramError)
    (a : processor.VaultPreparationV1)
    (read : f = .ok r)
    (branch : core.result.Result.Insts.CoreOpsTry.branch r =
      .ok (core.ops.control_flow.ControlFlow.Continue a)) : f = .ok (.Ok a) := by
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
  | Ok v =>
    have same : v = a := by simpa [core.result.Result.Insts.CoreOpsTry.branch] using branch
    simpa only [same] using read

/-- The emitted eight-lane initialization planner validates exactly mint 9
and vault 10, and carries the SAME preparation into its returned plan. -/
theorem initialize_plan_vault11 (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (plan : pair_forest.InitializePlanV1)
    (h : pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan)) :
    ∃ mint account,
      Slice.index_usize accounts 9#usize = .ok mint ∧
      Slice.index_usize accounts 10#usize = .ok account ∧
      processor.plan_vault_initialization program plan.expected_master mint.key account =
        .ok (.Ok plan.vault_preparation) := by
  unfold pair_forest.plan_initialize_accounts_v1 at h
  obtain ⟨master,hmaster,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨mint,hmint,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨account,haccount,h⟩ := bind_ok_inv _ _ _ h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    refine ⟨mint,account,?_,?_,?_⟩
    · simpa only [pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX] using hmint
    · simpa only [pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] using haccount
    · dsimp only
      apply read_branch11 <;> assumption

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_plan_vault11
#print axioms initialize_plan_vault11
end AspisRefine.State.Initialize11
end
