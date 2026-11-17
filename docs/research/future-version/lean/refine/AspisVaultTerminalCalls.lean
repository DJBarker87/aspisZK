import AspisVaultHandlerCalls

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

theorem prepared_plan_safe {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (r out : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r =
      .ok (.Ok (layout,marker,plan,created),out)) : SafePlan plan := by
  obtain ⟨master,markerAccount,payer,system,planned,hm,hmarker,hpayer,hsystem,hplan,hcreate⟩ :=
    prepare_terminal_creation_exact inst program accounts inputs rent r out layout marker plan created h
  exact terminal_plan_safe _ _ _ _ _ _ _ _ hplan

macro "terminal_good" : tactic => `(tactic|
  (repeat' first | assumption | source_chain | system_good | token_good
    | solve_by_elim (maxDepth := 2) [prepared_plan_safe]))

/-- ASQ8's complete returned Pool-runtime log, with either returned Solana
result. The verifier uses the separate terminal-host interface. -/
theorem safe_pair_forest_process_pair_forest_terminal_v1 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent)
    (initial final : R × List (CallRecord R))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent initial =
      .ok (answer,final)) (hi : GoodLog initial) : GoodLog final := by
  unfold pair_forest.process_pair_forest_terminal_v1
    pair_forest.process_pair_forest_terminal_with_host_v1 at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    terminal_good

#check @prepared_plan_safe
#print axioms prepared_plan_safe
#check @safe_pair_forest_process_pair_forest_terminal_v1
#print axioms safe_pair_forest_process_pair_forest_terminal_v1
end AspisRefine.Pool.VaultConfig
