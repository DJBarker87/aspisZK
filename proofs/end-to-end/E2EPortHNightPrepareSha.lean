import E2EPortHNightShaWrappers

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisV8R19.MemoizedProgramLaw

def prepareTerminal
  {R : Type _} (processorPoolCpiRuntimeV1Inst : processor.PoolCpiRuntimeV1 R)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
  (runtime : R) :
  Trace ((core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
    nullifier.PlannedPairForestNullifierMarkerV1 × (Option
    pair_forest.TerminalWithdrawalPlanV1) × (Option
    pair_forest.TerminalWithdrawalPlanV1) × (Option Std.Usize))
    solana_program_error.ProgramError) × R)
  := do
  let ai ← Trace.lift (Slice.index_usize accounts 0#usize)
  let is_native ← Trace.lift (vault.is_native_sol_identity_v1 inputs.master.identity)
  let r ← Trace.lift (
    pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts
      inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints)
  let cf ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r)
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ai1 ← Trace.lift (Slice.index_usize accounts val.payer_index)
    let ai2 ← Trace.lift (Slice.index_usize accounts val.system_program_index)
    let r1 ← Trace.lift (processor.require_payer_and_system_program ai1 ai2)
    let cf1 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r1)
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let ai3 ← Trace.lift (Slice.index_usize accounts val.delivery_sysvar_index)
      let r2 ←
        requireDelivery program_id ai3 inputs.request
      let cf2 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r2)
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let ai4 ← Trace.lift (Slice.index_usize accounts val.marker_index)
        let pvtk ← Trace.lift (
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind
            inputs.request.public)
        let a ← Trace.lift (solana_pubkey.Pubkey.to_bytes ai.key)
        let a1 ← Trace.lift (
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs.request.public)
        let r3 ←
          planMarker program_id
            ai4
            {
              transition_kind := pvtk,
              pool := a,
              deployment_domain := inputs.master.identity.deployment_domain,
              nullifier := a1,
              retained_anchor_sequence := inputs.checkpoint.checkpoint_sequence,
              retained_anchor_root := inputs.checkpoint.global_root,
              verifier_profile := inputs.request.verifier_profile,
              verifier_release := inputs.request.verifier_release
            }
        let cf3 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r3)
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r4 ← Trace.lift (
            pair_forest.plan_terminal_withdrawal_v1 program_id accounts ai
              inputs.master inputs.request val.token_start inputs.hints
              is_native rent)
          let cf4 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r4)
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r5 ← Trace.lift (
              pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id
                accounts ai inputs.master inputs.request val.token_start
                inputs.hints inputs.withdrawal inputs.has_fee is_native val2
                rent)
            let cf5 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r5)
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let s ← Trace.lift (lift (Array.to_slice inputs.master.identity.asset_mint))
              let s1 ← Trace.lift (
                lift (Array.to_slice
                  (Array.make 1#usize [ inputs.master.bump ])))
              let master_signer_seeds ← Trace.lift (
                lift (Array.to_slice
                  (Array.make 3#usize [
                    pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED, s, s1
                    ])))
              let (r6, runtime1) ← Trace.lift (
                processor.create_pair_forest_nullifier_marker_if_needed_v1
                  processorPoolCpiRuntimeV1Inst runtime program_id ai
                  master_signer_seeds ai4 ai1 ai2 val1 rent)
              let cf6 ← Trace.lift (core.result.Result.Insts.CoreOpsTry.branch r6)
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let (ready_marker, created_marker_data_len) := val4
                pure (core.result.Result.Ok (val, ready_marker, val2, val3,
                  created_marker_data_len), runtime1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ← Trace.lift (
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (pair_forest.PairForestSpendLayoutV1 ×
                    nullifier.PlannedPairForestNullifierMarkerV1 × (Option
                    pair_forest.TerminalWithdrawalPlanV1) × (Option
                    pair_forest.TerminalWithdrawalPlanV1) × (Option
                    Std.Usize)) (core.convert.FromSame
                    solana_program_error.ProgramError) residual)
                pure (r7, runtime1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ← Trace.lift (
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (pair_forest.PairForestSpendLayoutV1 ×
                  nullifier.PlannedPairForestNullifierMarkerV1 × (Option
                  pair_forest.TerminalWithdrawalPlanV1) × (Option
                  pair_forest.TerminalWithdrawalPlanV1) × (Option Std.Usize))
                  (core.convert.FromSame solana_program_error.ProgramError)
                  residual)
              pure (r6, runtime)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ← Trace.lift (
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (pair_forest.PairForestSpendLayoutV1 ×
                nullifier.PlannedPairForestNullifierMarkerV1 × (Option
                pair_forest.TerminalWithdrawalPlanV1) × (Option
                pair_forest.TerminalWithdrawalPlanV1) × (Option Std.Usize))
                (core.convert.FromSame solana_program_error.ProgramError)
                residual)
            pure (r5, runtime)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ← Trace.lift (
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (pair_forest.PairForestSpendLayoutV1 ×
              nullifier.PlannedPairForestNullifierMarkerV1 × (Option
              pair_forest.TerminalWithdrawalPlanV1) × (Option
              pair_forest.TerminalWithdrawalPlanV1) × (Option Std.Usize))
              (core.convert.FromSame solana_program_error.ProgramError)
              residual)
          pure (r4, runtime)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← Trace.lift (
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (pair_forest.PairForestSpendLayoutV1 ×
            nullifier.PlannedPairForestNullifierMarkerV1 × (Option
            pair_forest.TerminalWithdrawalPlanV1) × (Option
            pair_forest.TerminalWithdrawalPlanV1) × (Option Std.Usize))
            (core.convert.FromSame solana_program_error.ProgramError) residual)
        pure (r3, runtime)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ← Trace.lift (
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (pair_forest.PairForestSpendLayoutV1 ×
          nullifier.PlannedPairForestNullifierMarkerV1 × (Option
          pair_forest.TerminalWithdrawalPlanV1) × (Option
          pair_forest.TerminalWithdrawalPlanV1) × (Option Std.Usize))
          (core.convert.FromSame solana_program_error.ProgramError) residual)
      pure (r2, runtime)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← Trace.lift (
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (pair_forest.PairForestSpendLayoutV1 ×
        nullifier.PlannedPairForestNullifierMarkerV1 × (Option
        pair_forest.TerminalWithdrawalPlanV1) × (Option
        pair_forest.TerminalWithdrawalPlanV1) × (Option Std.Usize))
        (core.convert.FromSame solana_program_error.ProgramError) residual)
    pure (r1, runtime)

theorem prepareTerminal_sdk {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (runtime : R) :
    outcome sdkDigest (prepareTerminal inst program accounts inputs rent runtime) =
      pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime := by
  unfold prepareTerminal pair_forest.prepare_terminal_marker_v1
  repeat' first
    | (apply outcome_step
       case' head =>
         first
         | apply outcome_lift
         | apply requireDelivery_sdk
         | apply planMarker_sdk
       case' tail =>
         intro arg
         try casesm core.ops.control_flow.ControlFlow _ _)
    | apply outcome_lift

#print axioms prepareTerminal_sdk

end AspisE2E.PortH.Night.Sha
