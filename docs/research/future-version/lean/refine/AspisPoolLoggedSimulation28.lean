import AspisPoolLoggedRuntime28

namespace AspisRefine.Pool.Logged28
open Aeneas Aeneas.Std AspisX2

open Lean Meta Elab Tactic in
elab "guard_project_bind" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOf ``Projects do throwError "not a projection goal"
  let x := t.getAppArgs[3]!
  unless x.isAppOf ``Aeneas.Std.bind || x.isAppOf ``Bind.bind do
    throwError "not a monadic bind"

/-- Structural proof procedure: compose monadic projections, split only source
control flow, and use the primitive logging equation. No arithmetic is reduced. -/
macro "project_eval" : tactic => `(tactic|
  repeat' first
  | exact projects_refl _
  | exact appendCall_projects _ _ _ _
  | apply projects_return
  | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry, eraseState, id_eq, logged])
  | (guard_project_bind; apply projects_bind (erase := id))
  | (guard_project_bind; apply projects_bind (erase := eraseState))
  | (intro logValue; try casesm* _ × _)
  | split)

theorem seed_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R))
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (rent : solana_rent.Rent) :
    Projects eraseState
      (processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst)
        (r,log) payer account base seed system size owner seeds rent)
      (processor.create_or_allocate_with_seed_copy_with_rent_v1 inst
        r payer account base seed system size owner seeds rent) := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1
  project_eval

theorem marker_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R)) (program : solana_pubkey.Pubkey)
    (master : solana_account_info.AccountInfo) (seeds : Slice (Slice U8))
    (marker payer system : solana_account_info.AccountInfo)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent) :
    Projects eraseState
      (processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst)
        (r,log) program master seeds marker payer system planned rent)
      (processor.create_pair_forest_nullifier_marker_if_needed_v1 inst
        r program master seeds marker payer system planned rent) := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1
  project_eval
  all_goals exact seed_simulation _ _ _ _ _ _ _ _ _ _ _ _

theorem prepare_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (r : R) (log : List (CallRecord R)) :
    Projects eraseState
      (pair_forest.prepare_terminal_marker_v1 (logged inst) program accounts inputs rent (r,log))
      (pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r) := by
  unfold pair_forest.prepare_terminal_marker_v1
  project_eval
  all_goals exact marker_simulation _ _ _ _ _ _ _ _ _ _ _

theorem settle_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1) :
    Projects eraseState
      (pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,log) accounts master start plan)
      (pair_forest.settle_terminal_withdrawal_v1 inst r accounts master start plan) := by
  unfold pair_forest.settle_terminal_withdrawal_v1
  project_eval

theorem fee_settle_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize) (withdrawal : Bool)
    (plan : pair_forest.TerminalWithdrawalPlanV1) :
    Projects eraseState
      (pair_forest.settle_terminal_fee_v1 (logged inst) (r,log) accounts master start withdrawal plan)
      (pair_forest.settle_terminal_fee_v1 inst r accounts master start withdrawal plan) := by
  unfold pair_forest.settle_terminal_fee_v1
  project_eval
  all_goals exact settle_simulation _ _ _ _ _ _ _

/-- Host state is independent and is preserved as well as the runtime state. -/
def eraseHost {R H A : Type} (v : A × (R × List (CallRecord R)) × H) : A × R × H :=
  (v.1, v.2.1.1, v.2.2)

theorem handler_host_simulation {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (r : R) (log : List (CallRecord R)) (host : H) :
    Projects eraseHost
      (pair_forest.process_pair_forest_terminal_with_host_v1 (logged inst) hostInst
        program accounts data slot rent (r,log) host)
      (pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst
        program accounts data slot rent r host) := by
  unfold pair_forest.process_pair_forest_terminal_with_host_v1
  project_eval
  all_goals first
  | exact prepare_simulation _ _ _ _ _ _ _
  | exact settle_simulation _ _ _ _ _ _ _
  | exact fee_settle_simulation _ _ _ _ _ _ _ _
  | (apply projects_return)

/-- Exact emitted public handler, arbitrary runtime and arbitrary initial log.
The projection equality includes rejection, abort, divergence and visible effects. -/
theorem handler_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (r : R) (log : List (CallRecord R)) :
    Projects eraseState
      (pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent (r,log))
      (pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r) := by
  unfold pair_forest.process_pair_forest_terminal_v1
  apply projects_bind (erase := eraseHost)
  · exact handler_host_simulation _ _ _ _ _ _ _ _ _ _
  · rintro ⟨a,⟨s,l⟩,h⟩
    apply projects_return

#print axioms seed_simulation
#print axioms marker_simulation
#print axioms prepare_simulation
#print axioms settle_simulation
#print axioms fee_settle_simulation
#print axioms handler_host_simulation
#print axioms handler_simulation
end AspisRefine.Pool.Logged28
