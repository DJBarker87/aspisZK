import E2EPortHL5SatNative
import E2EPortHL5NightVault

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool.Logged28 AspisE2E.PortH.G3 AspisE2E.PortH.M1

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {n : Nine} (x : Input n)

def freshVaultPlan : pair_forest.InitializePlanV1 :=
  { x.plan with vault_preparation := .CreateAndInitialize }

private theorem lane_with_fresh_vault (i : Fin 8) (L : List (CallRecord RS)) :
    pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
      x.freshVaultPlan (laneId i) (some n.sys) ((), L) =
      .ok (.Ok (some n.sys, some (n.atLane i).fresh),
        ((), L ++ [(n.atLane i).recOA (n.infos (n.atLane i)) (n.seeds (n.atLane i))])) := by
  have he :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.freshVaultPlan (laneId i) (some n.sys) ((), L) =
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.plan (laneId i) (some n.sys) ((), L) := rfl
  exact he.trans (x.lane i L)

/-- Instantiate the source account helper with the separate fresh-vault
plan. The vault is created last and its copy is checked by the vault helper,
so the returned master and lane records remain the same nine records. -/
theorem accounts_with_fresh_vault {c : CallRecord RS}
    (hv : ∀ L, processor.initialize_native_vault_account (logged solana) ((), L)
      n.pool x.plan.expected_master x.va x.pa n.sys x.sy .CreateAndInitialize x.rent =
        .ok (.Ok (), ((), L ++ [c]))) :
    pair_forest.create_native_initialize_accounts_v1 (logged solana) n.pool x.accounts
      x.freshVaultPlan x.rent ((), []) =
        .ok (.Ok n.created, ((), n.batch.calls n.jobs ++ [c])) := by
  have hm := x.master_call
  unfold masterSeeds singleByte at hm
  have mainPrep : x.freshVaultPlan.master_preparation = .CreateOrAllocateSystemOwned := x.masterPrep
  have mainBump : x.freshVaultPlan.master_bump = x.plan.master_bump := rfl
  have master : x.freshVaultPlan.expected_master = x.plan.expected_master := rfl
  have vaultPrep : x.freshVaultPlan.vault_preparation = .CreateAndInitialize := rfl
  have lane0 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.freshVaultPlan 0#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 0).fresh),
          ((), L ++ [(n.atLane 0).recOA (n.infos (n.atLane 0)) (n.seeds (n.atLane 0))])) :=
    x.lane_with_fresh_vault 0 L
  have lane1 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.freshVaultPlan 1#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 1).fresh),
          ((), L ++ [(n.atLane 1).recOA (n.infos (n.atLane 1)) (n.seeds (n.atLane 1))])) :=
    x.lane_with_fresh_vault 1 L
  have lane2 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.freshVaultPlan 2#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 2).fresh),
          ((), L ++ [(n.atLane 2).recOA (n.infos (n.atLane 2)) (n.seeds (n.atLane 2))])) :=
    x.lane_with_fresh_vault 2 L
  have lane3 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.freshVaultPlan 3#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 3).fresh),
          ((), L ++ [(n.atLane 3).recOA (n.infos (n.atLane 3)) (n.seeds (n.atLane 3))])) :=
    x.lane_with_fresh_vault 3 L
  have lane4 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.freshVaultPlan 4#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 4).fresh),
          ((), L ++ [(n.atLane 4).recOA (n.infos (n.atLane 4)) (n.seeds (n.atLane 4))])) :=
    x.lane_with_fresh_vault 4 L
  have lane5 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.freshVaultPlan 5#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 5).fresh),
          ((), L ++ [(n.atLane 5).recOA (n.infos (n.atLane 5)) (n.seeds (n.atLane 5))])) :=
    x.lane_with_fresh_vault 5 L
  have lane6 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.freshVaultPlan 6#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 6).fresh),
          ((), L ++ [(n.atLane 6).recOA (n.infos (n.atLane 6)) (n.seeds (n.atLane 6))])) :=
    x.lane_with_fresh_vault 6 L
  have lane7 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.freshVaultPlan 7#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 7).fresh),
          ((), L ++ [(n.atLane 7).recOA (n.infos (n.atLane 7)) (n.seeds (n.atLane 7))])) :=
    x.lane_with_fresh_vault 7 L
  unfold pair_forest.create_native_initialize_accounts_v1
  simp only [x.masterInput.entry, x.vaAt, x.paAt, x.syAt, mainPrep, mainBump, master, vaultPrep,
    processor.FreshPdaPreparationV1.Insts.CoreCmpPartialEqFreshPdaPreparationV1.eq,
    bind_ok, decide_true, ↓reduceIte, x.native, x.mintRead, lift,
    pair_forest.initialize_payer_owner_v1, x.paFlags.paOwn,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    hm, Aeneas.Std.uncurry, core.result.Result.Insts.CoreOpsTry.branch,
    lane0, lane1, lane2, lane3, lane4, lane5, lane6, lane7, hv]
  unfold created
  simp only [jobs_eq]
  rfl

#print axioms accounts_with_fresh_vault
end AspisE2E.PortH.L5.Sat.Nine.Input
