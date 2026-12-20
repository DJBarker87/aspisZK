import E2EPortHL5SatEntry
/-! Evaluate the logged native all-create helper symbolically. The existing
vault branch is selected by the supplied plan. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable

open AspisRefine.State.Log5
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

namespace Nine
variable {n : Nine}

def created (n : Nine) : pair_forest.InitializeCreatedV1 :=
  ⟨Array.make 9#usize (Batch.copies n.jobs)
    (by change (Batch.copies n.batch.jobs).length = 9; rw [Batch.copies, List.length_map, n.shape.1])⟩

theorem created_val : n.created.created.val = Batch.copies n.jobs := by
  rw [created, Array.make_val]

theorem jobs_eq : n.jobs =
    [n.first, n.atLane 0, n.atLane 1, n.atLane 2, n.atLane 3,
     n.atLane 4, n.atLane 5, n.atLane 6, n.atLane 7] := by
  rw [jobs, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  apply List.ext_getElem
  · rw [List.length_map, n.eight]; rfl
  · intro i hi _
    rw [List.getElem_map]
    rw [List.length_map, n.eight] at hi
    interval_cases i <;> rfl

namespace Input
variable (x : Input n)

theorem master_call :
    processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) ((), [])
      x.pa n.sys x.ma x.sy 384#usize n.pool (masterSeeds x.mintBytes x.plan.master_bump) =
      .ok (.Ok (n.sys, n.first.fresh), ((), [n.first.recOA (n.infos n.first) (n.seeds n.first)])) :=
  x.slot (f := n.first) (List.mem_cons_self ..) x.masterInput
    (by apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl) x.masterMinimum []

theorem vault_call (L : List (CallRecord RS)) :
    processor.initialize_native_vault_account (logged solana) ((), L) n.pool x.plan.expected_master
      x.va x.pa n.sys x.sy x.plan.vault_preparation x.rent = .ok (.Ok (), ((), L)) := by
  simp only [processor.initialize_native_vault_account, x.vaultPrep,
    processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq, bind_ok, decide_true, ↓reduceIte]

theorem accounts_run :
    pair_forest.create_native_initialize_accounts_v1 (logged solana) n.pool x.accounts x.plan x.rent ((), []) =
      .ok (.Ok n.created, ((), n.batch.calls n.jobs)) := by
  have hm := x.master_call
  unfold masterSeeds singleByte at hm
  have h0 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.plan 0#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 0).fresh),
          ((), L ++ [(n.atLane 0).recOA (n.infos (n.atLane 0)) (n.seeds (n.atLane 0))])) :=
    x.lane 0 L
  have h1 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.plan 1#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 1).fresh),
          ((), L ++ [(n.atLane 1).recOA (n.infos (n.atLane 1)) (n.seeds (n.atLane 1))])) :=
    x.lane 1 L
  have h2 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.plan 2#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 2).fresh),
          ((), L ++ [(n.atLane 2).recOA (n.infos (n.atLane 2)) (n.seeds (n.atLane 2))])) :=
    x.lane 2 L
  have h3 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.plan 3#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 3).fresh),
          ((), L ++ [(n.atLane 3).recOA (n.infos (n.atLane 3)) (n.seeds (n.atLane 3))])) :=
    x.lane 3 L
  have h4 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.plan 4#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 4).fresh),
          ((), L ++ [(n.atLane 4).recOA (n.infos (n.atLane 4)) (n.seeds (n.atLane 4))])) :=
    x.lane 4 L
  have h5 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.plan 5#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 5).fresh),
          ((), L ++ [(n.atLane 5).recOA (n.infos (n.atLane 5)) (n.seeds (n.atLane 5))])) :=
    x.lane 5 L
  have h6 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.plan 6#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 6).fresh),
          ((), L ++ [(n.atLane 6).recOA (n.infos (n.atLane 6)) (n.seeds (n.atLane 6))])) :=
    x.lane 6 L
  have h7 (L : List (CallRecord RS)) :
      pair_forest.create_native_initialize_lane_if_needed_v1 (logged solana) n.pool x.accounts
        x.plan 7#usize (some n.sys) ((), L) =
        .ok (.Ok (some n.sys, some (n.atLane 7).fresh),
          ((), L ++ [(n.atLane 7).recOA (n.infos (n.atLane 7)) (n.seeds (n.atLane 7))])) :=
    x.lane 7 L

  unfold pair_forest.create_native_initialize_accounts_v1
  simp only [x.masterInput.entry, x.vaAt, x.paAt, x.syAt, x.masterPrep,
    processor.FreshPdaPreparationV1.Insts.CoreCmpPartialEqFreshPdaPreparationV1.eq,
    bind_ok, decide_true, ↓reduceIte, x.native, x.mintRead, lift,
    pair_forest.initialize_payer_owner_v1, x.paFlags.paOwn,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    hm, Aeneas.Std.uncurry, core.result.Result.Insts.CoreOpsTry.branch,
    h0, h1, h2, h3, h4, h5, h6, h7, x.vault_call]
  unfold created
  simp only [jobs_eq]
  rfl

#print axioms accounts_run
end Input
end Nine
end AspisE2E.PortH.L5.Sat
