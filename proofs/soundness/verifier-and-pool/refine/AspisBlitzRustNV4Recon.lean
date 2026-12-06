import AspisBlitzRustNV4Defs

/-! Part 2 (JOB nv4b): `r1_pool_adapter.reconstruct_asq8_statement` on abstract
`d : HonestSpend.Data`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std AspisX1
open AspisRefine AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable

theorem nv_reconstruct_statement
    (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (poolId regId : Array U8 32#usize)
    (bMaster bCkpt bLane : U8)
    (hOptU64 : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
      (some 1#u64) (some 1#u64) = .ok true)
    (hValidStmt : validate_pool_v1_pair_forest_terminal_statement_v1 (nvStatementWith d ckpt lane) =
      .ok (.Ok ())) :
    r1_pool_adapter.reconstruct_asq8_statement (nvRequestOf d poolId)
      { master_account := bytes32Of d.pool
        checkpoint_account := ckpt
        selected_lane_account := lane
        master := nvMasterOf d regId bMaster
        checkpoint := nvCheckpointOf d bCkpt
        selected_lane := nvLaneOf d bLane
        live_snapshot := nvLiveSnapshot d }
      (nvAfterstate d) = .ok (.Ok (nvStatementWith d ckpt lane)) := by
  have hchk : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  have hne_opt : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
      (some 1#u64) (some 1#u64) = .ok false := by
    change (do let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
                 (some 1#u64) (some 1#u64)
               Result.ok (!b)) = .ok false
    rw [hOptU64]
    simp [bind_tc_eq]
  have hne_m31 : aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne
      (m31Of d.asset) (m31Of d.asset) = .ok false := by
    simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
      core.cmp.PartialEq.ne.default, bind_tc_eq]
  have hne_m31' : core.cmp.PartialEq.ne.trait_default
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      (m31Of d.asset) (m31Of d.asset) = .ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq]
  have hValidStmt' : validate_pool_v1_pair_forest_terminal_statement_v1
      (PoolV1PairForestTerminalStatementV1.Withdrawal
        { master_account := bytes32Of d.pool
          checkpoint_account := ckpt
          selected_lane_account := lane
          output_lane := nvOutputLane d
          checkpoint_sequence := 0#u64
          historical_global_anchor := digestOf (HonestSpend.statement d).anchor
          lane_transition :=
            { live_snapshot :=
                { pool := bytes32Of d.pool
                  deployment_domain := bytes32Of d.domain
                  sequence := 0#u64
                  next_pair_index := 0#u64
                  current_root := emptyRoot20Rust
                  frontier := emptyRootsRust }
              candidate_afterstate :=
                { next_pair_index := 1#u64
                  next_root := digestOf (HonestSpend.statement d).nextRoot
                  next_frontier := nvNextFrontierRust d } } }
        (nvWithdrawalPub d)) = .ok (.Ok ()) := hValidStmt
  have hasset : (nvWithdrawalPub d).asset_id = m31Of d.asset := rfl
  unfold r1_pool_adapter.reconstruct_asq8_statement r1_pool_adapter.asq8_common
    r1_pool_adapter.withdrawal_statement_box
  simp! only [nvRequestOf, nvMasterOf, nvMasterIdentityOf, nvCheckpointOf, nvLaneOf,
    nvLiveSnapshot, nvAfterstate,
    hchk, hne_opt, hasset, hne_m31, hne_m31', hValidStmt',
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    lift, bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok,
    Bool.false_eq_true, ite_false, ite_true, eq_self_iff_true, ↓reduceIte]
  rfl

#check @nv_reconstruct_statement
#print axioms nv_reconstruct_statement
end AspisBlitzRustNV
end
