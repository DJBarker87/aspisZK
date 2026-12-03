import AspisWithdrawRelativeLoad19
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

open AspisRefine.PoolHash2 AspisRefine.PoolHash3

/-- Necessary first stage inside marker preparation. -/
theorem preparation_requires_layout19
    (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (prepared : pair_forest.PairForestSpendLayoutV1 × nullifier.PlannedPairForestNullifierMarkerV1 ×
      Option pair_forest.TerminalWithdrawalPlanV1 × Option pair_forest.TerminalWithdrawalPlanV1 × Option Usize)
    (success : pair_forest.prepare_terminal_marker_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pool (Entry18 a) inputs rent runtime = .ok (.Ok prepared,runtimeOut)) :
    ∃ is_native layout,
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a)
        inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,bind_ok] at success
  obtain ⟨is_native,hnat,success⟩ := bind_ok_inv _ _ _ success
  obtain ⟨r,hr,h1⟩ := bind_ok_inv _ _ _ success
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h1
  | Ok layout => exact ⟨is_native,layout,hnat,hr⟩

/-- Pure locations specialized through the existing POOL-HASH theorem. -/
theorem locations_one_two19 :
    aspis_statement.pool_v1.root_history.root_history_location (1#u64) = .ok ⟨0#u64,1#u16⟩ ∧
    aspis_statement.pool_v1.root_history.root_history_location (2#u64) = .ok ⟨0#u64,2#u16⟩ := by
  constructor
  · obtain ⟨loc,observed,page,slot⟩ := root_location_success (1#u64)
    have hp : loc.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page
    have hs : loc.slot = 1#u16 := by apply UScalar.eq_of_val_eq; simpa using slot
    have same : loc = ⟨0#u64,1#u16⟩ := by cases loc; simp_all
    simpa only [same] using observed
  · obtain ⟨loc,observed,page,slot⟩ := root_location_success (2#u64)
    have hp : loc.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page
    have hs : loc.slot = 2#u16 := by apply UScalar.eq_of_val_eq; simpa using slot
    have same : loc = ⟨0#u64,2#u16⟩ := by cases loc; simp_all
    simpa only [same] using observed

/-- The new load's positive index fixes the SamePage branch before marker
or registry work. This gives the exact still-unjoined primitive page site. -/
theorem layout_requires_page19
    (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (is_native : Bool) (layout : pair_forest.PairForestSpendLayoutV1)
    (indexOne : inputs.lane.tree.next_leaf_index = 1#u64)
    (success : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a)
      inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout)) :
    ∃ header, pair_forest.validate_lane_current_page pool (a 2) (a 3) inputs.lane true
      (some inputs.hints.current_page) = .ok (.Ok header) := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at3 : Slice.index_usize (Entry18 a) 3#usize = .ok (a 3) := by simp [Entry18,Slice.index_usize]
  have width : Slice.len (Entry18 a) = 18#usize := by apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have next : U64.wrapping_add (1#u64) (1#u64) = 2#u64 := by decide
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at success
  simp only [pair_capacity_value3,indexOne,width,at2,at3,next,locations_one_two19.1,locations_one_two19.2,
    lift,bind_ok] at success
  norm_num only [ge_iff_le,UScalar.le_equiv,UScalar.ofNatCore_val_eq,
    Nat.reduceLT,ite_false,ite_true] at success
  obtain ⟨r1,hr1,h1⟩ := bind_ok_inv _ _ _ success
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h1
  | Ok header => exact ⟨header,hr1⟩

#print axioms preparation_requires_layout19
#print axioms locations_one_two19
#print axioms layout_requires_page19
end AspisRefine.BorrowFix19
end
