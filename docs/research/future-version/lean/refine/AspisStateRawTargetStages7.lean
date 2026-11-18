import AspisStateRawTargetPlans7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

variable (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey)
include borrow

theorem fitted_image_safe7 {n : Usize} (a : solana_account_info.AccountInfo)
    (image : Array U8 n) (len start stop : Usize)
    (read : pair_forest.account_data_len_v1 a = .ok (.Ok len))
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len (Array.to_slice image)) = .ok true)
    (large : 208 < n.val) : Safe7 pool before a := by
  have checked := range_facts _ _ _ _ fit
  apply read_range_safe7 before borrow pool a len start stop _ read checked
  have imageSize : (Array.to_slice image).val.length = n.val := by simp
  have width := checked.2.1
  omega

theorem deposit_lane_safe7 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo) (writable : Usize)
    (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts writable created mode inputs initial = .ok (.Ok (),out)) :
    ∃ a, Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok a ∧ Safe7 pool before a := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    refine ⟨_,by assumption,?_⟩
    exact fitted_image_safe7 before borrow pool _ inputs.next_lane_image _ _ _ (by assumption) (by assumption) (by decide)

theorem terminal_lane_safe7 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo) (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : PoolV1PairForestLaneStateV1) (verified : pair_forest.TerminalVerifiedV1)
    (image : Array U8 208#usize) (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
    ∃ a, Slice.index_usize accounts 2#usize = .ok a ∧ Safe7 pool before a := by
  unfold terminalWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    refine ⟨_,by assumption,?_⟩
    exact fitted_image_safe7 before borrow pool _ verified.next_lane_image _ _ _ (by assumption) (by assumption) (by decide)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @fitted_image_safe7
#check @deposit_lane_safe7
#check @terminal_lane_safe7
#print axioms fitted_image_safe7
#print axioms deposit_lane_safe7
#print axioms terminal_lane_safe7
end AspisRefine.State.RawTargets7
end
