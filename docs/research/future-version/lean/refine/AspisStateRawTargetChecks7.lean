import AspisStateRawBounds6
import AspisStateEntryOwner11
import AspisStateSeededMarker9

/-! Source admission checks used for F4. The state is the raw frame entry;
key exclusion obtained here is independent of any later primitive state. -/
noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

def Safe7 (pool : solana_pubkey.Pubkey) (before : PhysicalAccountState)
    (a : solana_account_info.AccountInfo) : Prop :=
  ¬ Fold8.ExistingMarker8 pool before a.key

theorem fresh_safe7
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (owner : a.owner = (before a.key).copied_owner)
    (expected : solana_pubkey.Pubkey) (size : Usize) (prep : processor.FreshPdaPreparationV1)
    (h : processor.plan_fresh_program_pda a pool expected size = .ok (.Ok prep)) :
    Safe7 pool before a := fun marker =>
  Runtime6.fresh_plan_excludes_occupied eqRow before borrow pool a owner expected size prep h marker.1

theorem zeroed_safe7
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (h : pair_forest.account_is_zeroed_program_page a pool = .ok (.Ok true)) :
    Safe7 pool before a := by
  intro marker
  unfold pair_forest.account_is_zeroed_program_page at h
  trace_steps h
  all_goals
    have bytes := borrow a _ _ _ (by assumption) (by assumption)
    dsimp only at bytes
    have nonzero := marker.1.2
    simp_all only [Result.ok.injEq, core.result.Result.Ok.injEq, Bool.false_eq_true]

theorem page_size7 :
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES = .ok 8256#usize := by
  simp only [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY_LOG2,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_HEADER_BYTES]
  have shift : (1#usize <<< 8#u8) = (Result.ok 256#usize) := by
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
    have small : 8 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    simp only [UScalar.ofNatCore_val_eq, UScalarTy.Usize_numBits_eq, small, ite_true]
    congr 1
    apply UScalar.val_eq_imp
    simp [UScalar.val, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt,
      show 256 < 2 ^ System.Platform.numBits by cases System.Platform.numBits_eq <;> simp_all]
  rw [shift]
  simp only [bind_ok]
  rw [AspisRefine.Parser.usize_mul_result 32#usize 256#usize 8192#usize (by rfl)]
  simp only [bind_ok]
  exact AspisRefine.Parser.usize_add_result 64#usize 8192#usize 8256#usize (by rfl)

theorem page_208_rejected7 (bytes : Slice U8) (pool : solana_pubkey.Pubkey) (n : U64)
    (size : bytes.val.length = 208) (header : history.RootPageHeaderV1)
    (h : history.validate_root_page_bytes bytes pool n = .ok (.Ok header)) : False := by
  unfold history.validate_root_page_bytes at h
  rw [page_size7] at h
  simp only [bind_ok] at h
  have different : (Slice.len bytes != 8256#usize) = true := by
    apply bne_iff_ne.mpr
    intro same
    have values := congrArg UScalar.val same
    simp only [Slice.len, Usize.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, size] at values
    omega
  simp only [different,ite_true] at h
  trace_steps h

theorem validated_page_safe7
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (la a : solana_account_info.AccountInfo)
    (lane : PoolV1PairForestLaneStateV1) (writable : Bool) (bump : Option U8)
    (header : history.RootPageHeaderV1)
    (h : pair_forest.validate_lane_current_page pool la a lane writable bump = .ok (.Ok header)) :
    Safe7 pool before a := by
  intro marker
  unfold pair_forest.validate_lane_current_page at h
  trace_steps h
  all_goals
    have bytes := borrow a _ _ _ (by assumption) (by assumption)
    dsimp only at bytes
    exact page_208_rejected7 _ _ _ (bytes ▸ marker.2.1) _ (by assumption)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @fresh_safe7
#check @zeroed_safe7
#check @validated_page_safe7
#print axioms fresh_safe7
#print axioms zeroed_safe7
#print axioms page_size7
#print axioms page_208_rejected7
#print axioms validated_page_safe7
end AspisRefine.State.RawTargets7
end
