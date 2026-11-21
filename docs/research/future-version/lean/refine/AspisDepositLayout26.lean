import AspisDepositLayer1Statement26

/-! Round 26. Index sanity for the two layouts against the emitted
constants: the account count, token start and page index used in
Statement26 are those returned by select_deposit_page_mode_v1. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix26
open Aeneas Aeneas.Std AspisX2

theorem list26_genesis (a : Nat → solana_account_info.AccountInfo) :
    list26 (layout26 .genesis) a = [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9] := rfl

theorem list26_rollover (a : Nat → solana_account_info.AccountInfo) :
    list26 (layout26 .rollover) a = [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10] := rfl

theorem settle26_genesis (a : Nat → solana_account_info.AccountInfo) :
    (Settle26 (layout26 .genesis) a).val = [a 4, a 3, a 6, a 5, a 7] := rfl

theorem settle26_rollover (a : Nat → solana_account_info.AccountInfo) :
    (Settle26 (layout26 .rollover) a).val = [a 5, a 4, a 7, a 6, a 8] := rfl

theorem system_infos26_genesis (a : Nat → solana_account_info.AccountInfo) :
    (SystemInfos26 (layout26 .genesis) a).val = [a 8, a 2, a 9] := rfl

theorem system_infos26_rollover (a : Nat → solana_account_info.AccountInfo) :
    (SystemInfos26 (layout26 .rollover) a).val = [a 9, a 3, a 10] := rfl

/-- The constants returned by the emitted selection for each mode. -/
theorem layout26_constants :
    (layout26 .genesis).count = 10 ∧ (layout26 .genesis).token = 3 ∧ (layout26 .genesis).page = 2 ∧
    (layout26 .rollover).count = 11 ∧ (layout26 .rollover).token = 4 ∧ (layout26 .rollover).page = 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Emitted constants (Funs.lean): the counts returned by the selection. -/
theorem emitted_genesis_count26 : pair_forest.FOREST_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT = 10#usize := by
  unfold pair_forest.FOREST_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT; rfl

theorem emitted_rollover_count26 : pair_forest.FOREST_DEPOSIT_ROLLOVER_ACCOUNT_COUNT = 11#usize := by
  unfold pair_forest.FOREST_DEPOSIT_ROLLOVER_ACCOUNT_COUNT; rfl

#print axioms layout26_constants
#print axioms emitted_genesis_count26
#print axioms emitted_rollover_count26
end AspisRefine.BorrowFix26
end
