import AspisPoolLayoutChecks

namespace AspisRefine.Pool.FeeV2
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

private theorem small_add (x y : Usize) (h : x.val + y.val ≤ 32) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  have hs : 32 < Usize.size := by scalar_tac
  exact Nat.mod_eq_of_lt (by simpa using (show x.val + y.val < Usize.size by omega))

/-- The emitted successful fee layout separates the payout from the vault and
from the withdrawal destination (the latter is token_start + 2). These are
readable original account positions, before the helper clones any infos. -/
theorem fee_layout_accounts_distinct
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal : Bool) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (vault payout destination : solana_account_info.AccountInfo)
    (h : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal true hints =
      .ok (.Ok layout))
    (hv : Slice.index_usize accounts (Usize.wrapping_add layout.token_start 1#usize) = .ok vault)
    (hp : Slice.index_usize accounts
      (Usize.wrapping_add (Usize.wrapping_add layout.token_start 4#usize)
        (core.convert.num.FromUsizeBool.from withdrawal)) = .ok payout)
    (hd : Slice.index_usize accounts (Usize.wrapping_add layout.token_start 2#usize) = .ok destination) :
    payout.key ≠ vault.key ∧ payout.key ≠ destination.key := by
  obtain ⟨hu,hm,_,ht,_⟩ := spend_layout_checks program accounts lane withdrawal true hints layout h
  have hs : layout.token_start.val ≤ 12 := by omega
  have hb : (core.convert.num.FromUsizeBool.from withdrawal).val ≤ 1 := by
    cases withdrawal <;> decide
  have h1 := small_add layout.token_start 1#usize (by simp; omega)
  have h2 := small_add layout.token_start 2#usize (by simp; omega)
  have h4 := small_add layout.token_start 4#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at h1 h2 h4
  have hshift := small_add (Usize.wrapping_add layout.token_start 4#usize)
    (core.convert.num.FromUsizeBool.from withdrawal) (by omega)
  constructor
  · exact unique_accounts_disjoint eqContract accounts hu _ _ payout vault
      (by intro he; have hv := congrArg UScalar.val he; omega) hp hv
  · exact unique_accounts_disjoint eqContract accounts hu _ _ payout destination
      (by intro he; have hv := congrArg UScalar.val he; omega) hp hd

#print axioms fee_layout_accounts_distinct
end AspisRefine.Pool.FeeV2
