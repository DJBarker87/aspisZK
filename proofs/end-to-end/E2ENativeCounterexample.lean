import AspisNativePhysicalSeq

/-!
# E2ENativeCounterexample — Machine-Checked Counterexample for Finding 1b

Proves that the `hAfter` hypothesis of `AspisRefine.NativeSol.NativeObservedTxClass.nativeWithdraw`
(`proofs/soundness/verifier-and-pool/refine/AspisNativePhysicalSeq.lean:131-138`),
`nativeTransferFee` (`:169-176`), and `nativeWithdrawFee` (`:207-218`) — and the identical fields in
`OracleNativeTxClass` (`proofs/end-to-end/E2ENativeDebitsJoin.lean:497-504,535-542,573-584`) —
is **unsatisfiable (empty)** on every real `ASQ8` terminal transaction (where `accounts` has
`≥ 3` or `≥ 4` entries and `accounts[0].key ≠ accounts[1].key`).

Cause: `hAfter` universally quantifies over every `layout : pair_forest.PairForestSpendLayoutV1`
without constraining `layout` to be the output of `plan_pair_forest_spend_layout_v1`, so
instantiating `token_start = 0#usize` forces `accounts[0].key = vaultKey` while `token_start =
1#usize` forces `accounts[1].key = vaultKey`.

Zero `sorry`, zero `native_decide`, zero new axioms, zero edits outside `proofs/end-to-end/`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.Exhaustiveness

open Aeneas Aeneas.Std Result AspisX2
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13

/-- **Machine-checked counterexample (Finding 1b, `nativeWithdraw` & `nativeTransferFee`)**:
The `hAfter` hypothesis of `AspisRefine.NativeSol.NativeObservedTxClass.nativeWithdraw`
(`AspisNativePhysicalSeq.lean:131-138`) and `nativeTransferFee` (`:169-176`) is **unsatisfiable**
on every `accounts` slice with `≥ 3` entries whose first two accounts have distinct keys
(`accounts[0].key ≠ accounts[1].key`, which holds for every real `ASQ8` terminal transaction where
`accounts[0] = master` and `accounts[1] = checkpoint`) whenever
`∃ wAmt : U64, wAmt.val = wit * NATIVE_SOL_UNIT`. -/
theorem nativeObserved_withdraw_hAfter_unsatisfiable
    (vaultKey : solana_pubkey.Pubkey) (wit : Nat) (t : ObservedTransaction13)
    (post : TransferLamportsPostState)
    (accounts : Slice solana_account_info.AccountInfo)
    (a0 a1 a2 : solana_account_info.AccountInfo)
    (h0 : Slice.index_usize accounts 0#usize = .ok a0)
    (h1 : Slice.index_usize accounts 1#usize = .ok a1)
    (h2 : Slice.index_usize accounts 2#usize = .ok a2)
    (hDistinct : a0.key ≠ a1.key)
    (wAmt : U64) (hAmt : wAmt.val = wit * NATIVE_SOL_UNIT)
    (hAfter : ∀ (vault_account dest_account : solana_account_info.AccountInfo)
        (layout : pair_forest.PairForestSpendLayoutV1)
        (wplan : vault.NativeWithdrawalTransferPlanV1),
      Slice.index_usize accounts layout.token_start = .ok vault_account →
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account →
      wplan.amount.val = wit * NATIVE_SOL_UNIT →
      vault_account.key = vaultKey ∧
      t.1.after = post vault_account dest_account wplan.amount t.1.before) :
    False := by
  let lay0 : pair_forest.PairForestSpendLayoutV1 := {
    page := .Genesis, marker_index := 0#usize, payer_index := 0#usize,
    system_program_index := 0#usize, registry_start := 0#usize, verifier_index := 0#usize,
    proof_index := 0#usize, verifier_checkpoint_index := none,
    delivery_sysvar_index := 0#usize, token_start := 0#usize
  }
  let lay1 : pair_forest.PairForestSpendLayoutV1 := { lay0 with token_start := 1#usize }
  let wp : vault.NativeWithdrawalTransferPlanV1 := {
    vault := vaultKey, destination := vaultKey, amount := wAmt,
    vault_before := 0#u64, vault_after := 0#u64,
    destination_before := 0#u64, destination_after := 0#u64
  }
  have h01 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    cases System.Platform.numBits_eq <;> simp [UScalar.size, Usize.size, Usize.numBits, *]
  have h11 : Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    cases System.Platform.numBits_eq <;> simp [UScalar.size, Usize.size, Usize.numBits, *]
  have hk0 : a0.key = vaultKey := (hAfter a0 a1 lay0 wp h0 (by simpa [lay0, h01] using h1) hAmt).1
  have hk1 : a1.key = vaultKey := (hAfter a1 a2 lay1 wp h1 (by simpa [lay1, lay0, h11] using h2) hAmt).1
  exact hDistinct (hk0.trans hk1.symm)

/-- **Machine-checked counterexample (Finding 1b, `nativeWithdrawFee`)**:
The `hAfter` hypothesis of `AspisRefine.NativeSol.NativeObservedTxClass.nativeWithdrawFee`
(`AspisNativePhysicalSeq.lean:207-218`) is likewise **unsatisfiable** on every `accounts` slice
with `≥ 4` entries whose first two accounts have distinct keys (`accounts[0].key ≠ accounts[1].key`),
given any `pub : PoolV1WithdrawalPublicV1`. -/
theorem nativeObserved_withdrawFee_hAfter_unsatisfiable
    (vaultKey : solana_pubkey.Pubkey) (t : ObservedTransaction13)
    (post : TransferLamportsPostState)
    (accounts : Slice solana_account_info.AccountInfo)
    (a0 a1 a2 a3 : solana_account_info.AccountInfo)
    (h0 : Slice.index_usize accounts 0#usize = .ok a0)
    (h1 : Slice.index_usize accounts 1#usize = .ok a1)
    (h2 : Slice.index_usize accounts 2#usize = .ok a2)
    (h3 : Slice.index_usize accounts 3#usize = .ok a3)
    (hDistinct : a0.key ≠ a1.key)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hAfter : ∀ (vault_account dest_account payout_account : solana_account_info.AccountInfo)
        (layout : pair_forest.PairForestSpendLayoutV1)
        (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
        (wplan fplan : vault.NativeWithdrawalTransferPlanV1),
      Slice.index_usize accounts layout.token_start = .ok vault_account →
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account →
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payout_account →
      (dest_account.key = payout_account.key →
        (t.1.before payout_account.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64) ∧
      vault_account.key = vaultKey ∧
      t.1.after = post vault_account payout_account fplan.amount
        (post vault_account dest_account wplan.amount t.1.before)) :
    False := by
  let lay0 : pair_forest.PairForestSpendLayoutV1 := {
    page := .Genesis, marker_index := 0#usize, payer_index := 0#usize,
    system_program_index := 0#usize, registry_start := 0#usize, verifier_index := 0#usize,
    proof_index := 0#usize, verifier_checkpoint_index := none,
    delivery_sysvar_index := 0#usize, token_start := 0#usize
  }
  let lay1 : pair_forest.PairForestSpendLayoutV1 := { lay0 with token_start := 1#usize }
  let wp : vault.NativeWithdrawalTransferPlanV1 := {
    vault := vaultKey, destination := vaultKey, amount := 0#u64,
    vault_before := 0#u64, vault_after := 0#u64,
    destination_before := 0#u64, destination_after := 0#u64
  }
  have h01 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    cases System.Platform.numBits_eq <;> simp [UScalar.size, Usize.size, Usize.numBits, *]
  have h02 : Std.Usize.wrapping_add 0#usize 2#usize = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    cases System.Platform.numBits_eq <;> simp [UScalar.size, Usize.size, Usize.numBits, *]
  have h11 : Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    cases System.Platform.numBits_eq <;> simp [UScalar.size, Usize.size, Usize.numBits, *]
  have h12 : Std.Usize.wrapping_add 1#usize 2#usize = 3#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    cases System.Platform.numBits_eq <;> simp [UScalar.size, Usize.size, Usize.numBits, *]
  have hk0 : a0.key = vaultKey :=
    (hAfter a0 a1 a2 lay0 pub wp wp h0 (by simpa [lay0, h01] using h1) (by simpa [lay0, h02] using h2)).2.1
  have hk1 : a1.key = vaultKey :=
    (hAfter a1 a2 a3 lay1 pub wp wp h1 (by simpa [lay1, lay0, h11] using h2) (by simpa [lay1, lay0, h12] using h3)).2.1
  exact hDistinct (hk0.trans hk1.symm)

end AspisE2E.Exhaustiveness
end
