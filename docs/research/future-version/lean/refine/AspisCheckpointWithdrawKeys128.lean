import AspisCheckpointWithdrawClass125

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix128
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix19 AspisRefine.BorrowFix20 AspisRefine.BorrowFix22

/-- The byte table chosen by the withdrawal witness is fixed by its account keys. -/
theorem checkpoint_withdraw_keys128
    (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo)
    (bytes : Fin 18 → Array U8 32#usize)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts22 pool token loader system nativeLoader registryKey raw) i) = .ok (bytes i))
    (master mint tokenBytes : Array U8 32#usize)
    (masterRead : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok master)
    (mintRead : solana_pubkey.Pubkey.to_bytes (raw 11).key = .ok mint)
    (tokenRead : solana_pubkey.Pubkey.to_bytes (raw 15).key = .ok tokenBytes) :
    bytes 0 = master ∧ bytes 11 = mint ∧ bytes 15 = tokenBytes := by
  have h0 : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok (bytes 0) := by
    simpa [Key19, Accounts22] using returned 0
  have h11 : solana_pubkey.Pubkey.to_bytes (raw 11).key = .ok (bytes 11) := by
    simpa [Key19, Accounts22] using returned 11
  have h15 : solana_pubkey.Pubkey.to_bytes (raw 15).key = .ok (bytes 15) := by
    simpa [Key19, Accounts22] using returned 15
  exact ⟨Result.ok_injective (h0.symm.trans masterRead),
    Result.ok_injective (h11.symm.trans mintRead), Result.ok_injective (h15.symm.trans tokenRead)⟩

#print axioms checkpoint_withdraw_keys128
end AspisRefine.BorrowFix128
end
