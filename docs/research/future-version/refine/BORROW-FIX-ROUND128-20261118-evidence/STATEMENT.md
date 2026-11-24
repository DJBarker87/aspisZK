# Statement

```lean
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
    bytes 0 = master ∧ bytes 11 = mint ∧ bytes 15 = tokenBytes
```
