# Round 10 — complete theorem statements

Status: target not yet established. These are conditional local/source-projection reductions, not deployment instances or conservation. Definitions and proofs are in the linked new sources; runtime and SPL hypotheses are expanded there.

## RuntimeOwnerChange8_satisfier

[contracts/RuntimeOwnerChange8.lean:32](../lean/refine/contracts/RuntimeOwnerChange8.lean#L32)

```lean
theorem RuntimeOwnerChange8_satisfier (owner : solana_pubkey.Pubkey) :
    RuntimeOwnerChange8 owner owner true []
```

## RuntimeOwnerChange8_violator

[contracts/RuntimeOwnerChange8.lean:36](../lean/refine/contracts/RuntimeOwnerChange8.lean#L36)

```lean
theorem RuntimeOwnerChange8_violator (program owner : solana_pubkey.Pubkey)
    (foreign : program ≠ owner) : ¬ RuntimeOwnerChange8 program owner true []
```

## direct_owner8

[AspisVaultClosePrefix10.lean:74](../lean/refine/AspisVaultClosePrefix10.lean#L74)

```lean
theorem direct_owner8 (writes : Writes6) (exec : Exec6)
    (token key : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (e : Execution21) (raw : Raw6 writes exec e) (source : TokenWrites8 ix e)
    (notClose : ¬ Closes8 ix key) (entry : (e.pre key).copied_owner = token) :
    (e.post key).copied_owner = token ∧ AllOwners8 token key e
```

## end_unstopped8

[AspisVaultClosePrefix10.lean:91](../lean/refine/AspisVaultClosePrefix10.lean#L91)

```lean
theorem end_unstopped8 (writes : Writes6) (exec : Exec6)
    (token key : solana_pubkey.Pubkey) (e : Execution21)
    (raw : Raw6 writes exec e) (notStopped : stops8 token key e = false) :
    prefixEnd8 token key e = e.post
```

## receipt_append8

[AspisVaultClosePrefix10.lean:110](../lean/refine/AspisVaultClosePrefix10.lean#L110)

```lean
theorem receipt_append8 (token key : solana_pubkey.Pubkey) (xs ys : List Receipt1)
    (a b c : Option Nat) (first : ReceiptFold7 token key xs a b)
    (second : ReceiptFold7 token key ys b c) : ReceiptFold7 token key (xs ++ ys) a c
```

## close_prefix10

[AspisVaultClosePrefix10.lean:123](../lean/refine/AspisVaultClosePrefix10.lean#L123)

```lean
theorem close_prefix10 (writes : Writes6) (exec : Exec6)
    (writable : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool)
    (token key program : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (e : Execution21) (raw : Raw6 writes exec e)
    (runtime : Runtime8 writable program e)
    (source : AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token e)
    (domain : AmountDomain6 token key e)
    (foreign : program ≠ token) (entry : (e.pre key).copied_owner = token)
    (ancestors : List solana_pubkey.Pubkey) :
    (prefixEnd8 token key e key).copied_owner = token ∧
    PrefixOwners8 token key e ∧
    ReceiptFold7 token key (prefixReceipts8 token key ancestors e)
      (vaultAmount1 (e.pre key)) (vaultAmount1 (prefixEnd8 token key e key))
```

## all_occurrences10

[AspisVaultClosePrefix10.lean:194](../lean/refine/AspisVaultClosePrefix10.lean#L194)

```lean
theorem all_occurrences10 (path : List Nat) (ancestors : List solana_pubkey.Pubkey)
    (e : Execution21) :
    allReceipts10 ancestors e = (occurrences6 path ancestors e).map Occurrence6.receipt
```

## direct_receipts10

[AspisVaultClosePrefix10.lean:209](../lean/refine/AspisVaultClosePrefix10.lean#L209)

```lean
theorem direct_receipts10 (ix : solana_instruction.Instruction) (e : Execution21)
    (source : TokenWrites8 ix e) (ancestors : List solana_pubkey.Pubkey) :
    allReceipts10 ancestors e = []
```

## receipt_prefix10

[AspisVaultClosePrefix10.lean:220](../lean/refine/AspisVaultClosePrefix10.lean#L220)

```lean
theorem receipt_prefix10 (token key : solana_pubkey.Pubkey) (e : Execution21)
    (source : AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token e)
    (ancestors : List solana_pubkey.Pubkey) :
    (∃ tail, allReceipts10 ancestors e = prefixReceipts8 token key ancestors e ++ tail) ∧
    (stops8 token key e = false → allReceipts10 ancestors e = prefixReceipts8 token key ancestors e)
```

## committed_root_prefix10

[AspisVaultClosePrefix10.lean:266](../lean/refine/AspisVaultClosePrefix10.lean#L266)

```lean
theorem committed_root_prefix10 (writes : Writes6) (exec : Exec6)
    (writable : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool)
    (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
    (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda)
    (distinct : token ≠ system)
    (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
    (source : ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t)
    (before after : PhysicalAccountState)
    (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after)
    (postInitialization : before key = initial)
    (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) (tx : t ∈ ts)
    (r : AspisRefine.Pool.VaultConfig.Sequence13.ObservedRoot13) (root : r ∈ t.2)
    (validator : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator r.1)
    (runtime : Runtime8 writable system r.1)
    (tokenSource : AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token r.1)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (domain : AmountDomain6 token key r.1) :
    (prefixEnd8 token key r.1 key).copied_owner = token ∧
    PrefixOwners8 token key r.1 ∧
    ReceiptFold7 token key (prefixReceipts8 token key [] r.1)
      (vaultAmount1 (r.1.pre key)) (vaultAmount1 (prefixEnd8 token key r.1 key))
```
