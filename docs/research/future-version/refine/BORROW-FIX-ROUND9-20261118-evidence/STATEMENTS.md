# Round 9 exact theorem statements

These are the declarations in AspisVaultPoolScope9.lean. The two traversal
definitions and all proofs are in that committed module. The narrower traversal
is explicitly not substituted for the full-tree claim.

```lean
theorem guarded_top9 (pool token : solana_pubkey.Pubkey) (e : Execution21)
    (anc : List solana_pubkey.Pubkey)
    (succeeded : AllCallsSucceeded e) (nested : Nested4 pool token anc e) :
    GuardedPoolScopesTop9 pool token anc e
```

```lean
theorem committed_guarded_top9 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (physical : PhysicalTransaction pool token key t rss)
    (committed : t.1.committed = true) :
    ∀ e ∈ t.1.instructions, GuardedPoolScopesTop9 pool token [] e
```

```lean
theorem token_body_counterexample9
    (pool token src mint key authority : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (sk : src ≠ key)
    (outer tokenInfos inner : Slice solana_account_info.AccountInfo) :
    let b := state5 token 1#u8
    let a := state5 token 2#u8
    let child := call7 inner pool b a (.atom b a)
    let tokenCall := Execution21.call (transferOne2 token src mint key authority)
      tokenInfos [authority] b a true child
    let root := call7 outer pool b a tokenCall
    PhysicalTransaction pool token key (committed6 root)
      [scopedReceipts16 token [] root] ∧
    ¬ AllPoolScopesTop9 pool [] root
```

```lean
theorem full_tree_claim_fails9
    (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    ¬ (∀ (pool token key : solana_pubkey.Pubkey)
      (t : ObservedTransaction13) (rss : List (List Receipt1)),
      PhysicalTransaction pool token key t rss → t.1.committed = true →
      ∀ e ∈ t.1.instructions, AllPoolScopesTop9 pool [] e)
```

```lean
theorem without_nested9 (pool token foreign key : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token)
    (outer inner : Slice solana_account_info.AccountInfo) :
    let s := state5 token 1#u8
    let root := call7 outer foreign s s (call7 inner pool s s (.atom s s))
    transactionExcept7 .nested pool token key (committed6 root) [[]] ∧
    ¬ GuardedPoolScopesTop9 pool token [] root
```

```lean
theorem without_all_success9 (pool token foreign key : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token)
    (outer inner : Slice solana_account_info.AccountInfo) :
    let s := state5 token 1#u8
    let root := call7 outer foreign s s (call7 inner pool s s (.atom s s) false)
    transactionExcept7 .allSuccess pool token key (committed6 root) [[]] ∧
    ¬ GuardedPoolScopesTop9 pool token [] root
```

