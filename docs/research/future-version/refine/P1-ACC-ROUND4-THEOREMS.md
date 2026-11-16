# P1-ACC Round 4 theorem inventory

Status: target not yet established.

All theorem hypotheses below are shown in full. Source-equation premises identify the execution being refined; they are not assumed model equalities. Only the runtime read/owner results retain the three named SDK contracts and the explicitly named S2-ENTRY input-domain precondition. No PlatformWord64 hypothesis is used. None of these theorems establishes a composed verifier, payout or security bound.

## AspisRefine.Adapter.array_eq_of_ne_false

`lean/refine/AspisAdapterSuccess.lean:98`; SHA-256 `b264e36ffb886678e3493c0ba28a6cd5a473ae06a8a2186e583d86bc9ffba65c`.

Local Aeneas library helper.

```lean
theorem array_eq_of_ne_false {n : Usize} (a b : Array U8 n)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) : a = b
```

## AspisRefine.Adapter.authenticate_live_deployment

`lean/refine/AspisAdapterAuthentication.lean:9`; SHA-256 `073147de91ef7b5b425c74f4d9aa28c7efe52b474fd0b9157f3f047781eecd8c`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem authenticate_live_deployment (program pool : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (lane : U8) (slot : U64)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts)
    (h : r1_pool_adapter.owned.authenticate_asq8_accounts program accounts pool lane slot = .ok (.Ok a)) :
    a.live_snapshot.deployment_domain = a.master.identity.deployment_domain
```

## AspisRefine.Adapter.array_eq_of_ne_not_true

`lean/refine/AspisAdapterDeployment.lean:9`; SHA-256 `9c8aa90117d38aa0423bf977dd2cf3678b0752ad74d7a5255ef5c638e358b211`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem array_eq_of_ne_not_true {n : Usize} (a b : Array U8 n) (x : Bool)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok x)
    (hx : ¬ x = true) : a = b
```

## AspisRefine.Adapter.statement_deployment_checked

`lean/refine/AspisAdapterDeployment.lean:17`; SHA-256 `9c8aa90117d38aa0423bf977dd2cf3678b0752ad74d7a5255ef5c638e358b211`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem statement_deployment_checked (s : PoolV1PairForestTerminalStatementV1)
    (h : validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ())) :
    ∃ c, PoolV1PairForestTerminalStatementV1.common s = .ok c ∧
      (statementPayout s).pool = c.master_account ∧
      (statementPayout s).deployment = c.lane_transition.live_snapshot.deployment_domain
```

## AspisRefine.Adapter.try_branch_continue

`lean/refine/AspisAdapterDecodeAccounts.lean:8`; SHA-256 `d6fd873f2f21554640467247925f4ed96c2baf01e2ec6be7c325f4d6b793ec4d`.

Local Result inversion or source decoder-wrapper refinement.

```lean
theorem try_branch_continue {α ε : Type} (r : core.result.Result α ε) (v : α)
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) : r = .Ok v
```

## AspisRefine.Adapter.source_try_ok

`lean/refine/AspisAdapterDecodeAccounts.lean:21`; SHA-256 `d6fd873f2f21554640467247925f4ed96c2baf01e2ec6be7c325f4d6b793ec4d`.

Local Result inversion or source decoder-wrapper refinement.

```lean
theorem source_try_ok {α ε : Type} (p : Result (core.result.Result α ε))
    (r : core.result.Result α ε) (v : α)
    (hp : p = .ok r)
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    p = .ok (.Ok v)
```

## AspisRefine.Adapter.map_err_ok

`lean/refine/AspisAdapterDecodeAccounts.lean:29`; SHA-256 `d6fd873f2f21554640467247925f4ed96c2baf01e2ec6be7c325f4d6b793ec4d`.

Local Result inversion or source decoder-wrapper refinement.

```lean
theorem map_err_ok {α ε δ F : Type} (f : core.ops.function.FnOnce F ε δ)
    (r : core.result.Result α ε) (c : F) (v : α)
    (h : core.result.Result.map_err f r c = .ok (.Ok v)) : r = .Ok v
```

## AspisRefine.Adapter.source_map_err_try_ok

`lean/refine/AspisAdapterDecodeAccounts.lean:44`; SHA-256 `d6fd873f2f21554640467247925f4ed96c2baf01e2ec6be7c325f4d6b793ec4d`.

Local Result inversion or source decoder-wrapper refinement.

```lean
theorem source_map_err_try_ok {α ε δ F : Type}
    (p : Result (core.result.Result α ε)) (r : core.result.Result α ε)
    (f : core.ops.function.FnOnce F ε δ) (c : F)
    (r' : core.result.Result α δ) (v : α)
    (hp : p = .ok r) (hm : core.result.Result.map_err f r c = .ok r')
    (hb : core.result.Result.Insts.CoreOpsTry.branch r' = .ok (.Continue v)) :
    p = .ok (.Ok v)
```

## AspisRefine.Adapter.decode_master_box_success

`lean/refine/AspisAdapterDecodeAccounts.lean:54`; SHA-256 `d6fd873f2f21554640467247925f4ed96c2baf01e2ec6be7c325f4d6b793ec4d`.

Local Result inversion or source decoder-wrapper refinement.

```lean
theorem decode_master_box_success (bytes : Slice U8) (m : PoolV1PairForestMasterV1)
    (h : r1_pool_adapter.decode_master_box bytes = .ok (.Ok m)) :
    decode_pool_v1_pair_forest_master_v1 bytes = .ok (.Ok m)
```

## AspisRefine.Adapter.decode_checkpoint_box_success

`lean/refine/AspisAdapterDecodeAccounts.lean:64`; SHA-256 `d6fd873f2f21554640467247925f4ed96c2baf01e2ec6be7c325f4d6b793ec4d`.

Local Result inversion or source decoder-wrapper refinement.

```lean
theorem decode_checkpoint_box_success (bytes : Slice U8) (c : PoolV1PairForestCheckpointV1)
    (h : r1_pool_adapter.decode_checkpoint_box bytes = .ok (.Ok c)) :
    decode_pool_v1_pair_forest_checkpoint_v1 bytes = .ok (.Ok c)
```

## AspisRefine.Adapter.source_map_err_try_unit_ok

`lean/refine/AspisAdapterDeploymentEntry.lean:9`; SHA-256 `aea99ab3453857fdbcba458d06e1be843220543dd829a3039532070ab34b9edf`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem source_map_err_try_unit_ok {ε δ F : Type}
    (p : Result (core.result.Result Unit ε)) (r : core.result.Result Unit ε)
    (f : core.ops.function.FnOnce F ε δ) (c : F)
    (r' : core.result.Result Unit δ) (v : Unit)
    (hp : p = .ok r) (hm : core.result.Result.map_err f r c = .ok r')
    (hb : core.result.Result.Insts.CoreOpsTry.branch r' = .ok (.Continue v)) :
    p = .ok (.Ok ())
```

## AspisRefine.Adapter.stage2_owned_checked_statement

`lean/refine/AspisAdapterDeploymentEntry.lean:20`; SHA-256 `aea99ab3453857fdbcba458d06e1be843220543dd829a3039532070ab34b9edf`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem stage2_owned_checked_statement (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2_owned program accounts data slot = .ok (.Ok bytes)) :
    ∃ v, r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok v) ∧
      validate_pool_v1_pair_forest_terminal_statement_v1 v.statement = .ok (.Ok ())
```

## AspisRefine.Adapter.validated_authentication

`lean/refine/AspisAdapterDeploymentEntry.lean:34`; SHA-256 `aea99ab3453857fdbcba458d06e1be843220543dd829a3039532070ab34b9edf`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem validated_authentication (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (current : core.result.Result U64 solana_program_error.ProgramError)
    (v : r1_pool_adapter.ValidatedAsqa)
    (h : r1_pool_adapter.owned.validate_asq8 program accounts data current = .ok (.Ok v)) :
    ∃ request a pool lane slot candidate,
      decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      solana_pubkey.Pubkey.new_from_array request.pool_program = .ok pool ∧
      current = .Ok slot ∧
      r1_pool_adapter.owned.authenticate_asq8_accounts program accounts pool lane slot = .ok (.Ok a) ∧
      r1_pool_adapter.reconstruct_asq8_statement request a candidate = .ok (.Ok v.statement)
```

## AspisRefine.Adapter.ok_outputs_eq

`lean/refine/AspisAdapterAuthenticationSource.lean:9`; SHA-256 `621ff4e24aa7871cacc65a9492c25e42389634f0923c8520f09e6c3fc9f53639`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem ok_outputs_eq {α : Type} (p : Result α) (x y : α)
    (hx : p = .ok x) (hy : p = .ok y) : x = y
```

## AspisRefine.Adapter.key_bytes

`lean/refine/AspisAdapterAuthenticationSource.lean:13`; SHA-256 `621ff4e24aa7871cacc65a9492c25e42389634f0923c8520f09e6c3fc9f53639`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem key_bytes (a : r1_pool_adapter.owned.OwnedAccount) (p : solana_pubkey.Pubkey)
    (b : Array U8 32#usize)
    (hk : r1_pool_adapter.owned.OwnedAccount.impl.key a = .ok p)
    (hb : solana_pubkey.Pubkey.to_bytes p = .ok b) :
    solana_pubkey.Pubkey.to_bytes a.key = .ok b
```

## AspisRefine.Adapter.source_try_unit_ok

`lean/refine/AspisAdapterAuthenticationSource.lean:21`; SHA-256 `621ff4e24aa7871cacc65a9492c25e42389634f0923c8520f09e6c3fc9f53639`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem source_try_unit_ok {ε : Type}
    (p : Result (core.result.Result Unit ε)) (r : core.result.Result Unit ε)
    (v : Unit) (hp : p = .ok r)
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    p = .ok (.Ok ())
```

## AspisRefine.Adapter.authenticate_source

`lean/refine/AspisAdapterAuthenticationSource.lean:31`; SHA-256 `621ff4e24aa7871cacc65a9492c25e42389634f0923c8520f09e6c3fc9f53639`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem authenticate_source (program pool : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (lane : U8) (slot : U64)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts)
    (h : r1_pool_adapter.owned.authenticate_asq8_accounts program accounts pool lane slot = .ok (.Ok a)) :
    ∃ ma ca la ra ea mb cb lb,
      Slice.index_usize accounts 1#usize = .ok ma ∧
      Slice.index_usize accounts 2#usize = .ok ca ∧
      Slice.index_usize accounts 3#usize = .ok la ∧
      Slice.index_usize accounts 4#usize = .ok ra ∧
      Slice.index_usize accounts 5#usize = .ok ea ∧
      r1_pool_adapter.owned.OwnedAccount.data ma = .ok (.Ok mb) ∧
      r1_pool_adapter.decode_master_box mb = .ok (.Ok a.master) ∧
      r1_pool_adapter.owned.authenticate_invariant_release_registry program pool ma a.master ra ea slot = .ok (.Ok ()) ∧
      r1_pool_adapter.owned.OwnedAccount.data ca = .ok (.Ok cb) ∧
      r1_pool_adapter.decode_checkpoint_box cb = .ok (.Ok a.checkpoint) ∧
      r1_pool_adapter.owned.OwnedAccount.data la = .ok (.Ok lb) ∧
      r1_pool_adapter.decode_lane_from_pool_release lb = .ok (.Ok a.selected_lane) ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok a.master_account ∧
      a.live_snapshot.deployment_domain = a.master.identity.deployment_domain ∧
      r1_pool_adapter.owned.require_readonly_account ma pool = .ok (.Ok ()) ∧
      a.master.identity.pool = a.master_account ∧
      a.live_snapshot.pool = a.master_account ∧
      a.checkpoint.deployment_domain = a.master.identity.deployment_domain ∧
      a.selected_lane.master = a.master_account
```

## AspisRefine.Adapter.reconstructed_common

`lean/refine/AspisAdapterE1d.lean:11`; SHA-256 `6f900179eb5fc7f71d5e5499cab511f8cb9ebd9441bd39a8719893fc9fff878f`.

Accepted owned-entry source refinement to the same decoded pool master and checked public value.

```lean
theorem reconstructed_common (request : PoolV1PairForestTerminalRequestV1)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts)
    (candidate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (s : PoolV1PairForestTerminalStatementV1)
    (h : r1_pool_adapter.reconstruct_asq8_statement request a candidate = .ok (.Ok s)) :
    PoolV1PairForestTerminalStatementV1.common s = .ok (authenticatedCommon a candidate)
```

## AspisRefine.Adapter.stage2_owned_e1d

`lean/refine/AspisAdapterE1d.lean:22`; SHA-256 `6f900179eb5fc7f71d5e5499cab511f8cb9ebd9441bd39a8719893fc9fff878f`.

Accepted owned-entry source refinement to the same decoded pool master and checked public value.

```lean
theorem stage2_owned_e1d (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2_owned program accounts data slot = .ok (.Ok bytes)) :
    ∃ v pub proofData proofSlice ma masterBytes master,
      r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok v) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public v.statement = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start
```

## AspisRefine.Adapter.to_vec_bytes

`lean/refine/AspisAdapterSnapshot.lean:10`; SHA-256 `c523bea0d6f8219fc63a8df676ab58a5a43c6d13eb87b95c51e4c47ea1cae74d`.

SDK read/source helper refinement, with contracts only where their behaviour is used.

```lean
theorem to_vec_bytes (s : Slice U8) (v : alloc.vec.Vec U8)
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) : v.slice = s
```

## AspisRefine.Adapter.to_vec_deref_bytes

`lean/refine/AspisAdapterSnapshot.lean:17`; SHA-256 `c523bea0d6f8219fc63a8df676ab58a5a43c6d13eb87b95c51e4c47ea1cae74d`.

SDK read/source helper refinement, with contracts only where their behaviour is used.

```lean
theorem to_vec_deref_bytes (s : Slice U8) (v : alloc.vec.Vec U8)
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) : v.deref = s
```

## AspisRefine.Adapter.snapshot_metadata

`lean/refine/AspisAdapterSnapshot.lean:23`; SHA-256 `c523bea0d6f8219fc63a8df676ab58a5a43c6d13eb87b95c51e4c47ea1cae74d`.

SDK read/source helper refinement, with contracts only where their behaviour is used.

```lean
theorem snapshot_metadata (account : solana_account_info.AccountInfo)
    (length1 length2 : Usize) (oa : r1_pool_adapter.owned.OwnedAccount)
    (h : r1_pool_adapter.owned.snapshot account length1 length2 = .ok oa) :
    oa.key = account.key ∧ oa.owner = account.owner ∧
    oa.is_signer = account.is_signer ∧ oa.is_writable = account.is_writable ∧
    oa.executable = account.executable
```

## AspisRefine.Adapter.snapshot_data

`lean/refine/AspisAdapterSnapshot.lean:39`; SHA-256 `c523bea0d6f8219fc63a8df676ab58a5a43c6d13eb87b95c51e4c47ea1cae74d`.

SDK read/source helper refinement, with contracts only where their behaviour is used.

```lean
theorem snapshot_data
    (entryDomain : solana_account_info.AccountInfo → Prop)
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData entryDomain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (account : solana_account_info.AccountInfo) (entry : entryDomain account)
    (length1 length2 : Usize) (oa : r1_pool_adapter.owned.OwnedAccount) (bytes : Slice U8)
    (h : r1_pool_adapter.owned.snapshot account length1 length2 = .ok oa)
    (hd : r1_pool_adapter.owned.OwnedAccount.data oa = .ok (.Ok bytes)) :
    bytes = cellBytes account.data
```

## AspisRefine.Adapter.readonly_account_owner

`lean/refine/AspisAdapterSnapshot.lean:69`; SHA-256 `c523bea0d6f8219fc63a8df676ab58a5a43c6d13eb87b95c51e4c47ea1cae74d`.

SDK read/source helper refinement, with contracts only where their behaviour is used.

```lean
theorem readonly_account_owner (eqContract : AspisContracts.SdkTypeModels.pubkeyEq)
    (account : r1_pool_adapter.owned.OwnedAccount) (owner : solana_pubkey.Pubkey)
    (h : r1_pool_adapter.owned.require_readonly_account account owner = .ok (.Ok ())) :
    account.owner = owner ∧ account.is_signer = false ∧
      account.is_writable = false ∧ account.executable = false
```

## AspisRefine.Adapter.bool_call_true

`lean/refine/AspisAdapterRegistry.lean:11`; SHA-256 `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836`.

Accepted source registry-check refinement; preserves actual SDK calls.

```lean
theorem bool_call_true (p : Result Bool) (b : Bool)
    (hp : p = .ok b) (hb : b = true) : p = .ok true
```

## AspisRefine.Adapter.bool_call_false

`lean/refine/AspisAdapterRegistry.lean:14`; SHA-256 `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836`.

Accepted source registry-check refinement; preserves actual SDK calls.

```lean
theorem bool_call_false (p : Result Bool) (b : Bool)
    (hp : p = .ok b) (hb : ¬ b = true) : p = .ok false
```

## AspisRefine.Adapter.u8_eq_of_not_ne

`lean/refine/AspisAdapterRegistry.lean:19`; SHA-256 `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836`.

Accepted source registry-check refinement; preserves actual SDK calls.

```lean
theorem u8_eq_of_not_ne (a b : U8) (h : ¬ (a != b) = true) : a = b
```

## AspisRefine.Adapter.key_bytes_checked

`lean/refine/AspisAdapterRegistry.lean:23`; SHA-256 `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836`.

Accepted source registry-check refinement; preserves actual SDK calls.

```lean
theorem key_bytes_checked (a : r1_pool_adapter.owned.OwnedAccount)
    (p : solana_pubkey.Pubkey) (bytes b : Array U8 32#usize) (x : Bool)
    (hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 b bytes = .ok x)
    (hx : ¬ x = true)
    (hk : r1_pool_adapter.owned.OwnedAccount.impl.key a = .ok p)
    (hb : solana_pubkey.Pubkey.to_bytes p = .ok bytes) : solana_pubkey.Pubkey.to_bytes a.key = .ok b
```

## AspisRefine.Adapter.pubkey_bytes_field_checked

`lean/refine/AspisAdapterRegistry.lean:32`; SHA-256 `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836`.

Accepted source registry-check refinement; preserves actual SDK calls.

```lean
theorem pubkey_bytes_field_checked (program : solana_pubkey.Pubkey)
    (bytes field : Array U8 32#usize) (x : Bool)
    (hb : solana_pubkey.Pubkey.to_bytes program = .ok bytes)
    (hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 field bytes = .ok x)
    (hx : ¬ x = true) : solana_pubkey.Pubkey.to_bytes program = .ok field
```

## AspisRefine.Adapter.registry_v1_success

`lean/refine/AspisAdapterRegistry.lean:42`; SHA-256 `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836`.

Accepted source registry-check refinement; preserves actual SDK calls.

```lean
theorem registry_v1_success (program registryProgram : solana_pubkey.Pubkey)
    (ma ra ea : r1_pool_adapter.owned.OwnedAccount) (master : PoolV1PairForestMasterV1)
    (slot : U64)
    (h : r1_pool_adapter.owned.authenticate_release_registry_v1
      program ma master ra ea slot registryProgram = .ok (.Ok ())) :
    ∃ (rb eb : Slice U8) (registry : VerifierRegistryV1) (entry : VerifierRegistryEntryV1),
      r1_pool_adapter.owned.OwnedAccount.data ra = .ok (.Ok rb) ∧
      decode_verifier_registry_v1 rb = .ok (.Ok registry) ∧
      r1_pool_adapter.owned.OwnedAccount.data ea = .ok (.Ok eb) ∧
      decode_verifier_registry_entry_v1 eb = .ok (.Ok entry) ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok registry.pool ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok entry.pool ∧
      registry.authority = master.verifier_policy.registry_authority ∧
      registry.policy_binding = master.verifier_policy.policy_binding ∧
      VerifierRegistryV1.is_immutable registry = .ok true ∧
      VerifierRegistryV1.is_paused registry = .ok false ∧
      entry.policy_binding = r1_pool_adapter.AUDIT_POLICY_BINDING ∧
      solana_pubkey.Pubkey.to_bytes program = .ok entry.verifier_program ∧
      entry.profile_binding = r1_pool_adapter.PROFILE_BINDING ∧
      entry.release_binding = r1_pool_adapter.RELEASE_BINDING ∧
      entry.statement_version = POOL_V1_PAIR_FOREST_TERMINAL_VERSION ∧
      VerifierRegistryEntryV1.is_active_at entry slot = .ok true
```

## AspisRefine.Adapter.registry_v2_success

`lean/refine/AspisAdapterRegistry.lean:89`; SHA-256 `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836`.

Accepted source registry-check refinement; preserves actual SDK calls.

```lean
theorem registry_v2_success (program registryProgram : solana_pubkey.Pubkey)
    (ma ra ea : r1_pool_adapter.owned.OwnedAccount) (master : PoolV1PairForestMasterV1)
    (slot : U64)
    (h : r1_pool_adapter.owned.authenticate_release_registry_v2
      program ma master ra ea slot registryProgram = .ok (.Ok ())) :
    ∃ (rb eb : Slice U8) (registry : VerifierRegistryV2) (entry : VerifierRegistryEntryV2),
      r1_pool_adapter.owned.OwnedAccount.data ra = .ok (.Ok rb) ∧
      decode_verifier_registry_v2 rb = .ok (.Ok registry) ∧
      r1_pool_adapter.owned.OwnedAccount.data ea = .ok (.Ok eb) ∧
      decode_verifier_registry_entry_v2 eb = .ok (.Ok entry) ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok registry.pool ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok entry.pool ∧
      registry.authority = master.verifier_policy.registry_authority ∧
      registry.policy_binding = master.verifier_policy.policy_binding ∧
      VerifierRegistryV2.is_immutable registry = .ok true ∧
      VerifierRegistryV2.is_paused registry = .ok false ∧
      entry.policy_binding = r1_pool_adapter.AUDIT_POLICY_BINDING ∧
      solana_pubkey.Pubkey.to_bytes program = .ok entry.verifier_program ∧
      entry.profile_binding = r1_pool_adapter.PROFILE_BINDING ∧
      entry.release_binding = r1_pool_adapter.RELEASE_BINDING ∧
      entry.statement_version = POOL_V1_PAIR_FOREST_TERMINAL_VERSION ∧
      VerifierRegistryEntryV2.is_active_at entry slot = .ok true
```

## AspisRefine.Adapter.pubkey_bytes_checked

`lean/refine/AspisAdapterRegistry.lean:134`; SHA-256 `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836`.

Accepted source registry-check refinement; preserves actual SDK calls.

```lean
theorem pubkey_bytes_checked (program : solana_pubkey.Pubkey)
    (bytes expected : Array U8 32#usize) (x : Bool)
    (hb : solana_pubkey.Pubkey.to_bytes program = .ok bytes)
    (hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 bytes expected = .ok x)
    (hx : ¬ x = true) : solana_pubkey.Pubkey.to_bytes program = .ok expected
```

## AspisRefine.Adapter.invariant_registry_success

`lean/refine/AspisAdapterRegistry.lean:143`; SHA-256 `1468759f403b2eaf0940eef58aa217af25f750459dec458bd516a69bb2014836`.

Accepted source registry-check refinement; preserves actual SDK calls.

```lean
theorem invariant_registry_success (program pool : solana_pubkey.Pubkey)
    (ma ra ea : r1_pool_adapter.owned.OwnedAccount) (master : PoolV1PairForestMasterV1)
    (slot : U64)
    (h : r1_pool_adapter.owned.authenticate_invariant_release_registry
      program pool ma master ra ea slot = .ok (.Ok ())) :
    ∃ poolId registryId registryProgram,
      r1_pool_adapter.pool_program_id = .ok poolId ∧
      solana_pubkey.Pubkey.to_bytes pool = .ok poolId ∧
      r1_pool_adapter.registry_program_id = .ok registryId ∧
      solana_pubkey.Pubkey.new_from_array registryId = .ok registryProgram ∧
      master.verifier_policy.registry_program = registryId ∧
      master.verifier_policy.registry_authority = Array.repeat 32#usize 0#u8 ∧
      master.verifier_policy.policy_binding = r1_pool_adapter.AUDIT_POLICY_BINDING ∧
      aspis_statement.pool_v1.format.validate_verifier_policy_v1 master.verifier_policy = .ok (.Ok ()) ∧
      r1_pool_adapter.owned.require_readonly_account ra registryProgram = .ok (.Ok ()) ∧
      (r1_pool_adapter.owned.authenticate_release_registry_v1 program ma master ra ea slot registryProgram = .ok (.Ok ()) ∨
       r1_pool_adapter.owned.authenticate_release_registry_v2 program ma master ra ea slot registryProgram = .ok (.Ok ()))
```

## AspisRefine.Adapter.owned_pool_account_authentication

`lean/refine/AspisAdapterPoolIdentity.lean:9`; SHA-256 `d6da71f838b46af09e096a661ec0f704aa0b5018aa69dca808ed0ffaa0874590`.

Accepted source-helper refinement or deterministic source-equation inversion; no model or caller-success fact is assumed independently.

```lean
theorem owned_pool_account_authentication (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2_owned program accounts data slot = .ok (.Ok bytes)) :
    ∃ ma pool poolId,
      Slice.index_usize accounts 1#usize = .ok ma ∧
      r1_pool_adapter.owned.require_readonly_account ma pool = .ok (.Ok ()) ∧
      r1_pool_adapter.pool_program_id = .ok poolId ∧
      solana_pubkey.Pubkey.to_bytes pool = .ok poolId
```

## AspisRefine.Adapter.owned_seven_index_one

`lean/refine/AspisAdapterRuntimeE1d.lean:16`; SHA-256 `03c2f9b3a8981f98fdf7f37aa6158a4bfb9e26ba52f19a802a163d18a33360b6`.

Accepted runtime-entry refinement to the source pool identity and payout statement carrier; retains named SDK contracts and S2-ENTRY.

```lean
theorem owned_seven_index_one (a b c d e f g : Owned) :
    Slice.index_usize (ownedSeven a b c d e f g) 1#usize = .ok b
```

## AspisRefine.Adapter.owned_seven_lift_index_one

`lean/refine/AspisAdapterRuntimeE1d.lean:20`; SHA-256 `03c2f9b3a8981f98fdf7f37aa6158a4bfb9e26ba52f19a802a163d18a33360b6`.

Accepted runtime-entry refinement to the source pool identity and payout statement carrier; retains named SDK contracts and S2-ENTRY.

```lean
theorem owned_seven_lift_index_one (a b c d e f g : Owned) (s : Slice Owned)
    (h : lift (Array.to_slice (Array.make 7#usize [a,b,c,d,e,f,g])) = .ok s) :
    Slice.index_usize s 1#usize = .ok b
```

## AspisRefine.Adapter.runtime_buffer_no_wrap

`lean/refine/AspisAdapterRuntimeE1d.lean:27`; SHA-256 `03c2f9b3a8981f98fdf7f37aa6158a4bfb9e26ba52f19a802a163d18a33360b6`.

Accepted runtime-entry refinement to the source pool identity and payout statement carrier; retains named SDK contracts and S2-ENTRY.

```lean
theorem runtime_buffer_no_wrap :
    Usize.wrapping_add 688#usize 55815#usize = 56503#usize
```

## AspisRefine.Adapter.stage2_runtime_source

`lean/refine/AspisAdapterRuntimeE1d.lean:32`; SHA-256 `03c2f9b3a8981f98fdf7f37aa6158a4bfb9e26ba52f19a802a163d18a33360b6`.

Accepted runtime-entry refinement to the source pool identity and payout statement carrier; retains named SDK contracts and S2-ENTRY.

```lean
theorem stage2_runtime_source (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    ∃ owned rawMaster ownedMaster current,
      r1_pool_adapter.owned.stage2_owned program owned data current = .ok (.Ok bytes) ∧
      Slice.index_usize accounts 1#usize = .ok rawMaster ∧
      r1_pool_adapter.owned.snapshot rawMaster POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
        POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok ownedMaster ∧
      Slice.index_usize owned 1#usize = .ok ownedMaster
```

## AspisRefine.Adapter.stage2_e1d

`lean/refine/AspisAdapterRuntimeE1d.lean:53`; SHA-256 `03c2f9b3a8981f98fdf7f37aa6158a4bfb9e26ba52f19a802a163d18a33360b6`.

Accepted runtime-entry refinement to the source pool identity and payout statement carrier; retains named SDK contracts and S2-ENTRY.

```lean
theorem stage2_e1d
    (entryDomain : solana_account_info.AccountInfo → Prop)
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData entryDomain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (eqContract : AspisContracts.SdkTypeModels.pubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (entry : ∀ i a, Slice.index_usize accounts i = .ok a → entryDomain a)
    (data : Slice U8) (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    ∃ owned current v pub proofSlice rawMaster master poolId,
      r1_pool_adapter.owned.stage2_owned program owned data current = .ok (.Ok bytes) ∧
      r1_pool_adapter.owned.validate_asq8 program owned data current = .ok (.Ok v) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public v.statement = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      Slice.index_usize accounts 1#usize = .ok rawMaster ∧
      decode_pool_v1_pair_forest_master_v1 (cellBytes rawMaster.data) = .ok (.Ok master) ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.key = .ok (semanticPayout pub).pool ∧
      master.identity.pool = (semanticPayout pub).pool ∧
      (semanticPayout pub).deployment = master.identity.deployment_domain ∧
      r1_pool_adapter.pool_program_id = .ok poolId ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.owner = .ok poolId
```

## AspisRefine.Adapter.lane_account_bytes

`lean/refine/AspisAdapterLaneDecode.lean:10`; SHA-256 `8d7bae1c9af7b6781df26afb01b6bf135ab7f980e7b527fdd28fe38c00268664`.

Accepted source lane-decoder helper refinement and exact wrong-length rejection.

```lean
theorem lane_account_bytes : POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok 768#usize
```

## AspisRefine.Adapter.lane_decoder_frontier

`lean/refine/AspisAdapterLaneDecode.lean:23`; SHA-256 `8d7bae1c9af7b6781df26afb01b6bf135ab7f980e7b527fdd28fe38c00268664`.

Accepted source lane-decoder helper refinement and exact wrong-length rejection.

```lean
theorem lane_decoder_frontier (bytes : Slice U8) (lane : PoolV1PairForestLaneStateV1)
    (h : r1_pool_adapter.decode_lane_from_pool_release bytes = .ok (.Ok lane)) :
    ∃ size tree capacity rootBytes,
      POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok size ∧
      Slice.len bytes = size ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        bytes {start
```

## AspisRefine.Adapter.lane_decoder_wrong_length

`lean/refine/AspisAdapterLaneDecode.lean:48`; SHA-256 `8d7bae1c9af7b6781df26afb01b6bf135ab7f980e7b527fdd28fe38c00268664`.

Accepted source lane-decoder helper refinement and exact wrong-length rejection.

```lean
theorem lane_decoder_wrong_length (bytes : Slice U8) (size : Usize)
    (hs : POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok size)
    (hlen : Slice.len bytes ≠ size) :
    r1_pool_adapter.decode_lane_from_pool_release bytes =
      .ok (.Err solana_program_error.ProgramError.InvalidAccountData)
```

## AspisRefine.Adapter.lane_decoder_wrong_length_exact

`lean/refine/AspisAdapterLaneDecode.lean:58`; SHA-256 `8d7bae1c9af7b6781df26afb01b6bf135ab7f980e7b527fdd28fe38c00268664`.

Accepted source lane-decoder helper refinement and exact wrong-length rejection.

```lean
theorem lane_decoder_wrong_length_exact (bytes : Slice U8)
    (hlen : Slice.len bytes ≠ 768#usize) :
    r1_pool_adapter.decode_lane_from_pool_release bytes =
      .ok (.Err solana_program_error.ProgramError.InvalidAccountData)
```

## Contract AspisContracts.S2TrustedSdkBorrow.tryBorrowData

Contract hypothesis, not an axiom or a proved Aspis obligation. Source and real SDK/std realisation are cited in `lean/refine/contracts/S2TrustedSdkBorrow_tryBorrowData.lean` and the Round 4 record.

```lean
def _root_.AspisContracts.S2TrustedSdkBorrow.tryBorrowData
    (entryDomain : solana_account_info.AccountInfo → Prop)
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8) : Prop :=
  ∀ a, entryDomain a → ∃ r release,
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok r, release) ∧
    refBytes r = cellBytes a.data
```

## Contract AspisContracts.S2TrustedSdkBorrow.refDeref

Contract hypothesis, not an axiom or a proved Aspis obligation. Source and real SDK/std realisation are cited in `lean/refine/contracts/S2TrustedSdkBorrow_refDeref.lean` and the Round 4 record.

```lean
def _root_.AspisContracts.S2TrustedSdkBorrow.refDeref
    (refBytes : core.cell.Ref (Slice U8) → Slice U8) : Prop :=
  ∀ r, core.cell.Ref.Insts.CoreOpsDerefDeref.deref r = .ok (refBytes r)
```

## Contract AspisContracts.SdkTypeModels.pubkeyEq

Contract hypothesis, not an axiom or a proved Aspis obligation. Source and real SDK/std realisation are cited in `lean/refine/contracts/SdkTypeModels_pubkeyEq.lean` and the Round 4 record.

```lean
def _root_.AspisContracts.SdkTypeModels.pubkeyEq : Prop :=
  ∀ p q, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq p q =
    .ok (decide (p = q))
```

