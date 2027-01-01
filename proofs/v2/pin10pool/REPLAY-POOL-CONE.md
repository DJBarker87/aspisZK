# V2-PIN-10-POOL Pool-cone Lean replay

We resolved both blockers from the initial `31/307` bridge check (`7954d4a9552`), isolated three remaining cone staging and port issues during dependency-order continuation, and completed the full `308`-module Pool-cone replay together with [AuditPin10Pool.lean](AuditPin10Pool.lean) against the combined swap-and-cap Pool translation (`AspisV2Pool/Types.lean` `6c308b5a`, `AspisV2Pool/Funs.lean` `51111414`) on `BUILD_HOST`. All `308` cone modules and `AuditPin10Pool.lean` exited `0` with `0` swaps, peak single-module RSS `6,740,504` KiB (`6.43` GiB on `nkwallet.join.ArithCommitNK`), and `2,604.35` s summed compilation wall time (`2,602.23` s across the `308` cone modules plus `2.12` s for `AuditPin10Pool.lean`, measured). The standalone audit checked all `40` `#print axioms` headlines in [AuditPin10Pool.lean](AuditPin10Pool.lean) and matched the `86`-name baseline in [axioms-pin6.tsv](../auditfix/axioms-pin6.tsv) exactly (`86/86`, `0` outside baseline, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).

## Initial bridge check and isolated blockers

At source revision `7954d4a9552` on branch `v2-128-pin10pool`, the first Pool-cone check exited `1` after `102.82` s elapsed (`4,970,520` KiB peak RSS on `funds11.EmptyRoots24`, `0` swaps, measured), with `31` modules passing, `2` failing (`RoundProof` and `f10.Adapter`), `274` blocked downstream, and `AuditPin10Pool.lean` not reached. Two independent causes produced those failures.

First, replacing the hand-rolled width-24 Poseidon2 in `aspis-pool` with `solmath-fields::poseidon2::permute` caused Charon and Aeneas to dead-code-eliminate `24` declarations from `AspisV2Pool/Funs.lean` (`25c09b9f` to `51111414`):

- `aspis_core.field.M31.mul`, `aspis_core.field.M31.reduce_u62`, `aspis_core.field.reduce_u64`
- `aspis_statement.poseidon24.EXTERNAL_INITIAL_24`, `EXTERNAL_FINAL_24`, `INTERNAL_24`, `INTERNAL_SHIFTS_24`
- `pair_forest_w24.external_linear_24_pool` (plus `_loop0`, `_loop0.body`, `_loop1`, `_loop1.body`), `internal_linear_24_pool` (plus `_loop0`, `_loop0.body`, `_loop1`, `_loop1.body`), `full_round_24_pool` (plus `_loop`, `_loop.body`), `internal_round_24_pool`, `sbox5_pool`, and `permute24_pool_loop2` (plus `.body`)

The `4` loop helpers `pair_forest_w24.permute24_pool_loop{0,1}{,.body}` also changed signatures from round loops over `Array aspis_core.field.M31 24#usize` to lane-copy loops bridging `aspis_core.field.M31` and `solmath_fields.m31.M31`. While `funds11/Poseidon24Ref.lean` had been ported in [POOLSWAP.md](../POOLSWAP.md), five files in `run/proof` (`RoundProof.lean`, `ClientPermutation.lean`, `QuadRound.lean`, `RoundStores.lean`, and `WriteBlock.lean`) still proved client-side Poseidon2 facts by rewriting to those removed `AspisV2Pool` declarations or by `rfl` against `permute24_pool`.

Second, `f10.Adapter` compiled cleanly (`lean_exit = 0`, `2.57` s, `2,831,428` KiB RSS, `0` swaps, zero `sorry`), yet [replay_pool_cone.py](replay_pool_cone.py) line `349` ran `check_axioms_log` on every intermediate module log instead of exclusively on [AuditPin10Pool.lean](AuditPin10Pool.lean). Because `f10/Adapter.lean` opens `AspisV2` and prints `#print axioms` on four local helpers, including the legacy full-entrypoint helper `V2.Funds5P.Pin5VerifierCpi.pin5_process_r1_cost_probe_w24_sound`, Lean printed unqualified names and five legacy V1 adapter symbols (`r1_pool_adapter.write_lamports`, `r1_pool_adapter.write_zero_data`, `solana_account_info.AccountInfo.try_lamports`, `solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from`, and `solana_pubkey.Pubkey.create_with_seed`) excluded from the `W24` headlines and the `86`-name baseline.

## Blocker 1 resolution: client-proof ports

We ported all five affected `run/proof` files into [lean/](lean/) without changing a single exported theorem statement:

1. [RoundProof.lean](lean/RoundProof.lean) (`0f4efe09`, `2,009` lines) imports `AspisV2Client.Funs` and `funds11.Poseidon24Ref`, proves symbolic layer-by-layer agreement `perm_eq_ref_permute24 : permute24 = V2.Funds11.Poseidon24Ref.permute24` and canonical array injectivity (`stateCanonical_eq_of_state24OfArray_eq`, `digestCanonical_eq_of_digest24OfArray_eq`), proves all client-side round and arithmetic specifications (`reduce_u64_client_spec`, `reduce_u62_client_spec`, `m31_add_client_spec`, `m31_mul_client_spec`, `sbox5_client_spec`, `external_linear_24_client_*`, `internal_linear_24_client_spec`, `full_round_24_client_spec`, `internal_round_24_client_spec`, `permute24_client_spec`, `merkle_node_compress_24_client_spec`, `pair_leaf_compress_24_client_spec`) directly against the unchanged `AspisV2Client` translation without kernel-reducing concrete permutations, and delegates its Pool-facing exports (`m31_P_val`, `m31_add_spec`, `m31_add_noncanonical_counterexample`, `permute24_pool_spec`, `merkle_node_compress_24_pool_spec`) directly to `V2.Funds11.Poseidon24Ref`.
2. [ClientPermutation.lean](lean/ClientPermutation.lean) (`de4608a8`, `41` lines) keeps the exact statements of `permEq`, `permutation`, `node`, and `pair`, proving `permEq` from `Perm.permute24_client_spec`, `Perm.permute24_pool_spec`, and canonical array injectivity, proving `permutation` and `node` from the client specifications, and proving `pair` from `Perm.pair_leaf_compress_24_client_spec`, `V2.Funds11.Poseidon24Ref.pair_leaf_compress_24_pool_spec`, and digest injectivity, with zero `rfl` against Pool code.
3. [QuadRound.lean](lean/QuadRound.lean) (`5488bfdc`, `81` lines), [RoundStores.lean](lean/RoundStores.lean) (`69f0bdf4`, `52` lines), and [WriteBlock.lean](lean/WriteBlock.lean) (`f5fe6cdc`, `105` lines) keep every exported theorem statement unchanged and use `Perm.internal_round_24_client_spec`, `Perm.full_round_24_client_spec`, `Perm.external_linear_24_client_spec`, and the client round-constant table lemmas, with zero references to `AspisV2Pool`.

Across all five files, no `AspisV2Pool` internal declaration is unfolded; the only Pool-side theorems used are the specification theorems exported by `V2.Funds11.Poseidon24Ref` (`permute24_pool_spec`, `merkle_node_compress_24_pool_spec`, `pair_leaf_compress_24_pool_spec`, and `m31_add_spec`), whose statements were unchanged from PIN-9. Consequently, a later internal optimisation of the vendored `solmath-fields` crate requires no edits to any of these five files.

We compiled each of the five ported files and each of their six direct dependants one level up singly (`-j1`) in capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, Lean `4.36.0-rc2`). All eleven passed with exit `0`, zero `sorry`, and zero swaps.

| Module | Role | Lean exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 prefix | Kind |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `RoundProof` | Ported client proof | 0 | 33.82 | 5,659,328 | 0 | `0f4efe09` | Measured |
| `ClientPermutation` | Ported client proof (`RoundProof` dependant) | 0 | 2.36 | 4,626,632 | 0 | `de4608a8` | Measured |
| `Absorb` | Direct dependant (`ClientPermutation`) | 0 | 2.61 | 4,644,356 | 0 | `28c7881f` | Measured |
| `QuadRound` | Ported client proof | 0 | 2.37 | 4,802,784 | 0 | `5488bfdc` | Measured |
| `QuadLoops` | Direct dependant (`QuadRound`) | 0 | 2.68 | 4,819,352 | 0 | `91f5a53d` | Measured |
| `VectorOps` | Direct dependant (`QuadRound`) | 0 | 2.38 | 4,831,792 | 0 | `28474334` | Measured |
| `WriteBlock` | Ported client proof | 0 | 2.83 | 4,816,148 | 0 | `f5fe6cdc` | Measured |
| `SplitInput` | Direct dependant (`WriteBlock`) | 0 | 2.67 | 4,830,368 | 0 | `fec1430c` | Measured |
| `WriteRate` | Direct dependant (`WriteBlock`) | 0 | 1.95 | 4,824,048 | 0 | `263d0fda` | Measured |
| `RoundStores` | Ported client proof | 0 | 2.34 | 4,831,880 | 0 | `69f0bdf4` | Measured |
| `Position` | Direct dependant (`RoundStores`) | 0 | 2.41 | 4,834,172 | 0 | `db26d51a` | Measured |

## Blocker 2 resolution: standalone axiom audit in `replay_pool_cone.py`

We updated [replay_pool_cone.py](replay_pool_cone.py) (`570805e3`) to match PIN-9's `replay_pin9.py` and `collect_pin9.py` behaviour:

- Intermediate modules are checked for exit status `0`, absence of `: error:`, `sorryAx`, `uses 'sorry'`, `Lean.ofReduceBool`, and `Lean.trustCompiler`, without running the baseline `#print axioms` filter on intermediate logs.
- The baseline `#print axioms` check runs once on the standalone audit file ([AuditPin10Pool.lean](AuditPin10Pool.lean) by default, or `--audit-file PATH`), parsing both `depends on axioms: [...]` and `does not depend on any axioms`, verifying that the printed theorem count equals the `#print axioms` line count in the audit file, and comparing every printed fully-qualified axiom name against the `86`-name baseline in [axioms-pin6.tsv](../auditfix/axioms-pin6.tsv).
- Added `--resume` (verifying cached cone `.olean` files by exact source SHA-256 and `exit=0` `.time` receipt), `--stop-on-error`, and `--audit-file`.

Three focused checks validated the fix on `BUILD_HOST`:

| Check | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Result | Kind |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| `replay_pool_cone.py --check` | 0 | 1.62 | 40,220 | 0 | Validated `308` cone modules (`8` new + `300` cone, `15` ported) and `1,669` read-only digests | Measured |
| `--only f10.Adapter --resume` | 0 | 2.46 | 2,816,836 | 0 | `f10.Adapter` compiled and passed | Measured |
| `--resume --audit-file AuditPin10Pool_bad.lean` (deliberate `axiom deliberate_test_axiom_pin10pool : True`) | 1 | 2.57 (`4.05` total) | 5,640,084 | 0 | Lean exited `0`; checker rejected with `FAIL: unexpected axioms outside 86-name baseline: ['deliberate_test_axiom_pin10pool']` | Measured |

## Prerequisite PIN-9 base and Pool-cone continuation

### Materialised `1,806`-module unchanged PIN-9 base

Because [REPLAY9.md](../REPLAY9.md) deleted its scratch build outputs on `BUILD_HOST` after archiving receipts, we materialised a fresh `pin9_base` directory matching [SELECTION-PIN9.tsv](../replay/SELECTION-PIN9.tsv) and [pin9-raw-lean.sha256](../pin9/pin9-raw-lean.sha256) (`0` SHA-256 mismatches across all `3,251` PIN-9 entries). As recorded in the initial check, [pool_unchanged_1669.tsv](../swapgates/receipts/pool_unchanged_1669.tsv) omits `137` transitive pure-package dependencies (`4` Lean 4 `module`-syntax files in `pin9_emit` imported via `public import`: `AspisV2Pin8.Types`, `AspisV2ProverPin8.Types`, `AspisV2ClientPin8.Types`, and `AspisV2ClientPin8.FunsExternal`; `5` `b3model` modules; and `128` `b3rank` modules), closing the unchanged import graph at `1,806` modules. Across existing workspaces on `BUILD_HOST`, `1,226` of those `1,806` modules had strictly per-source downward-closed verified `.olean` objects (`908` from `pin10.work/lean-b`, `148` from `b3model` and `b3rank`, and `170` strictly `AspisV2`-independent modules); we linked those `1,226` objects read-only and compiled the remaining `580` unchanged PIN-9 modules (including `AspisV2Client.FunsExternal` at `1.11` s and `AspisV2Client.Funs` at `55.83` s) fresh in capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `3` workers, `2,107.68` s elapsed, `0` failed, `0` swaps, measured).

### Three additional cone issues isolated and fixed during continuation

Continuing the Pool cone from the cached `1,806`-module base and compiled cone objects with `3` capped workers (`--resume --stop-on-error`) isolated three further issues before reaching `AuditPin10Pool.lean`:

1. **Shared dotted-namespace lookup in [replay_pool_cone.py](replay_pool_cone.py):** Lean 4 resolves dotted imports `A.B.C` inside the first `LEAN_PATH` root containing directory `A/`. When `cone_out/lib/nkwallet/join/` held a cone module, unchanged siblings in `pin9_base` (such as `nkwallet.join.ClientParityNK`) were hidden from `nkwallet.join.ClientOpeningNK`. We fixed `verify_and_stage_reuse` to link read-only per-file symlinks (with `.olean.server`, `.olean.private`, `.ir`, and `.ir.sig` siblings) for unchanged modules whose top-level dotted namespace appears in the cone, guarded in `compile_one` by asserting that no cone target or its parent directory is a symlink before writing.
2. **Missing `pin21:Vault7` in historical `pool_cone_299.tsv`:** `funds11.OrderedHistory` imports `Vault7` (`a666bb83`), which imports `AspisV2Pool.Funs` directly and had been omitted from `pool_cone_299.tsv`. Adding `EXTRA_CONE_PIN9_MODULES = [("pin21", "Vault7", "a666bb83...")]` in [replay_pool_cone.py](replay_pool_cone.py) closed the Pool cone at `308` modules (`8` new plus `300` cone; `Vault7` compiled cleanly in `7.21` s, `2,767,444` KiB RSS, `0` swaps).
3. **Two remaining POOLCAP ports in [port_poolcap_cone.py](port_poolcap_cone.py) (`fc803983`):** Compiling `funds11.OrderedHistory` for the first time exposed three port fixes (`accountsMatchState24_prefix` using `fail_eq_ok_false hCore`, renaming the shadowed `core` binder to `coreAcc` in `as2d_execution_of_processAtPhysicalW24`, and updating both `as2d` arms in `allPoolCheckpointsAuthentic_preserved_deposit` plus passing `entryCore` to `write_deposit_accounts_24_samePage_len`), and compiling `nkmodel.ChronoNK` exposed the missing `| setLimits =>` arm at line `944` mirroring `PoolCodeNK` (added as `port_chrono_nk`, making `10` POOLCAP ports plus `5` client-proof ports = `15` ported cone modules). Both modules were verified singly in capped scopes (`funds11.OrderedHistory`: `exit=0`, `104.28` s, `6,318,400` KiB RSS, `0` swaps; `nkmodel.ChronoNK`: `exit=0`, `5.01` s, `5,086,244` KiB RSS, `0` swaps) before resuming the final `80` cone modules.

### Complete 308-module cone and `AuditPin10Pool.lean` measurements

Every child compilation ran under `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 /usr/bin/time ... env LEAN_PATH=... lake env lean -j1 -M7000 -DElab.async=false` on Lean `4.36.0-rc2`. The final continuation segment (`228` to `308` plus `AuditPin10Pool.lean`) exited `0` in `632.18` s elapsed (`6,740,504` KiB peak RSS, `0` swaps).

| Metric | Value | Kind |
| --- | --- | --- |
| Combined Pool translation | `AspisV2Pool/Types.lean` `6c308b5a32868a26...`, `AspisV2Pool/Funs.lean` `5111141436d33568...` | Measured |
| Cone modules compiled and passed | `308/308` (`8` new + `300` cone; `15` ported: `10` POOLCAP + `5` client-proof) | Measured |
| `AuditPin10Pool.lean` (`d060f9e0`) | `exit=0`, `2.12` s wall, `5,663,616` KiB RSS, `0` swaps | Measured |
| Summed cone wall time (`308` modules) | `2,602.23` s (`2,604.35` s including `AuditPin10Pool.lean`) | Measured |
| Peak single-module RSS | `6,740,504` KiB (`6.43` GiB, on `nkwallet.join.ArithCommitNK`) | Measured |
| Slowest single module | `214.15` s (`nkwallet.join.RenderMeasureNK`, `6,488,504` KiB RSS) | Measured |
| Max swaps across all `309` invocations | `0` | Measured |
| Standalone `#print axioms` audit | `40/40` headlines printed, `86/86` union match against `axioms-pin6.tsv`, `0` outside baseline | Measured |

The complete `308`-module staged manifest is archived in [replay_pool_cone_staged_308.tsv](receipts/replay_pool_cone_staged_308.tsv), all `309` per-module timing and hash receipts are archived in [replay_pool_cone_runs.tsv](receipts/replay_pool_cone_runs.tsv), and the full `#print axioms` transcript is archived in [replay_pool_cone_axioms.txt](receipts/replay_pool_cone_axioms.txt).

## Axioms audit (`AuditPin10Pool.lean`)

All `40` `#print axioms` headlines in [AuditPin10Pool.lean](AuditPin10Pool.lean) compiled cleanly and printed fully-qualified axiom lists whose union is identical (`86/86`, `0` added, `0` removed) to the PIN-6/PIN-8/PIN-9 baseline in [axioms-pin6.tsv](../auditfix/axioms-pin6.tsv), with zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`:

- **Poseidon2 swap and `Poseidon24Ref` (`13` headlines, `3` axioms each: `propext`, `Classical.choice`, `Quot.sound`):** `SolmathFields.Correct.permute_correct`, `AspisV2Pool.solmath_fields.Correct.permute_correct`, `V2.PoolSwap.PoseidonEquiv.solmath_permutation_eq_permute24`, `V2.PoolSwap.PoseidonEquivPool.solmath_permutation_eq_permute24`, `V2.PoolSwap.PoolPermute.permute24_pool_crate`, `V2.Funds11.Poseidon24Ref.permute24_pool_spec`, `merkle_node_compress_24_pool_match`, `pair_leaf_compress_24_pool_match`, `derive_deposit_salt_24_pool_match`, `note_commitment_24_pool_match`, `pair_forest_global_root_24_pool_match`, `append_one_24_pool_preserves_invariant`, and `verifier_afterstate_preserves_invariant`.
- **Dispatch, calls, `AS2L` frame, and physical custody (`17` headlines, `26`–`69` axioms, all inside baseline):** `dispatch_pool_instruction_v1_exact` (`58`), `process_instruction_complete_dispatch` (`60`), `deposit_calls` (`43`), `deposit_calls_exact` (`43`), `setLimits_calls_exact` (`36`), `setLimits_effect` (`69`), `processAtW24_sound` (`69`), `funds_pin5_w24` (`69`), `payout_requires_proof_w24` (`69`), `funds_pin5_w24_joint` (`69`), `physical_custody_w24` (`69`), `native_sol_physical_custody_w24` (`69`), `legacy_spl_physical_custody_w24` (`69`), `create_or_allocate_pda_copy_cpis` (`26`), `as2l_payer_never_vault_and_cpis` (`36`), `as2l_limits_disjoint_from_protected_accounts` (`37`), and `as2l_preserves_protected_accounts` (`69`).
- **Top-level V2-PIN-8/PIN-9/PIN-10-POOL code headlines (`10` headlines, `6`–`86` axioms, all inside baseline):** `V2.NKRefine.PoolCode.cross_crate_binding_24_pin8_pool_eq` (`6`), `starkFailure_code_le` (`86`), `physicalCustody_code` (`86`), `PoolCodeRuntimeNK.toPoolRuntimeNK` (`86`), and `V2.NKRefine.Closeout8.{pool8_code, native_pool8_general_code, spl_pool8_general_code, single8_code, native_pool8_code, spl_pool8_code}` (`86` each).

## New runtime-modelling definitions in the ported cone

Across all `308` cone modules (`8` new modules plus `300` cone modules, of which `10` are modified by [port_poolcap_cone.py](port_poolcap_cone.py) and `5` are ported client-proof modules in [lean/](lean/)), exactly **three** new definitions model Solana runtime state transitions: `V2.Funds10.setLimitsLink`, `V2.Funds11.NativeSetLimitsLink24`, and `V2.Funds11.SplSetLimitsLink24`. None of the `7` Poseidon2 swap modules (`SolmathFields.*`, `Poseidon`, `poolswap.*`), `funds11/Poseidon24Ref.lean`, or the `5` ported client-proof modules introduces any runtime-modelling definition. In [As2lFrame.lean](lean/As2lFrame.lean), `CreateOrAllocateCpiSequence` is an inductive specification of the concrete Aeneas-translated System-program calls proved as a conclusion of `create_or_allocate_pda_copy_cpis`, rather than a runtime assumption.

None of the three new link definitions introduces a new primitive runtime row outside [TRUST-V2.md](../TRUST-V2.md); each combines the existing adopted rows (`AtomPoolOwnerWriteRow24`, `NonPoolNoPoolOwnedForgeRow24`, `SplR2_TokenCpiOwnerWrite24`, `UnseededWritableFrameRow24`, and `WriteAccountDataEffect24`) in a new `AS2L` link predicate mirroring the existing `AS2C` checkpoint link predicate. Each new definition is reproduced in full below alongside the adopted PIN-9 definition it mirrors, with exact differences noted below.

### 1. `V2.Funds10.setLimitsLink` (`f10/Links.lean`) mirroring `V2.Funds10.checkpointLink` (`f10/Links.lean`)

**New definition (`f10/Links.lean`, staged lines `38–68`):**

```lean
def setLimitsLink (p : PK) (v : Vault) (pre post : State)
    (a : Slice AI) (ix : Bytes) (e : Event) : Prop :=
    ∀ paused md mt master limits authority programdata system expected bump create masterBytes image,
      deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧
      Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧
      processor.require_unique_accounts a = .ok (.Ok ()) ∧
      Slice.index_usize a 0#usize = .ok master ∧
      Slice.index_usize a 1#usize = .ok limits ∧
      Slice.index_usize a 2#usize = .ok authority ∧
      Slice.index_usize a 3#usize = .ok programdata ∧
      Slice.index_usize a 4#usize = .ok system ∧
      deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧
      deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧
      deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧
      deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧
      solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧
      deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧
      (create = true →
        processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧
        ∃ sMaster seeds created,
          solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧
          seeds = Array.to_slice (Array.make 3#usize
            [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,
             Array.to_slice (Array.make 1#usize [bump])]) ∧
          processor.create_or_allocate_pda_copy_v1 rt () authority limits system
            deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧
      account_write.write_account_data_v1 limits 0#usize
        deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) →
      e = .setLimits ∧ v.key ≠ limits.key ∧
      ∃ prep, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧
        WriteAccountDataEffect24 prep post limits 0#usize 64#usize (Array.to_slice image)
```

**Existing adopted PIN-9 definition it mirrors (`f10/Links.lean`, PIN-9 lines `28–56`):**

```lean
def checkpointLink (p : PK) (v : Vault) (pre post : State)
    (a : Slice AI) (_ix : Bytes) (_rent : solana_rent.Rent) (e : Event) : Prop :=
    ∀ m c len bytes masterImage ref back s master lanes,
      ∀ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
      Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
        .ok (.Ok master) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
      read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
      ck.deployment_domain = master.identity.deployment_domain ∧
      ck.sequence = master.next_checkpoint_sequence ∧
      (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
        master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
      encode_checkpoint_24 ck = .ok bytes ∧
      (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
        aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
          { master with
            has_checkpoint := true,
            next_checkpoint_sequence := nextSeq,
            last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok masterImage)) ∧
      write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) →
      e = .checkpoint ∧ v.key ≠ c.key ∧ v.key ≠ m.key ∧
      ∃ prep mid, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧
        WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
        WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)
```

**Comparison:** `setLimitsLink` uses the same three consequent primitives as `checkpointLink` (`AtomPoolOwnerWriteRow24 p pre prep`, `prep v.key = pre v.key`, and `WriteAccountDataEffect24`), replacing the two writes (`200` B to `c` and `384` B to `m`) with the single `64`-byte write to `limits`. Both links assert `v.key ≠ target.key` and `prep v.key = pre v.key` across the optional System PDA creation CPI `pre → prep`. For `AS2L`, we independently proved `v.key ≠ limits.key` from the translated Rust code in `As2lFrame.as2l_limits_disjoint_from_protected_accounts` (for any Pool-owned account whose length is not `64` bytes and any account owned by neither `p` nor `sys`), and we proved that the funding payer `authority` is System-owned when `create = true` in `As2lFrame.as2l_payer_never_vault_and_cpis`.

### 2. `V2.Funds11.NativeSetLimitsLink24` (`funds11/RuntimeLinks.lean`) mirroring `V2.Funds11.NativeCheckpointLink24` (`funds11/RuntimeLinks.lean`)

**New definition (`funds11/RuntimeLinks.lean`, staged lines `1334–1367`):**

```lean
def NativeSetLimitsLink24 (p : PK) (v : Vault)
    (pre post : State) (a : Slice AI) (ix : Bytes) (e : Event) : Prop :=
  ∀ paused md mt master limits authority programdata system expected bump create masterBytes image,
    deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧
    Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧
    processor.require_unique_accounts a = .ok (.Ok ()) ∧
    Slice.index_usize a 0#usize = .ok master ∧
    Slice.index_usize a 1#usize = .ok limits ∧
    Slice.index_usize a 2#usize = .ok authority ∧
    Slice.index_usize a 3#usize = .ok programdata ∧
    Slice.index_usize a 4#usize = .ok system ∧
    deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧
    deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧
    deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧
    deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧
    solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧
    deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧
    (create = true →
      processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧
      ∃ sMaster seeds created,
        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧
        seeds = Array.to_slice (Array.make 3#usize
          [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,
           Array.to_slice (Array.make 1#usize [bump])]) ∧
        processor.create_or_allocate_pda_copy_v1 rt () authority limits system
          deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧
    account_write.write_account_data_v1 limits 0#usize
      deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) →
    e = .setLimits ∧ v.key ≠ limits.key ∧
    ∃ prep,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      prep v.key = pre v.key ∧
      WriteAccountDataEffect24 prep post limits 0#usize 64#usize (Array.to_slice image)
```

**Existing adopted PIN-9 definition it mirrors (`funds11/RuntimeLinks.lean`, PIN-9 lines `1321–1352`):**

```lean
def NativeCheckpointLink24 (p : PK) (v : Vault)
    (pre post : State) (a : Slice AI) (_ix : Bytes) (_rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ m c len bytes masterImage ref back s master lanes,
    ∀ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
    Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
      .ok (.Ok master) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
    read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
    solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
    ck.deployment_domain = master.identity.deployment_domain ∧
    ck.sequence = master.next_checkpoint_sequence ∧
    (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
      master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
    encode_checkpoint_24 ck = .ok bytes ∧
    (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        { master with
          has_checkpoint := true,
          next_checkpoint_sequence := nextSeq,
          last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok masterImage)) ∧
    write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) →
    e = .checkpoint ∧ v.key ≠ c.key ∧ v.key ≠ m.key ∧
    ∃ prep mid,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      prep v.key = pre v.key ∧
      WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
      WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)
```

**Comparison:** `NativeSetLimitsLink24` matches `NativeCheckpointLink24` clause for clause (`AtomPoolOwnerWriteRow24`, `NonPoolNoPoolOwnedForgeRow24`, `prep v.key = pre v.key`, and `WriteAccountDataEffect24`), differing only in the `AS2L` call signature and single `64`-byte write.

### 3. `V2.Funds11.SplSetLimitsLink24` (`funds11/RuntimeLinks.lean`) mirroring `V2.Funds11.SplCheckpointLink24` (`funds11/RuntimeLinks.lean`)

**New definition (`funds11/RuntimeLinks.lean`, staged lines `1561–1599`):**

```lean
def SplSetLimitsLink24 (p token sys : PK) (sv : SplVaultSpec24)
    (pre post : State) (a : Slice AI) (ix : Bytes) (e : Event) : Prop :=
  ∀ paused md mt master limits authority programdata system expected bump create masterBytes image,
    deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧
    Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧
    processor.require_unique_accounts a = .ok (.Ok ()) ∧
    Slice.index_usize a 0#usize = .ok master ∧
    Slice.index_usize a 1#usize = .ok limits ∧
    Slice.index_usize a 2#usize = .ok authority ∧
    Slice.index_usize a 3#usize = .ok programdata ∧
    Slice.index_usize a 4#usize = .ok system ∧
    deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧
    deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧
    deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧
    deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧
    solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧
    deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧
    (create = true →
      processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧
      ∃ sMaster seeds created,
        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧
        seeds = Array.to_slice (Array.make 3#usize
          [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,
           Array.to_slice (Array.make 1#usize [bump])]) ∧
        processor.create_or_allocate_pda_copy_v1 rt () authority limits system
          deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧
    account_write.write_account_data_v1 limits 0#usize
      deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) →
    e = .setLimits ∧ sv.vaultKey ≠ limits.key ∧ sv.mintKey ≠ limits.key ∧
    ∃ prep,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      SplR2_TokenCpiOwnerWrite24 p token sys pre prep ∧
      (prep = pre ∨
        ∃ limInfos,
          limInfos.val = [authority, limits, system] ∧
          UnseededWritableFrameRow24 limInfos pre prep ∧
          (∀ ai ∈ limInfos.val, ai.key = sv.vaultKey → ai.is_writable = false)) ∧
      WriteAccountDataEffect24 prep post limits 0#usize 64#usize (Array.to_slice image)
```

**Existing adopted PIN-9 definition it mirrors (`funds11/RuntimeLinks.lean`, PIN-9 lines `1504–1539`, with `CheckpointCpiInfos24` at lines `862–870`):**

```lean
def CheckpointCpiInfos24 (a : Slice AI) (ckInfos : Slice AI) : Prop :=
  ∃ (ckptAI payerAI sysAI : AI) (c0 c1 c2 : AI × (AI → Unit)),
    Slice.index_usize a 9#usize = .ok ckptAI ∧
    Slice.index_usize a 10#usize = .ok payerAI ∧
    Slice.index_usize a 11#usize = .ok sysAI ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone payerAI = .ok c0 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ckptAI = .ok c1 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone sysAI = .ok c2 ∧
    ckInfos = Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1])

def SplCheckpointLink24 (p token sys : PK) (sv : SplVaultSpec24)
    (pre post : State) (a : Slice AI) (_ix : Bytes) (_rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ m c len bytes masterImage ref back s master lanes,
    ∀ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
    Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
      .ok (.Ok master) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
    read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
    solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
    ck.deployment_domain = master.identity.deployment_domain ∧
    ck.sequence = master.next_checkpoint_sequence ∧
    (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
      master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
    encode_checkpoint_24 ck = .ok bytes ∧
    (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        { master with
          has_checkpoint := true,
          next_checkpoint_sequence := nextSeq,
          last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok masterImage)) ∧
    write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) →
    e = .checkpoint ∧ sv.vaultKey ≠ c.key ∧ sv.vaultKey ≠ m.key ∧
    ∃ prep mid,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      SplR2_TokenCpiOwnerWrite24 p token sys pre prep ∧
      (prep = pre ∨
        ∃ ckInfos, CheckpointCpiInfos24 a ckInfos ∧
          UnseededWritableFrameRow24 ckInfos pre prep ∧
          (∀ ai ∈ ckInfos.val, ai.key = sv.vaultKey → ai.is_writable = false)) ∧
      WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
      WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)
```

**Comparison (two differences):**

1. **`sv.mintKey ≠ limits.key`:** `SplSetLimitsLink24` includes `sv.mintKey ≠ limits.key` in its consequent, whereas `SplCheckpointLink24` omits `sv.mintKey ≠ c.key` and `sv.mintKey ≠ m.key`. In `SplCheckpointLink24`, `200 > 82` and `384 > 82` let `write_preserves_mint_decimals_of_hi_gt82` conclude SPL mint-decimals preservation from write length alone; because an `ASDL` write is `64 ≤ 82` bytes, `processAtPhysicalW24_preserves_invariant` uses `sv.mintKey ≠ limits.key` instead. We independently proved `sv.mintKey ≠ limits.key` from the translated Rust code in `As2lFrame.as2l_limits_disjoint_from_protected_accounts` whenever the mint is owned by `token ∉ {p, sys}`.
2. **`limInfos.val = [authority, limits, system]`:** `SplCheckpointLink24` binds `ckInfos` through `CheckpointCpiInfos24` (wrapping `AccountInfo.clone` on `[a[10], a[9], a[11]]`), whereas `SplSetLimitsLink24` states `limInfos.val = [authority, limits, system]` directly. We proved under `PoolAccountInfoCloneRow24` in `As2lFrame.create_or_allocate_pda_copy_cpis` that the cloned CPI account slice is `Array.to_slice (Array.make 3#usize [authority, limits, system])`.

### Modified existing dispatch, deposit, and chronology definitions

The remaining edits in [port_poolcap_cone.py](port_poolcap_cone.py) extend existing PIN-9 definitions without adding new runtime rows:

- `PoolMagic24` and `classifyPoolMagic` (`f10/Dispatch.lean`) add the `.as2l` magic (`[65, 83, 50, 76]`).
- `Event` (`f10/Effects.lean`) adds the `| setLimits` constructor (`incoming = 0`, `outgoing = 0`, `queries = []`).
- `depositLink` (`f10/Links.lean`), `NativeDepositLink24` (`funds11/RuntimeLinks.lean`), and `SplDepositLink24` (`funds11/RuntimeLinks.lean`) update only their call antecedents to split `a` into `coreAcc = a[0..len-1]` and trailing `lim = a[len-1]`, add `enforce_deposit_limits_24 p master.key lim plan rent = .ok (.Ok ())`, and pass `coreAcc` into the unchanged PIN-9 deposit consequents.
- `processAtW24` and `processAt` (`f10/Processor.lean`) add `| .as2l => setLimitsLink p v s t a ix e`, `processAtPhysicalW24` (`funds11/RuntimeLinks.lean`) adds `| .as2l => NativeSetLimitsLink24 p ⟨vaultKey, true⟩ s t a ix e` (native) and `| .as2l => SplSetLimitsLink24 p token sys sv s t a ix e` (SPL), `funds11/OrderedHistory.lean` passes `coreAcc` through its `as2d` replay cases, and `nkmodel/ChronoNK.lean` adds the `| setLimits =>` case mirroring `PoolCodeNK`.

## Re-staging the Pool cone when vendored `solmath-fields` changes

The vendored `crates/solmath-fields` crate is being optimised for M31 Poseidon2 before publication while keeping the statement of `SolmathFields.Correct.permute_correct` unchanged. When a new `crates/solmath-fields` revision lands, the boundary introduced by Step 1 isolates the source regeneration strictly to the crate translation, the Pool translation, and the thin `poolswap` mechanical bridge.

### Files regenerated

1. **Vendored crate and manifest:** `crates/solmath-fields/` (Rust source plus its updated Aeneas translation `crates/solmath-fields/proofs/lean/SolmathFields/{Types,Funs}.lean` and proof `crates/solmath-fields/proofs/lean/Poseidon.lean`, keeping the exact statement of `SolmathFields.Correct.permute_correct`) and [solmath-fields-vendor.sha256](../swapgates/solmath-fields-vendor.sha256).
2. **Combined swap-and-cap Pool translation:** `AspisV2Pool/{Types,TypesExternal,Funs,FunsExternal}.lean` emitted from the combined candidate source tree (`PIN-9 + overlay_poolswap.py + overlay_poolcap.py`) by Charon (`--include solmath_fields`) and Aeneas.
3. **Mechanical `poolswap` bridge:** [CratePool.lean](../poolswap/CratePool.lean) and [PoseidonEquivPool.lean](../poolswap/PoseidonEquivPool.lean), regenerated mechanically from `crates/solmath-fields/proofs/lean/Poseidon.lean` and [PoseidonEquiv.lean](../poolswap/PoseidonEquiv.lean) by [gen_pool_proofs.py](../poolswap/gen_pool_proofs.py).
4. **Conditional bridge check:** [PoolPermute.lean](../poolswap/PoolPermute.lean) and [PoseidonEquiv.lean](../poolswap/PoseidonEquiv.lean) require edits only if the crate changes the `M31::reduce` / `M31::get` wrapper API or the `SolmathFields.Correct.permutation` definition; if `permute_correct` and the `M31` wrapper API keep their statements, both stay unchanged.

### Files untouched after Step 1

No source edits are required in any of the following files (they only recompile against the new `--pool-emit` during the cone replay):

- All five ported client-proof modules in [lean/](lean/): [RoundProof.lean](lean/RoundProof.lean), [ClientPermutation.lean](lean/ClientPermutation.lean), [QuadRound.lean](lean/QuadRound.lean), [RoundStores.lean](lean/RoundStores.lean), and [WriteBlock.lean](lean/WriteBlock.lean).
- [funds11/Poseidon24Ref.lean](../poolswap/funds11/Poseidon24Ref.lean) (depends solely on `V2.PoolSwap.PoolPermute.permute24_pool_crate` and `V2.PoolSwap.PoseidonEquivPool.solmath_permutation_eq_permute24`).
- [As2lFrame.lean](lean/As2lFrame.lean), [port_poolcap_cone.py](port_poolcap_cone.py) (all `10` POOLCAP ports), [AuditPin10Pool.lean](AuditPin10Pool.lean), [replay_pool_cone.py](replay_pool_cone.py), and all `285` unchanged cone modules (`nkrefine/*`, `nkwallet/*`, `nkmodel/*`, `funds11/*`, `f10/*`, `Vault7`, and `run/proof` dependants).
- The entire `1,806`-module unchanged PIN-9 base (`--pin9-out`), which can be reused read-only without recompilation.

### Exact re-staging commands

Run on `BUILD_HOST` from the repository root inside capped systemd scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, Lean `4.36.0-rc2`, Charon `0.1.315`, Aeneas `0d21a9ec`):

```sh
# 1. Verify the updated vendored crate against its refreshed manifest
python3 -B docs/v2-128/swapgates/check_solmath_vendor.py \
  --vendor-dir crates/solmath-fields \
  --manifest docs/v2-128/swapgates/solmath-fields-vendor.sha256

# 2. Rebuild the combined candidate tree (PIN-9 + full swap + POOLCAP) and ELFs
bash docs/v2-128/pin10pool/build_candidate.sh <work>/cand --repo "$PWD"

# 3. Re-emit the combined Pool translation (Charon with --include solmath_fields + Aeneas)
#    using the exact command pattern in docs/v2-128/poolswap/host/emit_pool.sh against <work>/cand/src-pin10pool
#    into <work>/emit-capswap/raw/AspisV2Pool/{Types,TypesExternal,Funs,FunsExternal}.lean

# 4. Verify the emitted Pool solmath_fields bodies match the crate translation
python3 -B docs/v2-128/poolswap/compare_crate_bodies.py \
  <work>/emit-capswap/raw/AspisV2Pool/Funs.lean \
  crates/solmath-fields/proofs/lean/SolmathFields/Funs.lean

# 5. Regenerate the mechanical poolswap bridge files
python3 -B docs/v2-128/poolswap/gen_pool_proofs.py \
  crates/solmath-fields/proofs/lean/Poseidon.lean \
  docs/v2-128/poolswap/PoseidonEquiv.lean \
  docs/v2-128/poolswap

# 6. Preflight DAG validation and focused swap-bridge check before full cone compilation
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2
export AENEAS_LEAN=<aeneas-backends-lean>
export BCHLINK_LIB=<bchlink-lib>

python3 -B docs/v2-128/pin10pool/replay_pool_cone.py \
  --pin9-out <work>/pin9_base \
  --pool-emit <work>/emit-capswap \
  --out <work>/cone_out \
  --check

python3 -B docs/v2-128/pin10pool/replay_pool_cone.py \
  --pin9-out <work>/pin9_base \
  --pool-emit <work>/emit-capswap \
  --out <work>/cone_out \
  --workers 1 --stop-on-error \
  --only SolmathFields.Types,SolmathFields.Funs,Poseidon,AspisV2Pool.Types,AspisV2Pool.Funs,poolswap.CratePool,poolswap.PoolPermute,poolswap.PoseidonEquiv,poolswap.PoseidonEquivPool,funds11.Poseidon24Ref,RoundProof,ClientPermutation

# 7. Compile the remaining cone modules and run the standalone AuditPin10Pool.lean check
python3 -B docs/v2-128/pin10pool/replay_pool_cone.py \
  --pin9-out <work>/pin9_base \
  --pool-emit <work>/emit-capswap \
  --out <work>/cone_out \
  --workers 3 --resume --stop-on-error
```

## Cleanup and remaining obligations

After copying [replay_pool_cone_staged_308.tsv](receipts/replay_pool_cone_staged_308.tsv), [replay_pool_cone_runs.tsv](receipts/replay_pool_cone_runs.tsv), and [replay_pool_cone_axioms.txt](receipts/replay_pool_cone_axioms.txt) into the repository and verifying the deliberate-axiom negative audit test, we deleted the entire scratch workspace on `BUILD_HOST` (`183` GiB available on `/`).

Three follow-up items remain outside this Pool-cone fix:

1. Decide whether to adopt `V2.Funds10.setLimitsLink`, `V2.Funds11.NativeSetLimitsLink24`, and `V2.Funds11.SplSetLimitsLink24` in [TRUST-V2.md](../TRUST-V2.md) as mirrors of the adopted `AS2C` checkpoint links.
2. Re-stage and replay the `308`-module Pool cone once using the procedure above after the final optimised `crates/solmath-fields` revision is vendored, and record the new Pool ELF and `AspisV2Pool` hashes.
3. Update [pool_unchanged_1669.tsv](../swapgates/receipts/pool_unchanged_1669.tsv) if future runs construct `--pin9-out` solely from that TSV, so the `137` transitive pure-package dependencies (`4` `pin9_emit` `module` files, `5` `b3model`, `128` `b3rank`) are listed explicitly.
