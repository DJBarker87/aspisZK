# V2-PIN-10-POOL candidate assembly: V2-PIN-9 with `solmath-fields` Poseidon2 and on-chain deposit limits

This record assembles and verifies the Pool side of the next Aspis V2 pin on branch `v2-128-pin10pool`. The candidate combines the V2-PIN-9 base ([V2-PIN-9.md](V2-PIN-9.md)), the full `solmath-fields` Poseidon2 swap ([POOLSWAP.md](POOLSWAP.md) and [SWAPGATES.md](SWAPGATES.md)), and the POOLCAP on-chain deposit limits and pause gate ([POOLCAP.md](POOLCAP.md)). The Verifier, Registry and Upload programs remain unchanged from V2-PIN-9. The mod64 verifier patch from `v2-128-pin10` is excluded; only its test-only Pool fixes are carried across so that `cargo test -p aspis-pool --release` builds and passes on the combined tree.

No deployment, pin promotion, or full Pool-cone Lean replay was performed here. Every runtime, build, CPI, stack and unit-test gate ran on `BUILD_HOST` in release mode inside individual capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j2` or `-j1`, zero swaps), and all Lean checks were focused single-file compilations into a fresh object directory with read-only reuse of verified PIN-9 base objects.

## 1. Candidate build script and ELF reproducibility

The reproducible assembly script [build_candidate.sh](pin10pool/build_candidate.sh) starts from the pinned V2-PIN-9 source tree (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` plus the V2-PIN-9 overlays), checks the vendored `crates/solmath-fields` directory against [solmath-fields-vendor.sha256](swapgates/solmath-fields-vendor.sha256) using [check_solmath_vendor.py](swapgates/check_solmath_vendor.py), and applies three overlays in sequence: [overlay_poolswap.py](poolswap/overlay_poolswap.py) pointing at the vendored crate, [overlay_poolcap.py](poolcap/overlay_poolcap.py), and the test-only patch [overlay_pool_tests.py](pin10pool/overlay_pool_tests.py).

Two clean release builds of `aspis-pool` with `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1` (`cargo-build-sbf --tools-version v1.57 --arch v3 --offline -j 2 -- --locked --features v7-pair-forest-one-tx-candidate,r1-split-checkpoint`), plus a third clean build from a tree without `overlay_pool_tests.py`, produced strictly byte-identical ELFs (measured; [elfs.tsv](pin10pool/receipts/elfs.tsv)). Rebuilding Verifier, Registry and Upload under Profile N (`lto = "fat"`, `codegen-units = 1`, `opt-level = 2`, `cdylib`) from the same combined workspace produced ELFs byte-identical to V2-PIN-9.

| Target | Artifact | Size (B) | SHA-256 | Frame diags | Comparison | Kind |
| --- | --- | ---: | --- | ---: | --- | --- |
| Pool CGU=1 run 1 | `aspis_pool.so` | 326,968 | `632b264221ac2e3235c9109afdd647f6ee40faff412e9a66b6c89fd4805e7d66` | 28 | Candidate baseline | Measured |
| Pool CGU=1 run 2 | `aspis_pool.so` | 326,968 | `632b264221ac2e3235c9109afdd647f6ee40faff412e9a66b6c89fd4805e7d66` | 28 | Byte-identical to run 1 | Measured |
| Pool CGU=1 (no test overlay) | `aspis_pool.so` | 326,968 | `632b264221ac2e3235c9109afdd647f6ee40faff412e9a66b6c89fd4805e7d66` | 28 | Byte-identical to run 1 | Measured |
| Verifier (Profile N) | `aspis_r1_cost_probe_program.so` | 857,224 | `6c2b434b02113628b7ffd8d248ab88d3a7f59c4494db09327fc4aeb37256e447` | 0 | Byte-identical to PIN-9 | Measured |
| Registry (Profile N) | `aspis_registry.so` | 179,312 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` | 0 | Byte-identical to PIN-9 | Measured |
| Upload (Profile N) | `aspis_upload.so` | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` | 0 | Byte-identical to PIN-9 | Measured |
| CPI test fixture | `aspis_cpi_caller.so` | — | `9a5e33f3e9c4dc1885bc4ca1a3dd8ab7dd02a18e6bdfbc89c94c496566075765` | 0 | Test fixture only | Measured |

Compared with V2-PIN-9 (`313,712` B, `6e7e3627`), the combined Pool ELF grows by `13,256` bytes (`+5,696` B from the `solmath-fields` Poseidon2 swap and `+7,560` B from `deposit_limits` and the `AS2L` dispatcher path).

## 2. Pool unit tests on the combined tree

On the unmodified swap tree, `cargo test -p aspis-pool --release` stops inside `aspis-statement` because the Pool's `[dev-dependencies]` did not enable the `r0` and audit feature flags needed by `#[cfg(test)]` modules (`differential_pool_tests.rs` also pre-dated the `vault_authority_bump` parameter added in V2-PIN-7). [overlay_pool_tests.py](pin10pool/overlay_pool_tests.py) ports `patch_pool_tests` from `archive/v2-128-pin10:docs/v2-128/v2pin10/overlay_pin10.py`, touching only `[dev-dependencies]` in `programs/aspis-pool/Cargo.toml` and `#[cfg(test)]` code in `programs/aspis-pool/src/differential_pool_tests.rs`. As shown in Section 1, removing this overlay leaves the deployed SBF binary `632b2642` byte-identical.

| Unit test command | Features | Passed | Failed | Wall (s) | Peak RSS (KiB) | Swaps | Kind |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| `cargo test -p aspis-pool --release --offline --locked -j 2` | default | 62 | 0 | 69.62 | 555,404 | 0 | Measured |
| `cargo test -p aspis-pool --release --offline --locked -j 2 --features v7-pair-forest-one-tx-candidate,r1-split-checkpoint` | deployed | 143 | 0 | 18.89 | 496,268 | 0 | Measured |

The deployed-feature run includes all six `deposit_limits` unit tests (`encode_decode_deposit_limits_roundtrip`, `decode_set_deposit_limits_instruction_rejects_bad_magic_and_flags`, `enforce_limits_rejects_paused`, `enforce_limits_checks_single_and_total_caps`, `enforce_limits_zero_means_unlimited`, `as2l_gate_matches_only_as2l_magic`).

## 3. `AS2L` via CPI and the CPI gate analysis

To test the multisig upgrade-authority CPI path, we built a minimal sBPF v3 caller program [cpi_caller](pin10pool/cpi_caller/src/lib.rs) (`aspis_cpi_caller.so`, SHA-256 `9a5e33f3...`) supporting three forwarding modes: Mode 0 forwards the outer transaction signer with `invoke`, Mode 1 signs for its own PDA `["multisig-auth", bump]` with `invoke_signed`, and Mode 2 invokes the target with every signer flag stripped. The signed LiteSVM suite [v2_pin10pool_cpi.rs](pin10pool/v2_pin10pool_cpi.rs) executed `41` tests (`28` negative, `13` positive) against Pool ELF `632b2642`, and all `41/41` passed in `5.06` s (`64,420` KiB peak RSS, `0` swaps; [cpi_gate.json](pin10pool/receipts/cpi_gate.json)).

| Test group | Cases | Result | Measured CU / error code | Kind |
| --- | ---: | --- | --- | --- |
| Multisig PDA `AS2L` create, update, clear (`invoke_signed`) | 3 positive | All pass; master, vault and lanes untouched | `17,209` / `14,421` / `14,419` CU | Measured |
| Post-CPI `AS2D` enforcement (paused, above cap, at cap) | 2 neg, 1 pos | Paused `0x41532040`, over cap `0x41532041`, at cap passes | `313,963` CU (at cap) | Measured |
| Forwarded external signer `AS2L` create and update (`invoke`) | 2 positive | All pass | `15,596` / `12,808` CU | Measured |
| Unsigned, stripped-signer, wrong-signer, wrong-PDA, non-`invoke_signed` PDA `AS2L` | 5 negative | All rejected, state unchanged | `0x41532044` | Measured |
| Revoked upgrade authority (`None`) via CPI | 1 negative | Rejected, state unchanged | `0x41532045` | Measured |
| Fake `ProgramData` (non-PDA, System-owned, other program's `ProgramData`) | 3 negative | All rejected, state unchanged | `0x41532044` | Measured |
| Wrong limits PDA (random, other pool, vault, lane 0) and duplicate master | 5 negative | All rejected, state unchanged | `0x41532043` / `InvalidArgument` | Measured |
| Malformed `AS2L` data (short, wrong version) | 2 negative | All rejected, state unchanged | `InvalidInstructionData` | Measured |
| Non-`AS2L` via CPI (`AS2I` SOL/SPL, `AS2D` SOL/SPL, `AS2C` SOL/SPL, real-proof `ASQ2` SOL, unknown/short/empty magic) | 10 negative | All rejected, state unchanged | `0x41532036` (`CpiInvocationForbidden`) | Measured |
| Identical non-`AS2L` top-level controls (`AS2I`, `AS2D`, `AS2C`, real-proof `ASQ2`) | 7 positive | All pass | `ASQ2` SOL: `1,161,547` CU | Measured |

Why the CPI gate exists and why exempting only `AS2L` cannot affect deposits or spends: in V2-PIN-9, `processor::process_instruction` calls `require_transaction_level_invocation_v1` (enforcing `get_stack_height() == TRANSACTION_LEVEL_STACK_HEIGHT`) before dispatching any Pool instruction. That gate guarantees that every Pool state transition affecting note trees, checkpoints, nullifiers, or vault custody is a top-level transaction instruction rather than a nested CPI, preventing an adversarial outer program from composing flash-loan or re-entrant flows around Pool deposits or spends and ensuring that client-side transaction scanners observe every tree-mutating call at stack height 1. Exempting only `is_set_deposit_limits_gate_v1` (which matches strictly when `instruction_data.len() >= 4` and `instruction_data[..4] == b"AS2L"`) preserves the exact PIN-9 stack-height gate on `AS2I`, `AS2D`, `AS2C`, `ASQ2`, and every unknown or short magic. Moreover, `process_set_deposit_limits_w24` cannot alter deposit or spend state: it reads only `master` (authenticating it as a Pool-owned pair-forest master PDA) and `ProgramData` (verifying `BPF_LOADER_UPGRADEABLE` ownership, the `ProgramData` PDA for `program_id`, tag `1`, and `authority.is_signer`), writes only the 64-byte `ASDL` record in the derived `["aspis-deposit-limits", master]` PDA, and on first creation invokes only the System program to fund 64 bytes of rent from the System-owned `authority` payer. In POOLCAP terms, the sole observable effect of `AS2L` on subsequent transactions is narrowing or widening the deposit admission predicate `enforce_deposit_limits_24` evaluated by `AS2D`; spends (`ASQ2`), checkpoints (`AS2C`), vault custody balances, Merkle frontiers, and nullifier markers are completely disjoint from `AS2L`.

## 4. Focused Lean proofs and updated Pool-cone replay plan

We audited all `299` Pool-cone modules in [pool_cone_299.tsv](swapgates/receipts/pool_cone_299.tsv) against the combined swap+cap Pool translation (`AspisV2Pool/Types.lean` `6c308b5a32868a26...`, `AspisV2Pool/Funs.lean` `5111141436d33568...`, emitted with zero new externals or axioms). Across the entire 299-module cone, besides `AspisV2Pool.{Types,Funs}` and `funds11.Poseidon24Ref`, exactly nine modules case-split on the Pool dispatcher `process_instruction` / `dispatch_pool_instruction_v1`, on `Event`, or on the `AS2D` account slice:

1. `f10.Dispatch`
2. `funds5.Outer`
3. `f10.Calls`
4. `f10.Effects`
5. `f10.Links`
6. `f10.Processor`
7. `funds11.RuntimeLinks`
8. `funds11.OrderedHistory`
9. `nkrefine.PoolCodeNK`

Every other Pool-cone module (including `PoolExpiry6`, `SettlementExpiry6`, `f10.Writes`, `f10.Readback`, `f10.Custody`, `f10.Genesis`, `f10.Sequence`, `f10.Joint`, and `nkrefine.Single8Code`) requires zero edits. All nine ports are automated with exact anchor assertions in [port_poolcap_cone.py](pin10pool/port_poolcap_cone.py).

### Statement changes (before / after)

No top-level security or custody headline is weakened or altered. The exact declaration changes in the intermediate dispatcher, deposit, and physical-link layer are listed below.

| Declaration | Module | PIN-9 statement | V2-PIN-10-POOL statement | Reason |
| --- | --- | --- | --- | --- |
| `PoolMagic24` | `f10.Dispatch` | `as2i \| as2c \| as2d \| asq2 \| as21 \| as20 \| asq8 \| other` | Adds `\| as2l` (`[65, 83, 50, 76]`) | New `AS2L` instruction magic |
| `process_instruction_complete_dispatch` | `f10.Dispatch` | Unconditional `∃ sh, runtime_stack_height_v1 = .ok sh ∧ TRANSACTION_LEVEL_STACK_HEIGHT = .ok sh` | Guarded by `classifyPoolMagic instruction_data ≠ .as2l → ∃ sh, ...` | `AS2L` is intentionally CPI-callable by a multisig upgrade authority; every non-`AS2L` call retains the exact PIN-9 stack-height proof |
| `dispatch_pool_instruction_v1_exact` | `f10.Dispatch` | `as2i`, `as2c`, `as2d`, `asq2`; `_ => False` | Adds `\| .as2l => ∃ u, deposit_limits.process_set_deposit_limits_w24 ... = .ok (.Ok (), u)` | Honest accounting for the new dispatcher arm |
| `deposit_calls`, `deposit_calls_exact` | `funds5.Outer`, `f10.Calls` | Quantifies over `a` directly | Splits `a` into `coreAcc = a[0..len-1]` and trailing `lim = a[len-1]`, exposes `enforce_deposit_limits_24 p master.key lim plan rent = .ok (.Ok ())` | `AS2D` now takes the limits PDA as its final account |
| `setLimits_calls_exact` | `f10.Calls` | *(new)* | Extracts decode, `len = 5`, `require_unique_accounts`, master/authority/PDA/plan checks, optional `create_or_allocate_pda_copy_v1`, and the 64-byte `write_account_data_v1` on `limits = a[1]` | Needed to prove `AS2L` effect and account/CPI frame |
| `Event` | `f10.Effects` | `init \| deposit \| checkpoint \| spend` | Adds `\| setLimits` (`incoming = 0`, `outgoing = 0`, `queries = []`) | Models `AS2L` steps inside execution traces |
| `depositLink`, `NativeDepositLink24`, `SplDepositLink24` | `f10.Links`, `funds11.RuntimeLinks` | Quantifies over `a` | Quantifies over `coreAcc`, `lim`, and `enforce_deposit_limits_24` | Mirrors `deposit_calls_exact` |
| `setLimitsLink`, `NativeSetLimitsLink24`, `SplSetLimitsLink24` | `f10.Links`, `funds11.RuntimeLinks` | *(new)* | Same `AtomPoolOwnerWriteRow24` + `NonPoolNoPoolOwnedForgeRow24` + (`SPL-R2` + `UnseededWritableFrameRow24` for SPL) + `WriteAccountDataEffect24` (64 B on `limits`, disjoint from vault and mint) model used by `checkpointLink` and `depositLink` | Closes the `AS2L` arm of `processAtW24` and `processAtPhysicalW24` |
| `processAtW24`, `processAt`, `processAtPhysicalW24` | `f10.Processor`, `funds11.RuntimeLinks` | `\| .as2l` fell into `\| _ => False` | Dispatches `\| .as2l` to `setLimitsLink` / `NativeSetLimitsLink24` / `SplSetLimitsLink24` | Quantifies over all succeeding `process_instruction` branches |

Unchanged headlines (verbatim PIN-9 types): `V2.Funds10.funds_pin5_w24`, `V2.Funds10.payout_requires_proof_w24`, `V2.Funds10.funds_pin5_w24_joint`, `V2.Funds11.physical_custody_w24`, `V2.Funds11.native_sol_physical_custody_w24`, `V2.Funds11.legacy_spl_physical_custody_w24`, `V2.Expiry6.process_instruction_asq2_not_expired`, `V2.NKRefine.PoolCode.physicalCustody_code`, `V2.NKRefine.PoolCode.starkFailure_code_le`, `V2.NKRefine.Closeout8.pool8_code`, `V2.NKRefine.Closeout8.single8_code`, `V2.NKRefine.Closeout8.native_pool8_code`, and `V2.NKRefine.Closeout8.spl_pool8_code`.

### `AS2L` account-state frame and System-CPI proofs

In [As2lFrame.lean](pin10pool/lean/As2lFrame.lean) (`namespace V2.Pin10Pool.As2lFrame`), using the exact same `AdoptedV1SdkRows24`, `AccountsMatchState24`, `AtomPoolOwnerWriteRow24`, and `WriteAccountDataEffect24` model as the deposit and custody theorems, we proved four theorems with zero `sorry` and zero new axioms:

1. `create_or_allocate_pda_copy_cpis`: proves that whenever `processor.create_or_allocate_pda_copy_v1` succeeds, `payer.owner = sys`, `account.owner = sys`, `account` is empty (`data_is_empty = .ok true`), and the only CPIs executed are one of three System-program sequences on `[payer, account, system]` (`CreateOrAllocateCpiSequence`): either `create_account(payer, account, required_lamports, exact_bytes, owner)` when `account_lamports = 0`, or `transfer(payer, account, deficit)` followed by `allocate(account, exact_bytes)` and `assign(account, owner)` when `deficit ≠ 0`, or `allocate` followed by `assign` when `deficit = 0`.
2. `as2l_payer_never_vault_and_cpis`: proves that whenever `AS2L` succeeds with `create = true`, `authority.owner = sys` and `(sPre authority.key).copied_owner = sys`, so the funding source `authority` can never equal any non-System-owned account (native SOL vault, SPL vault or mint, master, lanes, root pages, checkpoints, or nullifier markers), and its only CPIs are the rent-funding `CreateOrAllocateCpiSequence` for `limits`.
3. `as2l_limits_disjoint_from_protected_accounts`: proves from `plan_deposit_limits_account_v1` that `limits = a[1]` has either `(owner = p ∧ len = 64)` or `(owner = sys ∧ len = 0)` in `sPre`, so `limits.key` is strictly disjoint from every SPL-owned account (vault and mint, when `token ≠ p, sys`) and every Pool-owned account whose data length is not `64` bytes (native vault `0` B, nullifier marker `48` B, checkpoint `200` B, master `384` B, lane `928` B, root page `5,184` B).
4. `as2l_preserves_protected_accounts`: proves under `setLimitsLink` that a succeeding `AS2L` step leaves `cash v` unchanged, preserves every `MarkerOccupied24` nullifier marker, and leaves every pre-existing Pool-owned account with data length `≠ 64` with identical owner, identical data bytes, and non-decreasing lamports.

### Focused Lean verification results

Running [check_lean_focused.sh](pin10pool/check_lean_focused.sh) on `BUILD_HOST` compiled all `28` modules of the focused dispatcher, deposit, custody, expiry, and `AS2L` frame chain into a fresh object directory (`lake env lean -j1 -M7000 -DElab.async=false`, capped 6G/8G/Swap=0 per file; [lean_focused.tsv](pin10pool/receipts/lean_focused.tsv)), and verified that all nine `port_poolcap_cone.py` ports (including `funds11.OrderedHistory` and `nkrefine.PoolCodeNK`) match their exact PIN-7/8/9 sources cleanly.

| Metric | Result | Kind |
| --- | --- | --- |
| Focused modules compiled (`AspisV2Pool.*`, `funds2.*`, `f10.*`, `funds5.*`, `PoolExpiry6`, `SettlementExpiry6`, `funds11.RuntimeLinks`, `pin10pool.As2lFrame`, `pin10pool.AuditFocused`) | `28 / 28` exit `0`, `0` failed, `0` `sorryAx` | Measured |
| Summed single-file wall time | `143.13` s (`funds11.RuntimeLinks` slowest at `60.90` s; `AspisV2Pool.Funs` `13.75` s; `pin10pool.As2lFrame` `3.61` s) | Measured |
| Peak single-module RSS | `3,176,764` KiB (`3.03` GiB on `f10.Writes`), `0` swaps | Measured |
| Axiom audit (`pin10pool.AuditFocused`, [lean_focused_axioms.txt](pin10pool/receipts/lean_focused_axioms.txt)) | `18` theorems audited, `69` distinct axioms, `0` outside the 86-name baseline ([axioms-pin6.tsv](auditfix/axioms-pin6.tsv)) | Measured |

### Updated Pool-cone replay plan (for release point; not run here)

The release-point Pool-cone replay script [replay_pool_cone.py](pin10pool/replay_pool_cone.py) updates `swapgates/replay_pool_cone.py` to stage the combined swap+cap `AspisV2Pool.{Types,Funs}` (`6c308b5a` / `51111414`), apply `port_poolcap_cone.py` to the nine ported cone modules, add `pin10pool.As2lFrame`, and audit all `39` headlines (the 13 swap/crate theorems, 16 ported dispatcher/deposit/custody/`As2lFrame` theorems, and 10 `PoolCodeNK`/`Single8Code` theorems) via [AuditPin10Pool.lean](pin10pool/AuditPin10Pool.lean) against the 86-name baseline (fixing the column-1 CSV parsing bug from the earlier draft). The full release-point cone compiles `307` modules (`8` new + `299` cone) plus `AuditPin10Pool.lean` while reusing `1,669` unchanged PIN-9 modules read-only (`~2,528` CPU-s, `~14–16` min elapsed at three capped 8 GiB workers, estimated peak `~6.62` GiB from REPLAY9).

## 5. Combined runtime, upgrade, stack and CU gates

All runtime gates ran on `BUILD_HOST` against the final CGU=1 Pool ELF `632b2642` and the V2-PIN-9 Verifier ELF `6c2b434b` via [run_gates.sh](pin10pool/run_gates.sh).

### 249-case negative suite, lifecycle matrix, and 28-case verifier ceiling

| Gate | Scope | Result | Wall (s) | Peak RSS (KiB) | Receipt | Kind |
| --- | --- | --- | ---: | ---: | --- | --- |
| Negative and lifecycle suite | `212` negative + `37` positive (including all POOLCAP checks) | `249 / 249` pass | 67.49 | 34,488 | [negative_pin10pool.json](pin10pool/receipts/negative_pin10pool.json) | Measured |
| Lifecycle matrix (`fresh`, bumps `241` & `254`) | `16` SOL/SPL lifecycle cases on `632b2642` | `16 / 16` pass (`ASQ2` peak `1,182,500` CU) | 77.61 | 64,728 | [matrix_fresh_241.json](pin10pool/receipts/matrix_fresh_241.json), [matrix_fresh_254.json](pin10pool/receipts/matrix_fresh_254.json) | Measured |
| Lifecycle matrix (`upgrade`, bumps `241` & `254`) | `16` lifecycle + `84` POOLCAP checks (`SOL`/`SPL` old-list reject, substituted PDA, caps, vault donation, pause + spend while paused) | `16 / 16` + `84 / 84` pass (`ASQ2` peak `1,182,542` CU) | 82.03 | 66,212 | [matrix_upgrade_241.json](pin10pool/receipts/matrix_upgrade_241.json), [matrix_upgrade_254.json](pin10pool/receipts/matrix_upgrade_254.json) | Measured |
| Verifier ceiling (`cuceil9`) | `28` worst-case single-tx spend/verifier ceiling cases | `28 / 28` strict pass (`< 1,300,000` CU); worst `1,194,121` CU (`105,879` CU headroom, unchanged from PIN-9) | 170.70 | 63,920 | [cuceil9_pin10pool.json](pin10pool/receipts/cuceil9_pin10pool.json) | Measured |

### In-place upgrade rehearsal from PIN-9 state (no limits account created)

Using signed `BPFLoaderUpgradeab1e11111111111111111111111` transactions in LiteSVM ([upgrade_nolimits.json](pin10pool/receipts/upgrade_nolimits.json)), we initialised both a native SOL pool and a legacy SPL pool (bump `241`) under the PIN-9 Pool ELF (`6e7e3627`), ran Phase 1 deposits, checkpoints, and a pre-upgrade `ASQ2` spend, executed `ExtendProgram` by `+13,256` B (`2,520` CU) and `Upgrade` (`2,370` CU) to `632b2642`, and ran Phase 2 **without ever calling `AS2L` or creating a limits account**. Every post-upgrade `AS2C` checkpoint and `ASQ2` transfer/withdrawal succeeded with the exact PIN-9 account list (no limits account created or passed), every post-upgrade `AS2D` deposit succeeded unrestricted when passing the unset System-owned limits PDA as its final account (while `matrix_upgrade_{241,254}` confirms that omitting that trailing account fails with `NotEnoughAccountKeys`), pre-upgrade nullifier replay remained rejected, and every account matched the PIN-9 control byte for byte across all `21` steps per asset (`42` transactions total).

| Phase 2 step (upgraded to `632b2642`, no limits PDA created) | SOL PIN-9 CU | SOL upgraded CU | SOL delta | SPL PIN-9 CU | SPL upgraded CU | SPL delta | State equal | Kind |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| `AS2D` lane 0 (continuing PIN-9 frontier) | 738,333 | 312,262 | −426,071 | 747,073 | 320,821 | −426,252 | Byte-identical | Measured |
| `AS2D` lane 3 (fresh genesis page) | 739,951 | 313,846 | −426,105 | 750,744 | 324,435 | −426,309 | Byte-identical | Measured |
| `AS2D` lane 2 (continuing PIN-9 frontier) | 738,250 | 312,262 | −425,988 | 747,146 | 320,823 | −426,323 | Byte-identical | Measured |
| `AS2C` Checkpoint 2 (no limits account) | 265,389 | 140,486 | −124,903 | 266,845 | 141,986 | −124,859 | Byte-identical | Measured |
| `ASQ2` transfer (pre-upgrade note, fee 37, no limits account) | 1,161,159 | 1,161,162 | +3 | 1,171,588 | 1,171,591 | +3 | Byte-identical | Measured |
| `AS2C` Checkpoint 3 (no limits account) | 265,408 | 140,488 | −124,920 | 265,456 | 140,585 | −124,871 | Byte-identical | Measured |
| `ASQ2` withdrawal (post-upgrade deposit, fee 37, no limits account) | 1,166,678 | 1,166,681 | +3 | 1,179,047 | 1,179,050 | +3 | Byte-identical | Measured |
| `ASQ2` withdrawal (post-upgrade transfer output, fee 37, no limits account) | 1,165,148 | 1,165,151 | +3 | 1,175,601 | 1,175,604 | +3 | Byte-identical | Measured |

### Worst-case CU table vs V2-PIN-9

Measured from [probes_pin9.json](pin10pool/receipts/probes_pin9.json), [probes_pin10pool.json](pin10pool/receipts/probes_pin10pool.json), [worst_cu_pin9.json](pin10pool/receipts/worst_cu_pin9.json), [worst_cu_pin10pool.json](pin10pool/receipts/worst_cu_pin10pool.json), and [cuceil9_pin10pool.json](pin10pool/receipts/cuceil9_pin10pool.json) (all single-transaction under the `1,300,000` CU budget):

| Instruction / worst-case probe | PIN-9 (`6e7e3627`) CU | V2-PIN-10-POOL (`632b2642`) CU | Delta | Headroom under 1.3M | Kind |
| --- | ---: | ---: | ---: | ---: | --- |
| `AS2I` SOL (all 10 PDAs prefunded) | 122,537 | 122,541 | +4 | 1,177,459 | Measured |
| `AS2I` SPL (all 10 PDAs prefunded) | 131,999 | 132,003 | +4 | 1,167,997 | Measured |
| `AS2D` SOL (tree boundary last leaf, prefunded) | 749,429 | 323,346 | −426,083 | 976,654 | Measured |
| `AS2D` SPL (rollover 127, prefunded, 512 B payload) | 761,302 | 337,983 | −423,319 | 962,017 | Measured |
| `AS2C` checkpoint (max lanes, max seq, prefunded) | 272,237 | 147,393 | −124,844 | 1,152,607 | Measured |
| `AS2L` top-level create / update (SOL; SPL +3,000 CU PDA bump) | — | 11,408 / 8,620 | new | 1,288,592 | Measured |
| `AS2L` multisig PDA CPI create / update | — | 17,209 / 14,421 | new | 1,282,791 | Measured |
| `ASQ2` `pool_rol127_wc_max_odd_prefunded` | 1,192,845 | 1,192,848 | +3 | 107,152 | Measured |
| `ASQ2` `adv_241_wc_max_c2700_pref1_rol_d18_coll` (`cuceil9` max) | 1,194,121 | 1,194,121 | 0 | 105,879 | Measured |

### Static and dynamic stack / frame check

Inspecting the unstripped sBPF v3 ELF `sbpfv3-solana-solana/release/aspis_pool.so` (`llvm-objdump -t --demangle` and `-d --demangle`, [static_frames.json](pin10pool/receipts/static_frames.json)) shows `264` linked `.text` functions (`+8` over the swap-only build for `deposit_limits`), `0` matches for `aspis_core::r0` or `trace_v4::build_spend_trace_v4` (all `28` compiler frame warnings belong to unlinked dead library code), and `0` linked functions exceeding the `4,096`-byte sBPF v3 frame ceiling.

Dynamic register-traced LiteSVM execution (`litesvm/register-tracing`, `SBF_TRACE_DIR`, [stack_dynamic.json](pin10pool/receipts/stack_dynamic.json)) confirms that checkpoints match PIN-9 identically and deposits add exactly one wrapper frame (`+1` depth, `+0` B single-frame peak, `+96` B cumulative live) for `process_pair_forest_deposit_limited_w24`:

| Traced case | Max call depth (/ 64) | Allocated stack (B) | Peak single frame (B / 4,096) | Peak cumulative live (B) | Delta vs PIN-9 | Kind |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| `as2d_sol_genesis` | 10 | 40,960 | 2,288 | 6,848 | +1 frame, +0 B single, +96 B live | Measured |
| `as2d_sol_same_page` | 9 | 36,864 | 2,288 | 6,848 | +1 frame, +0 B single, +96 B live | Measured |
| `as2d_spl_genesis_b241` | 11 | 45,056 | 2,288 | 6,848 | +1 frame, +0 B single, +96 B live | Measured |
| `as2d_spl_rollover_127_prefunded_512b` | 11 | 45,056 | 2,288 | 6,848 | +1 frame, +0 B single, +96 B live | Measured |
| `as2c_sol_checkpoint` | 8 | 32,768 | 1,824 | 7,200 | 0 frames, 0 B | Measured |
| `as2c_spl_checkpoint` | 8 | 32,768 | 1,824 | 7,200 | 0 frames, 0 B | Measured |

## 6. Deployment notes

No network commands or deployments were executed. When promoting this Pool build to devnet or Edgenet, the exact in-place upgrade sequence is:

1. **Extend `ProgramData` first.** The Pool binary grows by `13,256` bytes (`313,712` B to `326,968` B). Extend the deployed Pool program account by at least `13,256` bytes (for example `solana program extend <POOL_PROGRAM_ID> 16384` to leave headroom for minor future patches; `13,256` B is the exact minimum) using a funded payer.
2. **Upgrade the Pool program in place.** Stage `aspis_pool.so` (`632b264221ac2e3235c9109afdd647f6ee40faff412e9a66b6c89fd4805e7d66`) into a buffer and execute `BPFLoaderUpgradeable::Upgrade` (`solana program deploy --program-id <POOL_PROGRAM_ID> ...`, or the multisig upgrade proposal for Edgenet/mainnet). Verifier (`6c2b434b`), Registry (`0ff3ed91`), and Upload (`cd59a36c`) are unchanged and do not need redeployment.
3. **Optionally configure deposit limits (`AS2L`).** Existing pools continue accepting checkpoints (`AS2C`) and spends (`ASQ2`) immediately with no `AS2L` transaction and no limits account on chain; updated deposit clients can also deposit unrestricted while the limits PDA remains unset (System-owned, empty). To activate a single-deposit cap, total vault cap, or deposit pause on any pool, the upgrade authority (either directly or via multisig CPI `invoke_signed`) submits `AS2L` with accounts `[master, limits_pda, authority, programdata, system_program]`.

**What breaks for un-updated clients:** only `AS2D` (deposits). An old client that omits the trailing `["aspis-deposit-limits", master]` PDA account on `AS2D` fails immediately with `NotEnoughAccountKeys` (`matrix_upgrade_{241,254}`: `SOL_old_list_rejected`, `SPL_old_list_rejected`). Pool initialisation (`AS2I`), checkpoints (`AS2C`), private transfers (`ASQ2`), and withdrawals (`ASQ2`) keep identical instruction layouts and account lists and continue working without client changes.

**Two-line switch to crates.io `solmath-fields` once published:** the vendored `crates/solmath-fields` copy passes [check_solmath_vendor.py](swapgates/check_solmath_vendor.py) (`24` files, tree SHA-256 `0a8d0e43540af1b9d7eb4d3e9590a3d49283f117e7e72eedb6436a52991c4de4`; `11`-file published subset `c91f0f3778f46e8f1a5d474e164e30aee59bd11062d73231821001b8061f054b`). The two frozen arithmetic source files match the pinned hashes in [solmath-fields-vendor.sha256](swapgates/solmath-fields-vendor.sha256):

- `crates/solmath-fields/src/m31.rs`: `c47032a7b69d8a4dda46b620cf69cadd01efa88bcbcead0c99f53cf2f127103a`
- `crates/solmath-fields/src/poseidon2.rs`: `61246a62dda1e6c848da8f509cd9c0377621aab91c9939818acbac89aa09a9c4`

Once `solmath-fields 0.1.0` is published on crates.io with the identical 11-file tarball, running [switch_to_crates_io.py](swapgates/switch_to_crates_io.py) makes two changes: (1) replacing `solmath-fields = { path = "../../crates/solmath-fields" }` with `solmath-fields = "=0.1.0"` in `programs/aspis-pool/Cargo.toml`, and (2) replacing the path `[[package]]` block in `Cargo.lock` with the crates.io registry `source` and published `checksum`. Because the candidate build script pins `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1`, switching from the vendored path dependency to crates.io leaves `aspis_pool.so` (`632b2642`) byte-identical (established in [SWAPGATES.md](SWAPGATES.md)).

## 7. Run ledger and remaining release obligations

Every build, test, runtime gate, and focused Lean compile is recorded in [runs.tsv](pin10pool/receipts/runs.tsv) and [lean_focused.tsv](pin10pool/receipts/lean_focused.tsv). Three failed invocation attempts during gate setup (one `cuceil9` run missing the 5th `trace_root` argument and two `build_stack_trace` runs missing the harness `r1p-check` audit feature list) are retained in `runs.tsv` alongside their passing replacements; every final gate exited `0` with `0` swaps and peak RSS `3,176,764` KiB (`3.03` GiB, on `f10.Writes`). All scratch build directories on `BUILD_HOST` were deleted after copying receipts.

Open release obligations remaining at the release point:

1. Execute one release-point Pool-cone Lean replay via [replay_pool_cone.py](pin10pool/replay_pool_cone.py) (`307` modules + [AuditPin10Pool.lean](pin10pool/AuditPin10Pool.lean)) against a completed V2-PIN-9 replay cache.
2. Update deposit clients to append the read-only `["aspis-deposit-limits", master]` PDA account on `AS2D`.
3. Optionally run [switch_to_crates_io.py](swapgates/switch_to_crates_io.py) once `solmath-fields 0.1.0` is published on crates.io, and execute the devnet and Edgenet extend-and-upgrade sequence above.
