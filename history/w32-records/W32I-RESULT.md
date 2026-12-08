Default environment: 588 compiled (582 default chain + 6 Part 4 platform-free) / 0 failed (0 swap, sealed); Quick environment: closure 5,994 (5,989 base + 5 Part 4), 2,055 compiled from source (2,051 base + 4 Part 4) / 3,939 reused emission-independent (3 pv-w32d + 3,936 replay-pin3) / 0 failed (0 swap, sealed); Modules restated: 3 quick-only (CompilerRowClient28d, CompilerRowClient28e, CompilerRowBindEntry32b) + 2 platform-weakened (R2LGuardsRows, R2LGuards2Rows); Quick headline depending on default-only fact: NO (0/11); Wrapper real-target wasm32-unknown-unknown verdict: IDENTICAL MODULO SOURCE COMMENTS (Funs.lean raw byte-identical; 7 Source: comment lines from -Z build-std in Types/Templates; 0 code diffs).

# gm-w32i Result — Joined 32-Bit Default & Single-Version Quick Environments + Platform-Free Headlines

## 1. Exact Path Files & Environment-Check Outputs

### Default Path File (`evidence/r2l-pin3-20261202/w32/pv_w32i_default_paths.txt`)
```text
project-offloads/pv-w32i-default-pin3-20261206/objects
project-offloads/pv-w32d-pin3-20261206/objects
project-offloads/replay-pin3-20261202/objects
project-offloads/base-20261125/work2/aeneas-direct
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/Qq/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/aesop/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/batteries/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/plausible/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

### Default Environment Check (`w32i_env_check.py --mode default`)
```text
MODE=default OWN_OBJECTS=588 TRANSITIVE_TOTAL=5985
  ROOT project-offloads/pv-w32d-pin3-20261206/objects: 1418
  ROOT project-offloads/pv-w32i-default-pin3-20261206/objects: 588
  ROOT project-offloads/replay-pin3-20261202/objects: 3979
STALE_CROSS_ROOT_EDGES=0
PROVER_ASPIS_FUNS_OK=True root=project-offloads/replay-pin3-20261202/objects sha=8736cb0c779b
OWN_OVERLAPS_LOWER=0
VERDICT=SINGLE_ENVIRONMENT_OK
```

### Quick Path File (`evidence/r2l-pin3-20261202/w32/pv_w32i_quick_paths.txt`)
```text
project-offloads/pv-w32i-quick-pin3-20261206/objects
project-offloads/pv-w32d-pin3-20261206/objects
project-offloads/replay-pin3-20261202/objects
project-offloads/base-20261125/work2/aeneas-direct
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/Qq/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/aesop/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/batteries/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/plausible/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

### Quick Environment Check (`w32i_env_check.py --mode quick`)
```text
MODE=quick OWN_OBJECTS=2055 TRANSITIVE_TOTAL=5994
  ROOT project-offloads/pv-w32d-pin3-20261206/objects: 3
  ROOT project-offloads/pv-w32i-quick-pin3-20261206/objects: 2055
  ROOT project-offloads/replay-pin3-20261202/objects: 3936
STALE_CROSS_ROOT_EDGES=0
PROVER_ASPIS_ALL_IN_OWN_ROOT=True
  ProverAspis.TypesExternal: root=project-offloads/pv-w32i-quick-pin3-20261206/objects sha=4e2ab385f713
  ProverAspis.Types: root=project-offloads/pv-w32i-quick-pin3-20261206/objects sha=72e754a02560
  ProverAspis.FunsExternal: root=project-offloads/pv-w32i-quick-pin3-20261206/objects sha=37751c4c10a7
  ProverAspis.Funs: root=project-offloads/pv-w32i-quick-pin3-20261206/objects sha=7d0bf309c3b5
STALE_PROVER_CONE_OBJECTS=0
REUSED_NON_EMISSION_INDEPENDENT=0
VERDICT=SINGLE_ENVIRONMENT_QUICK_OK
```

## 2. Build Receipts, Sealed Roots & Deliverables

Runner revision 7 (`11a6a063781d`), format `pin3`, `leanprover/lean4:v4.36.0-rc2`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `lean -M7000`, foreground scoped via `streamb-slots/turn.sh` on `BUILD_USER@BUILD_HOST`, frozen Rust pin `141b8f6681f`.

| Root / Job | Objects Sealed | Total Wall | Max Wall | Peak RSS | Swap | Axiom Audits |
|---|---:|---:|---|---:|---:|---|
| `project-offloads/pv-w32i-default-pin3-20261206/objects` (`W32I-DEFAULT-LEDGER.tsv`) | 588 (582 chain + 6 Part 4) | 2,363.25s (39.4m) | 66.88s (`R2LGlueStages567`) | 6,637,412 KiB (`R2LRepairJoinBranches`) | 0 | 13/13 chain + 11/11 Part 4 `ok=True` |
| `project-offloads/pv-w32i-quick-pin3-20261206/objects` (`W32I-QUICK-LEDGER.tsv`) | 2,055 (2,051 quick+wrap + 4 Part 4) | 5,581.09s (93.0m) | 88.83s (`ProverAspis.Funs`) | 6,661,804 KiB (`R2LRepairJoinBranches`) | 0 | 18/18 quick+wrap + 11/11 Part 4 `ok=True` |
| `project-offloads/codex-pv-w32i-wrap-20261206` (`emit_wasm32.sh`) | `WrapAspis` wasm32 emission | 303.46s (5:03.46) | 301.58s (`charon`) / 1.69s (`aeneas`) | 931,388 KiB | 0 | `LLBC_HAS_ERRORS=False`, `Cargo.lock` unchanged |

- Release design TSVs delivered under `evidence/r2l-pin3-20261202/w32/`:
  - `SELECTION-QUICK.tsv` (28 rows: 4 `ProverAspis.*` `client-quick` overrides, 3 quick-restated `CompilerRow*` overrides, 21 quick-only modules `FixQuick*`/`PvFinal*`/`WrapAspis.*`/`FixWrap*`/`W32iQuick*`; exact `SELECTION.tsv` columns `module`, `rule`, `source_path`, `commit`, `sha256`, `from`, `tip_path`).
  - `HEADLINES.tsv` (46 rows: `module`, `theorem`, `environment`, covering all 22 Part 4 platform-free headlines and all 24 underlying default/quick headlines).
- No prebuilt objects from `pv-w32c-pin3-20261206-r2`, `pv-rebase-pin3-20261206`, `pin3-fold-quick-20261202-b`, `pin-20261202-v2/packages/client-quick/out`, or `client-quick-look{1,2}-20261203` appear on any path.
- **Closure check (`closure-check.py b5d968ee141` on `W32iQuickPvFinal.lean`, `W32iQuickFixQuick.lean`, `W32iQuickFixWrap.lean`, `W32iDefaultR2LFinal.lean`, `W32iDefaultFixStore.lean`)**:
```text
commit b5d968ee141: roots 5, closure modules found 5947
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 335
```
  (Repo-wide historical copies + the 3 quick-only `quick-restated/` overrides are excluded from manifest `search`; `lane_run.py closure` confirmed `ambiguous: 0`, `missing: 0` on every default and quick manifest.)

## 3. Part 1 & Part 2 Findings, Restatements (Old vs New Text) & Independent Emission Cross-Check

### 3.1 Part 1 Platform-Weakening Repairs (2 files, default & quick)
When compiling the 582 default chain modules against `pv-w32d-pin3-20261206/objects` (where `I1.PlatformWord64` unfolds to `PlatformWord`), exactly two record fields still asserted `numBits = 64`:

1. `evidence/r2l-pin3-20261202/lean/R2LGuardsRows.lean:30` (`GuardLibraryRowsSpec.platform`):
   - **Old**: `platform : numBits = 64` (model line 286: `platform := rfl`)
   - **New**: `platform : numBits = 32 ∨ numBits = 64` (model line 286: `platform := Or.inr rfl`)
2. `evidence/r2l-pin3-20261202/lean/R2LGuards2Rows.lean:49` (`GuardLibraryRows2Spec.platform`):
   - **Old**: `platform : numBits = 64` (model line 129: `platform := rfl`)
   - **New**: `platform : numBits = 32 ∨ numBits = 64` (model line 129: `platform := Or.inr rfl`)

### 3.2 Part 2 Full Closure & Single-Version Quick Build Breakdown
- Base quick+wrapper roots (`PvFinalTheorem`, `PvFinalSat`, `FixQuickCheckBridge`, `FixQuickTheorem`, `FixQuickPublication`, `WrapAspis.Funs`, `FixWrapDigestParamBase`, `FixWrapDigestParamA`, `FixWrapDigestParamB`, `FixWrapEquiv`, `FixWrapTheorem`):
  - **Total closure**: `5,989` modules (`5,994` with the 4 Part 4 quick modules + `R2LInhab3Rows`-side closure).
  - **Compiled FROM SOURCE (`2,051` base / `2,055` with Part 4)**:
    - `ProverAspis` (`client-quick` sources at `7b98d2a72199`): `4` (`TypesExternal`, `Types`, `FunsExternal`, `Funs`).
    - Published `SELECTION.tsv` `ProverAspis`-cone: `1,454` (`1,415` from `W32-SOURCES.tsv` [89 32-bit repaired, 1,326 identical], `37` branch-identical published modules, `2` fetched from `origin/main` with verified `SELECTION.tsv` sha256 [`R2LCompilePrivate` `25b01ea8...`, `R2LCompileWithdrawal` `562d93fd...`]; of these, `3` are restated under `w32/quick-restated/`).
    - Above-`SELECTION.tsv` `ProverAspis`-cone (chain + `FixQuick*` + `PvFinal*` + `WrapAspis.*` + `FixWrap*`): `579`.
    - Above-`SELECTION.tsv` emission-independent chain modules compiled into quick root so quick never depends on default: `14` (`R2LPAllArith`, `FixChainArith`, `FixKeysArith`, `PvFinalArith`, `R2LAsm2CampaignGen`, `AspisCompleteV2GuardSZ`, `AspisCompleteV2GuardExtra`, `R2LModelPrelude`, `R2LModelPreludeAccepted`, `R2LModelSemantic`, `R2LModelSumcheck`, `R2LModelOpening`, `QuickPin3TableArith`, `FixChainPost`).
    - Part 4 platform-free quick modules: `4` (`W32iStdRowsNoPlatform`, `W32iQuickPvFinal`, `W32iQuickFixQuick`, `W32iQuickFixWrap`).
  - **Reused emission-independent (`3,938` base / `3,939` with Part 4)**: `3` from `pv-w32d-pin3-20261206/objects` (`PlatformWord`, `GuardPortScalars`, `SourcePortScalars`) + `3,936` from `replay-pin3-20261202/objects` (provably 0 transitive imports of `ProverAspis.*`).

### 3.3 Exact Emission Diff (`client-default` vs `client-quick` `ProverAspis`, `7b98d2a72199`)
Unified diff across all 4 files of `ProverAspis`:
- `ProverAspis.TypesExternal`: **0 diffs** (`a92a39d8...`).
- `ProverAspis.FunsExternal`: **0 diffs** (`549dc21e...`).
- `ProverAspis.Types`: **1 declaration added** in `client-quick`, **0 removed**, **0 changed** (`prover.CoreCheck` is IDENTICAL in both emissions!):
  1. **Added**: `prover.NonDegenerateCheck := Unit` (`Types.lean:2912`).
- `ProverAspis.Funs`: **2 declarations added** in `client-quick`, **0 removed**, **1 declaration changed**:
  2. **Added**: `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted` (`Funs.lean:68032`).
  3. **Added**: `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck` (`Funs.lean:68055`).
  4. **Changed**: `RealR1_client.publication.prove_for_publication` (`Funs.lean:77943` / `77976`): replaces `prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck` with `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck`. (Its 4 internal callers inside `Funs.lean` — `publish_with_ledger`, `prove_for_publication_durable`, `prove_for_publication_in`, `prove_for_publication_os`, plus `publication_binding.prove_payment_for_publication_os` — have byte-identical source bodies and inherit the change by calling `prove_for_publication`.)

### 3.4 Modules Failing Against `client-quick` & Quick-Only Restatements (3 files)
Only **3 modules** out of the 2,051-module quick build fail against `client-quick` (`CompilerRowClient28d`, `CompilerRowClient28e`, `CompilerRowBindEntry32b`), all for the same reason: they unfold `RealR1_client.publication.prove_for_publication` (or its callers) and state `AttemptRan28 ... prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck ...`, which fails because `prove_for_publication` in `client-quick` passes `NonDegenerateCheck` instead of `CoreCheck`.
They are restated under `evidence/r2l-pin3-20261202/w32/quick-restated/` (matching `dd14aebca0a63`, keeping `pv-w32d` untouched and compiling `CompilerRowClient28f`/`28g` unchanged):

1. `CompilerRowClient28d` (`publication_ok28`, line 60):
   - **Old**: `AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32 prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck stI pub compiled transport.Variant.S2 ()`
   - **New**: `AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32 prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck stI pub compiled transport.Variant.S2 ()`
2. `CompilerRowClient28e` (`publish_ok28` L22, `durable_ok28` L45, `in_ok28` L66, `os_ok28` L87):
   - **Old**: `AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32 prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck ...`
   - **New**: `AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32 prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck ...`
3. `CompilerRowBindEntry32b` (`bind_entry32`, line 45):
   - **Old**: `AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32 prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck ...`
   - **New**: `AttemptRan28 prover.HostSha256.Insts.Aspis_coreDigestDigest32 prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck ...`

### 3.5 Independent Lean Kernel Constant-Cone Cross-Check (`W32iQuickConstCheck.lean`)
Executed via `lane_run.py` against sealed `pv-w32i-quick-pin3-20261206/objects` (`exit=0`, `wall=4.66s`, `rss=5,627,672 KiB`, `swap=0`). Across **ALL 11 quick headlines**:
- **Default-only facts / `CoreCheck` / `prove_for_publication` (default)**: **0 / 11** headlines reference `prover.CoreCheck` or `CoreCheck.Insts...`!
- **Restated theorems (`publication_ok28`, `publish_ok28`, `durable_ok28`, `in_ok28`, `os_ok28`, `bind_entry32`)**: **0 / 11** headlines depend on ANY restated theorem! (Every headline uses ONLY `I3.Payment32`, `I3.publicOf32`, `I3.CompileReturn32` from `CompilerRowBindEntry32b`, none of which depend on `CoreCheck`, `NonDegenerateCheck`, or `prove_for_publication`.)
- **Direct platform reference in theorem statement (`System.Platform.numBits` / `I1.PlatformWord64` / `PlatformWord`)**: **`false` on 11 / 11**.

| Quick Headline | Total Kernel Consts | Differing `ProverAspis` Decls in Kernel Cone | Restated-Module Decls Used |
|---|---:|---|---|
| `privacy_rust_page_final` | 19,268 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...{,accepted}` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_rust_page_final_nonceLedger` | 19,417 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...{,accepted}` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_rust_page_final_inMemoryStore` | 19,234 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...{,accepted}` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_two_exhibited_payments_final_inMemoryStore` | 19,256 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...{,accepted}` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_two_exhibited_payments_final_nonceLedger_simFs` | 19,470 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...{,accepted}` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_many_payments_emitted_client_quick` | 18,440 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...{,accepted}` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_two_exhibited_payments_emitted_client_quick` | 18,465 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...{,accepted}` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_many_payments_emitted_client_quick_with_postprocess` | 19,173 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...{,accepted}` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_browser_page_final` | 19,402 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...accepted` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_browser_page_final_inMemoryStore` | 19,368 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...accepted` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |
| `privacy_two_exhibited_payments_browser_page_inMemoryStore` | 19,394 | `NonDegenerateCheck`, `NonDegenerateCheck.Insts...accepted` | `Payment32`, `publicOf32`, `CompileReturn32` (0 restated thms) |

## 4. Part 3 — Browser Wrapper (`WrapAspis`) & Real-Target `wasm32-unknown-unknown` Emission

1. **Replacement by `emit.sh` output**: Verified the 4 committed files under `evidence/wrap-emission-20261206/WrapAspis/` differed from `emit.sh`'s output in exactly **45 `Source:` doc-comment lines** (`Funs.lean`: 5, `Types.lean`: 17, `FunsExternal_Template.lean`: 12, `TypesExternal_Template.lean`: 11; **0 non-`Source:` diffs**), and replaced them with the `emit.sh` output (`Funs.lean` `ac858463eb3f...`, `Types.lean` `dfe597261de4...`, `FunsExternal_Template.lean` `cd2fd9b520db...`, `TypesExternal_Template.lean` `3f0770af3b10...`).
2. **Compiled in Part 2 single-version quick environment**: All 4 `WrapAspis.*` + 5 `FixWrap*` modules compiled cleanly into `pv-w32i-quick-pin3-20261206/objects` (`exit=0`, `swap=0`); all 12 `FixWrap` declarations passed axiom audit (`ok=True`, standard 3 kernel axioms + allowlisted atomic/entropy/zeroize/stdlib constants).
3. **Real-target `wasm32-unknown-unknown` emission (`evidence/wrap-emission-20261206/recipe/emit_wasm32.sh`)**:
   - Command delta vs `emit.sh` (following `W32T-RESULT.md`): appended `--target wasm32-unknown-unknown -Z build-std=std,panic_unwind`, set `RUSTFLAGS` with `--cfg getrandom_backend="wasm_js" -C panic=unwind` (matching `crates/aspis-wallet/Cargo.toml`'s `[target.'cfg(target_arch = "wasm32")'.dependencies]`), and removed the synthetic `--rustc-arg=--cfg=target_arch="wasm32"` and `-Aexplicit_builtin_cfgs_in_flags`.
   - LLBC `target_information`: `key="wasm32-unknown-unknown"`, `arch="Wasm32"`, `families=["wasm"]`, `binary_format="Wasm"`, `target_pointer_size=4`, `is_little_endian=true`, `Usize` align `4`, `Isize` align `4`, `has_errors=false`, `LLBC_SHA256=5b7e0a38854a...`, `Cargo.lock` unchanged.
   - Receipts (`BUILD_USER@BUILD_HOST`, `6G/8G`, `swap=0`): overall `exit=0`, wall `5:03.46`, peak RSS `931,388 KiB`, swap `0` (`charon`: `5:01.58`, `931,388 KiB`; `aeneas`: `0:01.69`, `145,376 KiB`).
   - Diff vs `emit.sh` output:
     - `Funs.lean`: **0 diffs** (raw SHA-256 identical: `ac858463eb3fa594dd3a8e7f864d086b89c98dd3a57f70aea2775653659863cd`).
     - `Types.lean`: **1 `Source:` doc-comment line** (`/rustc/library/core/src/sync/atomic.rs` vs `<HOME>/.rustup/.../library/core/src/sync/atomic.rs` from `-Z build-std`), **0 code diffs**.
     - `FunsExternal_Template.lean`: **4 `Source:` doc-comment lines** (`core/src/sync/atomic.rs`), **0 code diffs**.
     - `TypesExternal_Template.lean`: **2 `Source:` doc-comment lines** (`core/src/sync/atomic.rs`), **0 code diffs**.
   - **Verdict**: **100% identical modulo `Source:` doc-comment paths (0 semantic/code/type/function diffs).**

## 5. Part 4 — Platform-Free Headlines (Full Statements & Axiom Audits)

All 22 platform-free headlines (11 quick + 11 default) discharge the platform word-size argument unconditionally via `platformWord_holds : PlatformWord := System.Platform.numBits_eq` (and replace `StdRows3` with `PTOP.R2L.W32i.StdRowsNoPlatform`, which omits the `platform` field). None of the 22 statements contain any hypothesis about `System.Platform.numBits`.

- **Axiom audits**:
  - `AXIOMS_w32i_default_part4.json` (in `pv-w32i-default-pin3-20261206`): **11 / 11 `ok=True`**, 0 `sorryAx`, 0 `native_decide`, 0 disallowed (only `propext`, `Classical.choice`, `Quot.sound` + pre-existing allowlisted translated-library constants).
  - `AXIOMS_w32i_quick_part4.json` (in `pv-w32i-quick-pin3-20261206`): **11 / 11 `ok=True`**, 0 `sorryAx`, 0 `native_decide`, 0 disallowed (only `propext`, `Classical.choice`, `Quot.sound` + pre-existing allowlisted translated-library/atomic constants).
  - Underlying chain audits: `AXIOMS_w32i_default_chain.json` (**13 / 13 `ok=True`**), `AXIOMS_w32i_quick_chain.json` (**18 / 18 `ok=True`**).
- **Hypothesis accounting**: Remaining hypotheses are solely the explicit Rust stdlib/zeroize behavioral rows (witnessed by real Lean models in `R2LInhab3Rows.rows3_model` and `R2LGuards2Rows.guardLibraryRows2_model`), finite host allocation success flags (`NativeAllocationSuccess` / `Stage4AllocSuccess`), general wallet nonce store contract (`WalletStoreContract`, instantiated by `NonceLedger` and `inMemoryPairKeyStore`), per-payment compilation & uniform OS RNG hypotheses (jointly exhibited by the two-exhibited-payments theorems), and campaign query bounds. Zero platform word-size hypotheses remain.

### 5.1 Platform-Free Stdlib Bundle (`evidence/r2l-pin3-20261202/w32/part4/W32iStdRowsNoPlatform.lean`)
```lean
/-- The 8 Rust stdlib behavioral rows of `StdRows3`, with the `platform` field removed. -/
structure StdRowsNoPlatform : Prop where
  optEqU32 : ∀ a b : Option U32,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 a b
      = ok (decide (a = b))
  rangeIncl : ∀ lo hi x : Usize,
    (do let range ← core.ops.range.RangeInclusive.new lo hi
        core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
          core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize range x)
      = ok (decide (lo ≤ x ∧ x ≤ hi))
  iterAll : ∀ {T F : Type} (inst : core.ops.function.FnMut F T Bool) (s : Slice T) (f : F),
    (∀ x ∈ s.val, inst.call_mut f x = ok (true, f)) →
    ∃ it_out,
      @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all T F inst ⟨s, 0⟩ f
        = ok (true, it_out)
  iterAny : ∀ {T F : Type} (inst : core.ops.function.FnMut F T Bool) (s : Slice T) (f : F),
    (∀ x ∈ s.val, inst.call_mut f x = ok (false, f)) →
    ∃ it_out,
      @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any T F inst ⟨s, 0⟩ f
        = ok (false, it_out)
  rangeUsize : ∀ (r : core.ops.range.Range Usize) (x : Usize),
    core.ops.range.Range.contains core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize r x
      = ok (decide (r.start.val ≤ x.val ∧ x.val < r.«end».val))
  optBranch : ∀ {T : Type} (x : T),
    @core.option.Option.Insts.CoreOpsTry_traitTry.branch T (some x)
      = ok (core.ops.control_flow.ControlFlow.Continue x)
  arrayMap : ∀ {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F) (f : T → U),
    (∀ a, inst.call_mut state a = ok (f a, state)) →
    ∃ output : Array U n,
      @core.array.Array.map T F U n inst input state = ok output ∧
      ∀ i : Nat, i < n.val → output[i]! = f (input[i]!)
  chunks16 : ∀ s : Slice M31, s.val.length = 16 →
    ∃ (it0 : core.slice.iter.Chunks M31) (c0 : Slice M31)
      (it1 : core.slice.iter.Chunks M31) (c1 : Slice M31)
      (it2 it3 : core.slice.iter.Chunks M31),
      core.slice.Slice.chunks s 8#usize = ok it0 ∧
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it0
        = ok (some c0, it1) ∧ c0.val = s.val.take 8 ∧
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it1
        = ok (some c1, it2) ∧ c1.val = s.val.drop 8 ∧
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it2
        = ok (none, it3)
```

### 5.2 Quick Environment Platform-Free Headlines (11 theorems, `pv-w32i-quick-pin3-20261206`)

#### `PTOP.R2L.W32i.privacy_rust_page_final` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickPvFinal.lean`)
```lean
theorem privacy_rust_page_final
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S : Type)
    (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State)
    (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (hseen0 : (seen s0).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun k : Fin 8 => A k.val)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
        let f := pubPostFn platformWord_holds U' fallback
        let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
        let effLive : Nat → Bool := fun i => callLive i && ioOk
        let C_live := skipDeadCalls effLive C 0
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
            s0 stStore avail failure true platformWord_holds env C' d)))
          (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
            (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d)))))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_rust_page_final_nonceLedger` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickPvFinal.lean`)
```lean
theorem privacy_rust_page_final_nonceLedger
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    {FS File Err Kind : Type}
    (fs : NonceLedgerFs FS File Err Kind)
    (fsNames : FS → Finset Name69)
    (fsSeen : FS → Finset State)
    (ioOk : Bool)
    (hE2 : LedgerE2Clauses fs fsNames fsSeen ioOk)
    (l0 : NonceLedger FS File Err Kind)
    (hl0 : (fsSeen l0.fs).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun k : Fin 8 => A k.val)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
        let f := pubPostFn platformWord_holds U' fallback
        let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
        let effLive : Nat → Bool := fun i => callLive i && ioOk
        let C_live := skipDeadCalls effLive C 0
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel l0
            (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fs)
            avail failure true platformWord_holds env C' d)))
          (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
            (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d)))))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_rust_page_final_inMemoryStore` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickPvFinal.lean`)
```lean
theorem privacy_rust_page_final_inMemoryStore
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (s0 : Store)
    (hs0 : s0.length ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
        let f := pubPostFn platformWord_holds U' fallback
        let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
            s0 inMemoryPairKeyStore (fun _ k => A k.val) failure true platformWord_holds env C' d)))
          (L_ideal.mass (fun d => test (postPExecutionObs RPq env pubOf f .simulated () C' d))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_final_inMemoryStore` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickPvFinal.lean`)
```lean
theorem privacy_two_exhibited_payments_final_inMemoryStore
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (s0 : Store)
    (hs0 : s0.length ≤ 2^80)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents (stdRows3_mapRow_w32i std.toStdRows3) std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
        let f := pubPostFn std.toStdRows3.platformW U' fallback
        let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
            s0 inMemoryPairKeyStore (fun _ _ _ => true) failure true std.toStdRows3.platformW env C' d)))
          (L_ideal.mass (fun d => test (postPExecutionObs RPq env pubOf f .simulated () C' d))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_final_nonceLedger_simFs` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickPvFinal.lean`)
```lean
theorem privacy_two_exhibited_payments_final_nonceLedger_simFs
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hresName : ∀ n : Array U8 32#usize, ∃ fn, reservation_name n = ok fn)
    (hresInj : ∀ n1 n2 : State, ∀ fn,
    reservation_name (PTOP.R2L.sourceState n1) = ok fn →
    reservation_name (PTOP.R2L.sourceState n2) = ok fn → n1 = n2)
    (ioOk : Bool)
    (l0 : NonceLedger SimFsState Unit SimFsErr SimFsErr)
    (hl0 : (Finset.univ.filter fun n : State => ∃ fn ∈ l0.fs, reservation_name (PTOP.R2L.sourceState n) = ok fn).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun _ _ => true)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents (stdRows3_mapRow_w32i std.toStdRows3) std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
        let f := pubPostFn std.toStdRows3.platformW U' fallback
        let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
        let effLive : Nat → Bool := fun i => callLive i && ioOk
        let C_live := skipDeadCalls effLive C 0
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel l0
            (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore (simLedgerFs ioOk))
            avail failure true std.toStdRows3.platformW env C' d)))
          (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
            (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d)))))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_many_payments_emitted_client_quick` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickFixQuick.lean`)
```lean
theorem privacy_many_payments_emitted_client_quick
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
    match reserve digest nonce store with
    | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
    | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          mu nu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
          walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedClientQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d)))
          (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_emitted_client_quick` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickFixQuick.lean`)
```lean
theorem privacy_two_exhibited_payments_emitted_client_quick
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (st0 ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents (stdRows3_mapRow_w32i std.toStdRows3) std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          allSlotsSatRows_walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedClientQuickCampaignObs U' fallback entry rel st0 modelNonceStore
            (fun _ _ => true) failure env C d)))
          (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_many_payments_emitted_client_quick_with_postprocess` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickFixQuick.lean`)
```lean
theorem privacy_many_payments_emitted_client_quick_with_postprocess
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
    match reserve digest nonce store with
    | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
    | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test :
    (Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit)) ×
    (Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit)) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          mu nu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
          walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (postProcessCampaignObs U' fallback
            (emittedClientQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d))))
          (L.mass (fun d => test (postProcessCampaignObs U' fallback
            (pobservation (pexecution RPq env .simulated () C d))))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_browser_page_final` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickFixWrap.lean`)
```lean
theorem privacy_browser_page_final
    {P : Type}
    (sink : WrapAspis.spend.browser_prover.ProgressSink P)
    (cp : core.marker.Copy P)
    (notify : P)
    (hAtom : AtomicCounterRow)
    (hSink : ProgressSinkRow sink notify)
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S : Type)
    (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State)
    (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (hseen0 : (seen s0).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun k : Fin 8 => A k.val)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
        let f := pubPostFn platformWord_holds U' fallback
        let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
        let effLive : Nat → Bool := fun i => callLive i && ioOk
        let C_live := skipDeadCalls effLive C 0
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedBrowserPageCampaignObs sink cp notify U' fallback entry rel
            s0 stStore avail failure true platformWord_holds env C' d)))
          (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
            (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d)))))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_browser_page_final_inMemoryStore` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickFixWrap.lean`)
```lean
theorem privacy_browser_page_final_inMemoryStore
    {P : Type}
    (sink : WrapAspis.spend.browser_prover.ProgressSink P)
    (cp : core.marker.Copy P)
    (notify : P)
    (hAtom : AtomicCounterRow)
    (hSink : ProgressSinkRow sink notify)
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (s0 : Store)
    (hs0 : s0.length ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
        let f := pubPostFn platformWord_holds U' fallback
        let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedBrowserPageCampaignObs sink cp notify U' fallback entry rel
            s0 inMemoryPairKeyStore (fun _ k => A k.val) failure true platformWord_holds env C' d)))
          (L_ideal.mass (fun d => test (postPExecutionObs RPq env pubOf f .simulated () C' d))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_browser_page_inMemoryStore` (`evidence/r2l-pin3-20261202/w32/part4/W32iQuickFixWrap.lean`)
```lean
theorem privacy_two_exhibited_payments_browser_page_inMemoryStore
    {P : Type}
    (sink : WrapAspis.spend.browser_prover.ProgressSink P)
    (cp : core.marker.Copy P)
    (notify : P)
    (hAtom : AtomicCounterRow)
    (hSink : ProgressSinkRow sink notify)
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (s0 : Store)
    (hs0 : s0.length ≤ 2^80)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents
          (by intro input output hout; have hself := PTOP.R2L.Inhab2.digest_eq_ok_self std.toStdRows3.amap input
              have heq : output = input := Aeneas.Std.Result.ok_injective (hout.symm.trans hself); rw [heq])
          std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
        let f := pubPostFn std.toStdRows3.platformW U' fallback
        let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedBrowserPageCampaignObs sink cp notify U' fallback entry rel
            s0 inMemoryPairKeyStore (fun _ _ _ => true) failure true std.toStdRows3.platformW env C' d)))
          (L_ideal.mass (fun d => test (postPExecutionObs RPq env pubOf f .simulated () C' d))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

### 5.3 Default Environment Platform-Free Headlines (11 theorems, `pv-w32i-default-pin3-20261206`)

#### `PTOP.R2L.W32i.privacy_many_payments_emitted_rust` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultR2LFinal.lean`)
```lean
theorem privacy_many_payments_emitted_rust
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
    match reserve digest nonce store with
    | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
    | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          mu nu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
          walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d)))
          (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_emitted_rust` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultR2LFinal.lean`)
```lean
theorem privacy_two_exhibited_payments_emitted_rust
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (st0 ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents (stdRows3_mapRow_w32i std.toStdRows3) std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          allSlotsSatRows_walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 modelNonceStore
            (fun _ _ => true) failure env C d)))
          (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_many_payments_emitted_rust_pack_verify` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultFixChain.lean`)
```lean
theorem privacy_many_payments_emitted_rust_pack_verify
    {PubOut : Type}
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
    match reserve digest nonce store with
    | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
    | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (f : AspisRR.Public → Wire → Program Bytes State (Reply PubOut))
    (hf : ∀ x w H, ManySpend.FiniteTree.queries H (f x w) ≤ packAndVerifyQueries)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire PubOut Bytes State Unit)
    (hclass : CBoundedPost C' q k n p)
    (testPost : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire PubOut Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          mu nu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
          walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
        let C := compilePost (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep f packAndVerifyQueries C' ()
        let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => testPost (postEmittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env f C' d)))
          (L.mass (fun d => testPost (postPExecutionObs RPq env (fun _ r => r.publicInput) f .simulated () C' d))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_emitted_rust_pack` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultFixChain.lean`)
```lean
theorem privacy_two_exhibited_payments_emitted_rust_pack
    {PubOut : Type}
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (st0 ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (f : AspisRR.Public → Wire → Program Bytes State (Reply PubOut))
    (hf : ∀ x w H, ManySpend.FiniteTree.queries H (f x w) ≤ packQueries)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire PubOut Bytes State Unit)
    (hclass : CBoundedPost C' q k n p)
    (testPost : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire PubOut Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents (stdRows3_mapRow_w32i std.toStdRows3) std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          allSlotsSatRows_walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let C := compilePost (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep f packQueries C' ()
        let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => testPost (postEmittedQuickCampaignObs U' fallback entry rel st0 modelNonceStore
            (fun _ _ => true) failure env f C' d)))
          (L.mass (fun d => testPost (postPExecutionObs RPq env (fun _ r => r.publicInput) f .simulated () C' d))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_many_payments_emitted_rust_closure` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultFixClosure.lean`)
```lean
theorem privacy_many_payments_emitted_rust_closure
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
    match reserve digest nonce store with
    | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
    | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          mu nu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
          walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d)))
          (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_emitted_rust_closure` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultFixClosure.lean`)
```lean
theorem privacy_two_exhibited_payments_emitted_rust_closure
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (st0 ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents (stdRows3_mapRow_w32i std.toStdRows3) std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          allSlotsSatRows_walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObs U' fallback entry rel st0 modelNonceStore
            (fun _ _ => true) failure env C d)))
          (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_many_payments_emitted_rust_upload_keys` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultFixKeys.lean`)
```lean
theorem privacy_many_payments_emitted_rust_upload_keys
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
    match reserve digest nonce store with
    | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
    | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletMu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck PTOP.Satisfier.walletNu hnu _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedQuickCampaignObsUpload U' fallback entry rel st0 stStore A failure env C d)))
          (L_ideal.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_emitted_rust_upload_keys` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultFixKeys.lean`)
```lean
theorem privacy_two_exhibited_payments_emitted_rust_upload_keys
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (st0 ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents (stdRows3_mapRow_w32i std.toStdRows3) std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.wallet_product 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let Dbig := randCarrier attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
        let L_ideal := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L_upload.mass (fun d => test (emittedQuickCampaignObsUpload U' fallback entry rel st0 modelNonceStore
            (fun _ _ => true) failure env C d)))
          (L_ideal.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_many_payments_emitted_rust_general_store` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultFixStore.lean`)
```lean
theorem privacy_many_payments_emitted_rust_general_store
    (U : List CompiledPayment)
    (c0 : CompiledPayment)
    (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (rangeRow : I2.StdRangeInclusiveContains)
    (mapId : I2.StdArrayMapIdentityM31)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt32 : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S : Type)
    (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State)
    (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (hseen0 : (seen s0).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun k : Fin 8 => A k.val)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (mu : PC50 → ℚ)
    (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds rangeRow contents
          mapId hopt32 andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
          mu nu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
          walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let effLive : Nat → Bool := fun i => callLive i && ioOk
        let C_live := skipDeadCalls effLive C 0
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObsStore U' fallback entry rel s0 stStore avail failure dupAbort env C d)))
          (L.mass (fun d => test (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d))))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_inMemoryPairKeyStore` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultFixStore.lean`)
```lean
theorem privacy_two_exhibited_payments_inMemoryPairKeyStore
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (s0 : Store)
    (hs0 : s0.length ≤ 2^80)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents (stdRows3_mapRow_w32i std.toStdRows3) std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          allSlotsSatRows_walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObsStore U' fallback entry rel s0
            inMemoryPairKeyStore (fun _ _ _ => true) failure true env C d)))
          (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```

#### `PTOP.R2L.W32i.privacy_two_exhibited_payments_nonceLedger_simFs` (`evidence/r2l-pin3-20261202/w32/part4/W32iDefaultFixStore.lean`)
```lean
theorem privacy_two_exhibited_payments_nonceLedger_simFs
    (std : PTOP.R2L.W32i.StdRowsNoPlatform)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents : I2.StdVecReserveContents)
    (reserve72 : I2.StdVecReserveRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (andT : I1.StdFeeAndThenTransfer22)
    (andW : I1.StdFeeAndThenWithdrawal22)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (has_slice : StdVecAsSliceRow)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (tfRow : StdTryFromVecQM31Row)
    (htry_arr : StdTryFromSliceArrayRow)
    (optEq : StdOptionEqQM31Total)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (hopt_as_ref : OptionAsRefCommitmentRow)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hresName : ∀ n : Array U8 32#usize, ∃ fn, reservation_name n = ok fn)
    (hresInj : ∀ n1 n2 : State, ∀ fn,
    reservation_name (sourceState n1) = ok fn →
    reservation_name (sourceState n2) = ok fn → n1 = n2)
    (ioOk : Bool)
    (l0 : NonceLedger SimFsState Unit SimFsErr SimFsErr)
    (hl0 : (Finset.univ.filter fun n : State => ∃ fn ∈ l0.fs, reservation_name (sourceState n) = ok fn).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (e1 e2 ownEffects : Compile.SourceEffects)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun _ _ => true)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (q k n p : Nat)
    (hn1 : 1 ≤ n)
    (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
    ((allSlotsSatRows std.toStdRows3 andT andW e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std.toStdRows3 andT andW e1 e2
        let c0 := allSlotsSatWithdrawal std.toStdRows3 andW e1
        let h0 := allSlotsSatRows_h0 std.toStdRows3 andT andW e1 e2
        let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
        let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
        let h0' : c0' ∈ U' := List.mem_map_of_mem h0
        let schedule := anyTable U'
        let fallback := anyFallback U' c0' h0'
        let entry := anyEntry U' c0' h0'
        let rows := compiledRows schedule
        let distinct := anyTable_distinct U'
        let serialize := payloadSerializer compactProofVecOfPublication
        let side := finite_compiled_schedule_side schedule fallback entry distinct
          std.toStdRows3.platformW std.toStdRows3.range contents (stdRows3_mapRow_w32i std.toStdRows3) std.toStdRows3.optEq andT andW htz
          (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_returned std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_weights_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
            (allSlotsSatRows_evaluation_total std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
          (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
            PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std.toStdRows3 andT andW e1 e2) _ (anyTable_mem U' i))
          allSlotsSatRows_walletKeys 0 (le_refl 0)
        let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
          (ownProtoOf_compiled_tableAgree schedule ownEffects)
        let effLive : Nat → Bool := fun i => callLive i && ioOk
        let C_live := skipDeadCalls effLive C 0
        let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
          (fun _ _ => true)
          realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
        let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
          ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
        let ownLaw := ManySpend.PublicSampler.tapeLaw
          (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
        let L := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
          env n p outside tailSeed C_live side rel ownLaw
        distributionDistance
          (L.mass (fun d => test (emittedQuickCampaignObsStore U' fallback entry rel l0
            (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore (simLedgerFs ioOk))
            avail failure true env C d)))
          (L.mass (fun d => test (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d))))) ≤
          ((q + k + n + p : Nat) : ℚ) / 2^100
```
