# ELFSIZE: compiler-setting-only reductions of the V2-PIN-5 program sizes

Status: measurement record, 23 December 2026. Nothing here changes the pin. `V2-PIN-5` remains the pin of record, and every ELF hash below other than the four baseline rows is a candidate that no pin, deployment or proof refers to. No Rust or Lean source file was edited. The missing obligations are listed in section 6.

Quantities are labelled **measured** (compiler, signed LiteSVM or `stat` output on `BUILD_HOST`) or **computed** (arithmetic on measured byte counts).

## 1. What was measured

The goal was to shrink the four `V2-PIN-5` SBF v3 programs (verifier `aspis_r1_cost_probe_program`, `aspis_pool`, `aspis_registry`, `aspis_upload`) by changing only Cargo profile settings, and to find what that costs in compute units (CU) in the single verification-plus-settlement transaction (limit `1,299,999`).

Baseline reproduction (**measured**). From a copy of the `V2-PIN-5` source tree with the same command as `DEVNET5.md` section 1 (`cargo-build-sbf 2.3.0 --tools-version v1.57 --arch v3 --offline -j 3 -- --locked`, features `aspis` for the verifier and `v7-pair-forest-one-tx-candidate,r1-split-checkpoint` for the Pool), all four ELFs reproduced the hashes of [pin5/pin5-elf.tsv](pin5/pin5-elf.tsv) bit for bit: `72256713...` (`1,761,064` B), `48502802...` (`505,272` B), `c0327271...` (`182,736` B), `aea11f3e...` (`22,152` B). The release profile at the pin is the Cargo default (`opt-level = 3`, `lto` off, `codegen-units` default); the workspace manifest only sets `overflow-checks` for two certificate crates that are not part of these programs.

Every build used a fresh `CARGO_TARGET_DIR` and ran in a `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`. The largest build peak was `696,672` KiB resident, the longest `102.9` s, with zero swap. Per-program wall time, peak RSS, size, hash and frame-diagnostic count are in [elfsize/builds.tsv](elfsize/builds.tsv).

CU runs used the unchanged pinned harness binaries `v2_pin5_lifecycle_matrix` (signed LiteSVM genesis lifecycle, SOL and SPL, withdrawal and transfer, fee `0` and `37`, strict `1,299,999`-CU limit, signature verification on, empty proof cache, so every proof was regenerated) and `v2_pin5_negative` (`188` cases: `167` negative, `21` positive), with the variant's Pool and verifier ELFs substituted. Registry and upload ELFs are not executed by either harness. Per-variant JSON and timing files are under [elfsize/evidence/res](elfsize/evidence/res); the driver scripts are in [elfsize/scripts](elfsize/scripts).

The baseline run reproduced the recorded LiteSVM peak: `1,262,606` CU (`SPL-withdrawal-fee37`), headroom `37,393`, `188/188`. (The `1,263,744` CU quoted in `DEVNET5.md` is the devnet measurement of the same case; the LiteSVM figure is the one the variants are compared against.)

## 2. Two facts about the build that constrain the variants

1. `lto = "fat"` has no effect on these programs as they are configured. Each program manifest declares `crate-type = ["cdylib", "lib"]`, and Cargo does not apply LTO to a unit that also emits an `rlib`. The rustc command line for the final crate contains `-C codegen-units=1` but no `-C lto`. Consequently variant A (fat LTO, `codegen-units = 1`, `opt-level = 3`) produced the baseline verifier and registry ELFs unchanged (`72256713...`, `c0327271...`), and variant E (`codegen-units = 1` only) differs from the baseline only in section ordering (verifier `d0b319d3...`, same `1,761,064` B).
2. To obtain real LTO we built a second source copy in which the four program manifests list `crate-type = ["cdylib"]`. This is a manifest edit in the scratch copy, not a Rust source edit, but it is an edit to a file the pin record hashes. Variants with prefix `L` use it. Variants without that prefix are profile-only.

## 3. Variants

Profile settings in every row set `codegen-units = 1`; `lto = "fat"` is set in A, B, C, F and the `L` rows, but takes effect only in the `L` rows.

| Id | Setting | Manifest edit |
|---|---|---|
| A | fat LTO (ineffective), `opt-level = 3` | none |
| E | no LTO, `opt-level = 3` | none |
| F | `opt-level = 2` | none |
| B | `opt-level = "s"` | none |
| C | `opt-level = "z"` | none |
| LA | effective fat LTO, `opt-level = 3` | `cdylib` only |
| LF | effective fat LTO, `opt-level = 2` | `cdylib` only |
| LB | effective fat LTO, `opt-level = "s"` | `cdylib` only |
| LC | effective fat LTO, `opt-level = "z"` | `cdylib` only |

### 3.1 ELF bytes (measured) and locked SOL (computed)

Locked SOL is `sum over the four programs of (bytes + 337) * rate`, where `337 = 45 + 128` (ProgramData metadata and rent-exempt account overhead) `+ 36 + 128` (the 36-byte program shell). This reproduces the `DEVNET5.md` registry figure (`471,412,975` lamports at `2,575`). Rates are `2,575`, `1,322` and `696` lamports per byte.

| Id | Verifier | Pool | Registry | Upload | Total bytes | Change | SOL at 2,575 | SOL at 1,322 | SOL at 696 |
|---|---|---|---|---|---|---|---|---|---|
| pin 5 | 1,761,064 | 505,272 | 182,736 | 22,152 | 2,471,224 | 0 | 6.367 | 3.269 | 1.721 |
| A, E | 1,761,064 | 505,272 | 182,736 | 22,152 | 2,471,224 | 0 | 6.367 | 3.269 | 1.721 |
| F | 1,680,720 | 490,320 | 179,744 | 22,040 | 2,372,824 | -98,400 | 6.114 | 3.139 | 1.652 |
| B | 1,719,272 | 459,736 | 183,536 | 25,296 | 2,387,840 | -83,384 | 6.152 | 3.159 | 1.663 |
| C | 1,741,912 | 418,504 | 178,880 | 26,320 | 2,365,616 | -105,608 | 6.095 | 3.129 | 1.647 |
| LA | 1,773,840 | 517,976 | 183,984 | 19,752 | 2,495,552 | +24,328 | 6.430 | 3.301 | 1.738 |
| LF | 1,659,456 | 504,592 | 179,312 | 19,512 | 2,362,872 | -108,352 | 6.088 | 3.126 | 1.646 |
| LB | 1,685,584 | 430,440 | 170,408 | 19,984 | 2,306,416 | -164,808 | 5.943 | 3.051 | 1.606 |
| LC | 1,711,944 | 369,096 | 161,216 | 19,896 | 2,262,152 | -209,072 | 5.829 | 2.992 | 1.575 |
| N (see 5) | 1,659,456 | 505,272 | 179,312 | 19,512 | 2,363,552 | -107,672 | 6.090 | 3.126 | 1.646 |

The LF build was repeated from scratch (`LF2`): verifier `356ecf80...` and pool `e410d9f2...` matched bit for bit, so these builds are deterministic.

### 3.2 Peak CU of the eight-payment matrix (measured)

The cap is `1,299,999`. Headroom is cap minus the peak over the eight cases. Rows with a mixed verifier and Pool use the ELFs named; registry and upload do not enter these runs.

| Verifier ELF | Pool ELF | Peak CU | Headroom | Matrix | Negative suite |
|---|---|---|---|---|---|
| pin 5 (= A) | pin 5 (= A) | 1,262,606 | 37,393 | 8/8 | 188/188 |
| E | E | 1,262,606 | 37,393 | 8/8 | 188/188 |
| F | F | 1,270,121 | 29,878 | 8/8 | 188/188 |
| F | pin 5 | 1,270,022 | 29,977 | 8/8 | 188/188 |
| pin 5 | B | 1,282,488 | 17,511 | 8/8 | 188/188 |
| F | B | 1,289,904 | 10,095 | 8/8 | 188/188 |
| F | LB | 1,282,225 | 17,774 | 8/8 | 188/188 |
| LA | LA | 1,254,631 | 45,368 | 8/8 | 188/188 |
| LF | LF | 1,264,026 | 35,973 | 8/8 | 188/188 |
| LF | pin 5 | 1,265,986 | 34,013 | 8/8 | 188/188 |
| LF | LB | 1,278,189 | 21,810 | 8/8 | 188/188 |
| B | B | fails | n/a | stops at first settlement | not run to completion |
| C | C | fails | n/a | stops at first settlement | not run to completion |
| LB | LB | fails | n/a | stops at first settlement | not run to completion |
| LC | LC | fails | n/a | stops at deposit | not run to completion |
| pin 5 | C | fails | n/a | stops at first settlement | 188/188 (verifier is pin 5) |

Failure causes (**measured**, from the harness logs). With the verifier at `opt-level = "s"` or `"z"` (B, C, LB) the verifier alone exhausts the remaining budget of the settlement transaction (`Computational budget exceeded`, `1,256,572` of `1,256,628` CU consumed by the verifier): the verifier at these settings therefore costs at least `5` percent more CU than the baseline verifier, which finished the same transaction with `1,196,212` CU. With the Pool at `opt-level = "z"` and the baseline verifier (D), the Pool exhausts the budget after the verifier returns. With LTO and `"z"` for the Pool (LC) the Pool faults during a deposit (`Access violation reading 8 bytes at address 0x8000...1a`) at `818,748` CU into the transaction; we did not diagnose it. The negative suite uses the Pool and verifier ELFs as given; its `188/188` in the last row only shows that the C Pool rejects what it should, not that it can settle.

CU cost of the Pool at `"s"` is visible without the verifier: pool initialisation `AS2I` rises from `105,587` to `132,457`, deposit `AS2D` from `755,362` to `818,827`, checkpoint `AS2C` from `270,004` to `324,944`.

Per-case CU for the useful rows (**measured**):

| Case | pin 5 | F | LA | LF | LF verifier + LB Pool |
|---|---|---|---|---|---|
| SPL-transfer-fee0 | 1,243,327 | 1,250,787 | 1,237,650 | 1,246,878 | 1,259,578 |
| SPL-transfer-fee37 | 1,254,475 | 1,261,985 | 1,247,801 | 1,256,981 | 1,270,883 |
| SPL-withdrawal-fee0 | 1,254,409 | 1,261,879 | 1,248,076 | 1,257,334 | 1,270,919 |
| SPL-withdrawal-fee37 | 1,262,606 | 1,270,121 | 1,254,631 | 1,264,026 | 1,278,189 |
| SOL-transfer-fee0 | 1,241,375 | 1,248,782 | 1,234,879 | 1,244,090 | 1,256,790 |
| SOL-transfer-fee37 | 1,244,041 | 1,251,555 | 1,237,464 | 1,246,715 | 1,259,797 |
| SOL-withdrawal-fee0 | 1,243,798 | 1,251,196 | 1,237,350 | 1,246,445 | 1,259,231 |
| SOL-withdrawal-fee37 | 1,241,679 | 1,249,149 | 1,233,568 | 1,242,687 | 1,255,719 |

## 4. Stack-frame diagnostics

The SBF linker reports every function whose estimated frame exceeds `4,096` bytes. The pin record counts these. The baseline verifier has `34` such diagnostics and the baseline Pool `28` (by function name mostly prover and opening-weight code; we did not trace which are reachable from the entrypoint). Counts per build are in `builds.tsv`, column `stack_frame_diagnostics`.

- Effective LTO removes the unreachable ones: LF verifier `0`, LF registry `0`. This is a reduction against the pin.
- Profile-only `opt-level = 2` (F) adds new diagnostics that the baseline lacks, including `Prefix::point_claims` (`5,632` B, three monomorphisations) and `semantic_handoff` (`13,312` B) in the verifier. We did not establish whether these are on the executed path; the matrix and the negative suite pass.
- Effective LTO adds one new diagnostic to the Pool at `opt-level` 3, 2 and `"s"`: `decode_pool_v1_pair_forest_terminal_result_v1` with an estimated frame of `4,992` B (`5,056` B at `"s"`). This function belongs to Pool settlement. All eight settlement cases and the negative suite pass with it, but a frame beyond `4,096` B is documented by the toolchain as undefined behaviour, and `V2-PIN-5` records no new stack diagnostics relative to `V2-PIN-4`. We therefore treat any LTO Pool as carrying an unresolved obligation.

## 5. Recommendation

Adopt, if the owner wants the smaller ELFs, the row N: verifier, registry and upload built with effective fat LTO, `codegen-units = 1`, `opt-level = 2` (manifest `crate-type = ["cdylib"]`), and the Pool left exactly as pinned (`48502802...`).

Reasons, all measured: the verifier shrinks by `101,608` bytes (5.8 percent) and the registry by `3,424` bytes, upload by `2,640`, for `107,672` bytes in total (about `0.277` SOL at `2,575`, `0.142` SOL at `1,322`, `0.075` SOL at `696` lamports per byte); the peak settlement CU rises by `3,380` (`1,262,606` to `1,265,986`), leaving `34,013` CU; the verifier gains `0` frame diagnostics against `34` at the pin; two builds agree bit for bit; the matrix passes `8/8` and the negative suite `188/188`; the Pool, the program that holds funds and carries the one new diagnostic under LTO, does not change. The Pool under LTO (LF) saves only `680` bytes, so there is no size reason to take its diagnostic.

Alternatives:

- If manifest edits are unacceptable, F is the best profile-only variant: `98,400` bytes saved, peak `1,270,121` CU (`29,878` headroom). It introduces new frame diagnostics in the verifier (section 4) and gives up `7,515` CU. Setting `lto = "fat"` alone does nothing (section 2).
- If CU is the scarcer resource, LA lowers the peak by `7,975` CU (`1,254,631`) at the price of `24,328` more bytes (`0.063` SOL at `2,575`), and adds the Pool diagnostic.
- Larger Pool savings are available (LB Pool `430,440` B, `-74,832` B; with the LF verifier peak `1,278,189`, headroom `21,810`) but cost `12,203` CU over LF-with-pinned-Pool, carry the Pool diagnostic, and leave less room for the worst-case search than the pin has. We do not recommend them.
- `"s"` and `"z"` for the verifier are not viable: both exceed the transaction budget.

## 6. What adopting any variant requires

These obligations are not discharged by this measurement.

1. New ELF hashes mean a new pin record. `pin5-elf.tsv`, `pin_check5.sh`, `DEVNET5.md` and `pin13/artifacts.tsv` name the old hashes. The verifier embeds the Pool and Registry IDs at compile time through `option_env!`, so the ID-bound verifier must be rebuilt for any deployment. No Rust or Lean source changes, so the Aeneas translations (`323ccaad`, `6dd16b61`, `5b6689ea`) are untouched; there is no Lean statement about the SBF ELF.
2. The worst-case CU search (`v2_worst_cu_pin5.json`, peak `1,274,148` at the pin) was not rerun. The matrix peak is not the worst case; on devnet the same case ran `1,138` CU above LiteSVM. Adding the matrix delta `3,380` to the recorded worst case gives about `1,277,528` (**estimated**, not measured), leaving about `22,000` CU; this must be replaced by a rerun.
3. Registry and upload ELFs are not exercised by the matrix or negative harnesses. Their behaviour under the new compiler settings needs the registry and upload test suites, and one devnet staging and registry run, before deployment.
4. The manifest edit must be recorded as an overlay (the `crate-type` line of four manifests) with its own hash check, and the build must run with `CARGO_PROFILE_RELEASE_LTO=fat`, `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1`, `CARGO_PROFILE_RELEASE_OPT_LEVEL=2` (or the equivalent `[profile.release]` section), with the toolchain and flags otherwise as in `DEVNET5.md`.
5. The LC Pool access violation was not diagnosed. It shows that an optimisation level can break the Pool without any source change, which is why the Pool under any new setting should pass the full negative and lifecycle gates and a frame-diagnostic review before use.

## 7. Reproduction

`elfsize/scripts/build_one2.sh` builds one program into a fresh target directory; `chain2.sh` sets the three `CARGO_PROFILE_RELEASE_*` variables for one variant; `scope2.sh` wraps it in the capped scope; `run_cu.sh` runs the matrix and the negative suite for a Pool and verifier pair. `SRC` selects the scratch source copy (`source` for the pin, `source-cd` with the four `crate-type` lines changed). All paths in the scripts are relative to a private work directory on `BUILD_HOST`; `SIM_SIGNER` points to a retained simulator key that was not read. The scratch build outputs and target directories were removed after collecting the evidence.
