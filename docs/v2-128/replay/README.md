# Aspis V2-PIN-2 unified Lean proof manifest and replay harness

This directory holds the single proof manifest and replay harness for the refereed Lean `4.36.0-rc2` theorems targeting pin `V2-PIN-2` ([V2-PIN-2.md](../V2-PIN-2.md)). The manifest freezes `193` refereed headline declarations across fourteen proof groups in [HEADLINES.tsv](HEADLINES.tsv), computes their exact transitive closure of `1,117` compiled Lean modules plus `11` pinned toolchain and library references and `2` elaboration-time binary fixtures in [SELECTION-V2.tsv](SELECTION-V2.tsv), enforces a profile-scoped axiom allow-list in [ALLOWLIST.tsv](ALLOWLIST.tsv), and provides the single replay driver [verify-v2.sh](verify-v2.sh) together with its reproducible manifest checker [build_manifest.py](build_manifest.py).

Target not yet established for the overall Aspis V2 objective of more than `128` bits of classical attack-work security without grinding within `1,300,000` compute units for verification and pool settlement in one Solana transaction after proof staging. The manifest covers the refereed `V2-PIN-2` Lean `4.36.0-rc2` theorems currently merged on the branch; closing the full release contract still requires completing whole-processor Pool funds refinement and `Cost2`-to-`Cost3` retargeting (`funds2`), completing whole-body prover attempt refinement (`prover-refine3` obligation A5d), addressing the SHA-256 birthday crossing near `2^127.19` reads and the Poseidon2 semantic assumptions (including Plonky3 0.6.1's `128`-bit round-number parameterisation), running one full end-to-end replay once those passes land, and establishing correspondence across the SBF compiler and Solana runtime boundary. Throughout this note we label **proved**, **measured**, and **estimated** quantities separately.

## 1. Headline inventory (`HEADLINES.tsv`)

[HEADLINES.tsv](HEADLINES.tsv) records every refereed V2 headline declaration on Lean `4.36.0-rc2`, together with its module name, repository source path, emission audit bucket (`verifier`, `prover`, or `pool`), axiom profile (`standard`, `verifier_pure`, `verifier_host`, `prover_host`, or `pool_host`), referee report path, and referee verdict. Every declaration name was verified against its source file by [build_manifest.py](build_manifest.py) (**proved** by syntactic and closure check).

| Group | Headlines | Primary modules | Referee report and verdict |
|---|---:|---|---|
| `soundness` | `23` | `BCH.Bridge`, `BCHLink.Proximity`, `Geom.Codes`, `BCHLink.Soundness` | [REFEREE-BCHLINK.md](../REFEREE-BCHLINK.md) (`ACCEPT`), [REFEREE-GEOM.md](../REFEREE-GEOM.md) (`ACCEPT-WITH-SCOPE`), [REFEREE-GEOMDEC.md](../REFEREE-GEOMDEC.md) (`ACCEPT-WITH-SCOPE`) |
| `soundness-cost` | `13` | `BCHLink.Cost`, `Cost3.Proved`, `Cost3.Security` | [REFEREE-XCOST2.md](../REFEREE-XCOST2.md) (`ACCEPT-WITH-SCOPE`), [REFEREE-XCOST3.md](../REFEREE-XCOST3.md) (`ACCEPT-WITH-SCOPE`), [REFEREE-BCHLINK.md](../REFEREE-BCHLINK.md) (`ACCEPT`) |
| `campaign` | `10` | `Book`, `Batch`, `Simulation`, `Campaign`, `Forward`, `Checks` | [REFEREE-CAMPAIGN.md](../REFEREE-CAMPAIGN.md) (`ACCEPT-WITH-SCOPE`) |
| `verifier-iff` | `14` | `iff.TopIff`, `iff.NonVacuity`, `iff.Referee.BchDischargeProbe` | [REFEREE-IFF.md](../REFEREE-IFF.md) (`ACCEPT-WITH-SCOPE`), [REFEREE-BCHLINK.md](../REFEREE-BCHLINK.md) (`ACCEPT`) |
| `verifier-forward` | `11` | `fwd8.TopForward8`, `fwd8.Withdrawal8`, `BCHLink.Refinement` | [REFEREE-REFINE-4.md](../REFEREE-REFINE-4.md) (`ACCEPT-WITH-SCOPE`), [REFEREE-BCHLINK.md](../REFEREE-BCHLINK.md) (`ACCEPT`) |
| `verifier-reverse` | `6` | `rev.TopReverse`, `BCHLink.Refinement` | [REFEREE-REVERSE.md](../REFEREE-REVERSE.md) (`ACCEPT-WITH-SCOPE`), [REFEREE-BCHLINK.md](../REFEREE-BCHLINK.md) (`ACCEPT`) |
| `privacy` | `8` | `Priv.P14.Measure`, `Priv.P14.Owner`, `Priv.P15.NonVacuity`, `Priv.V2GeomLink` | [REFEREE-PORT436-PRIV.md](../REFEREE-PORT436-PRIV.md) (`ACCEPT-WITH-SCOPE`), [REFEREE-LEAN-P15.md](../REFEREE-LEAN-P15.md) (`ACCEPT` on 4.32 original) |
| `simsound` | `16` | `Priv.P16.SimSound`, `Priv.P16.Numerics`, `Priv.V2GeomLink` | [REFEREE-PORT436-PRIV.md](../REFEREE-PORT436-PRIV.md) (`ACCEPT-WITH-SCOPE`), [REFEREE-SIMSOUND.md](../REFEREE-SIMSOUND.md) (`ACCEPT-WITH-SCOPE` on 4.32 original) |
| `prover-refine2` | `9` | `LogUpPole`, `Assumptions` | [REFEREE-PROVER-REFINE2.md](../REFEREE-PROVER-REFINE2.md) (`ACCEPT-WITH-SCOPE`) |
| `prover-refine3` | `16` | `CopyHelperRefine`, `TraceNoiseFull`, `LazyCoinsAndSetup`, `ErrorSurface`, `AttemptRefine`, `SummaryAndNonVacuity` | [REFEREE-PROVER-REFINE3.md](../REFEREE-PROVER-REFINE3.md) (`ACCEPT-WITH-SCOPE`) |
| `funds2` | `15` | `funds2.{MarkerUniqueness24,VaultCustody24,CheckpointProvenance24,SoundnessReduction24,TheoremA5V2Pin2,NonVacuity24}` | [REFEREE-FUNDS2.md](../REFEREE-FUNDS2.md) (`ACCEPT-WITH-SCOPE`) |
| `redirect` | `11` | `Fresh`, `Opening`, `RedirectReduction`, `Interleaved`, `Composition` | [REFEREE-REDIRECT.md](../REFEREE-REDIRECT.md) (`ACCEPT-WITH-SCOPE`) |
| `redirect2` | `14` | `OwnerGame`, `Disclosure`, `Bound`, `Enclosure`, `Joint` | [REFEREE-REDIRECT.md](../REFEREE-REDIRECT.md) (`ACCEPT-WITH-SCOPE`) |
| `funds3` | `27` | `funds3.{Poseidon24Match,AppendInvariant24,AirToSpend24,CpiBridgeO5,WholeDispatch24,SplVaultCustody24,TheoremA5V2Pin2Complete}` | [REFEREE-FUNDS3.md](../REFEREE-FUNDS3.md) (`ACCEPT-WITH-SCOPE`; vacuous `_adaptive` pair excluded) |

Five groups of declarations under `docs/v2-128/` are excluded from [HEADLINES.tsv](HEADLINES.tsv): the Lean `4.32.0` originals under `docs/v2-128/lean/` (superseded in the release closure by the Lean `4.36.0-rc2` ports under `lean436/` and `lean436/Priv/`), the standalone Lean `4.36.0` mirrors `docs/v2-128/lean-arklib/{Sound,P4}/` (only `lean-arklib/BCH/Bridge.lean` enters the closure), the rejected Pass 1 developments (`lean436/Cost/` headlines from [REFEREE-XCOST.md](../REFEREE-XCOST.md) and `prover-refine/` from [REFEREE-PROVER-REFINE.md](../REFEREE-PROVER-REFINE.md)), the superseded `V2-PIN-1` funds headlines (`funds/TheoremA5V2.lean`), and the two vacuous `funds3` adaptive declarations (`o5_adaptive_from_pinned_verifier` and `theoremA5_V2_pin2_complete_adaptive`, proved vacuously true for all `Q ≥ 1` in [REFEREE-FUNDS3.md](../REFEREE-FUNDS3.md)). Helper modules in `lean436/Cost/` and `funds/` that are transitively imported by `Cost2`, `Cost3`, `funds2`, or `funds3` remain in [SELECTION-V2.tsv](SELECTION-V2.tsv) as compiled dependencies.

## 2. Exact dependency closure (`SELECTION-V2.tsv`)

Running `python3 -B docs/v2-128/replay/build_manifest.py --check` recomputes the full transitive import graph of all `193` headlines and verifies every row of [SELECTION-V2.tsv](SELECTION-V2.tsv) in deterministic Kahn topological order (**proved** acyclic and closed over `162` external Lean/Mathlib/Aeneas imports). The closure comprises `1,117` compiled `.lean` modules, `11` pinned toolchain and library references, and `2` elaboration-time binary fixtures (`fwd8/SPL-withdrawal-fee37.bin` and `rev/withdrawal.bin`).

| Rule in `SELECTION-V2.tsv` | Modules | Source or generator |
|---|---:|---|
| `lean436` | `449` | `docs/v2-128/lean436/` (`P4`–`P10`, `Sound`, `ZK`, `Compat`, `Geom`, `GeomDec`, `Cost`, `Cost2`, `Cost3`, `Referee.XCost2Probe`, `Priv.*`) |
| `refine` | `349` | `docs/v2-128/refine/` (`Dispatch*`, `Explicit*`, `TopForward`, `StdSemantics`, `fwd8.*`, `rev.*`, `iff.*`, `iff.Referee.BchDischargeProbe`) |
| `bchlink-vendor` | `181` | `docs/v2-128/bchlink/vendor/` (`180` `ArkLib.*` compiled with `-DautoImplicit=false`, `1` `CompPoly.*`) |
| `generated-refine-emit` | `48` | `Observe1`–`Observe48`, generated from `AspisV2/Funs.lean` (`d43f8547`) by `docs/v2-128/refine/histories.py` |
| `generated-refine` | `14` | `Cells.lean` (`f0fd641a`, derived from `lean436/Sound/Powers.lean`) and `13` `Online*.lean` modules from `docs/v2-128/refine/online_sources.py` |
| `prover-refine2` | `11` | `docs/v2-128/prover-refine2/` |
| `redirect` | `8` | `docs/v2-128/redirect/` (`Fresh`, `Permutation`, `Opening`, `RedirectReduction`, `Interleaved`, `Support`, `Positive`, `Composition`) |
| `prover-refine3` | `7` | `docs/v2-128/prover-refine3/` |
| `funds2` | `7` | `docs/v2-128/funds2/` |
| `funds3` | `7` | `docs/v2-128/funds3/` (`Poseidon24Match`, `AppendInvariant24`, `AirToSpend24`, `CpiBridgeO5`, `WholeDispatch24`, `SplVaultCustody24`, `TheoremA5V2Pin2Complete`) |
| `campaign` | `6` | `docs/v2-128/campaign/` (`Book`, `Batch`, `Simulation`, `Campaign`, `Forward`, `Checks`) |
| `redirect2` | `5` | `docs/v2-128/redirect2/` (`OwnerGame`, `Disclosure`, `Bound`, `Enclosure`, `Joint`) |
| `bchlink` | `4` | `docs/v2-128/bchlink/BCHLink/` (`Proximity`, `Soundness`, `Cost`, `Refinement`) |
| `funds` | `4` | `docs/v2-128/funds/` (`DoubleSpend`, `BoundedCollision`, `MerkleForest24`, `UtxoConservation24`) |
| `emitted-verifier` + `emitted-verifier-lib4` | `4` | `AspisV2.{TypesExternal,Types,FunsExternal,Funs}` (`Funs.lean` `d43f8547`; `FunsExternal.lean` `85c5228c` obtained from raw `55183fd4` via `library.py` and `library4.py`) |
| `emitted-prover` | `4` | `AspisV2Prover.{TypesExternal,Types,FunsExternal,Funs}` (`Funs.lean` `4dced9af`, raw templates) |
| `emitted-pool` + `emitted-pool-joint` | `4` | `AspisV2Pool.{TypesExternal,Types,FunsExternal,Funs}` (`Funs.lean` `19acebaa` and `Types.lean` `03cdf99d` byte-identical to `V2-PIN-2` Pool ELF `af42551c`; `TypesExternal.lean` `0a3d594f` and `FunsExternal.lean` `56a37c01` generated from raw `35a52c2f` and `ec2903ec` by `docs/v2-128/funds3/joint_externals.py`) |
| `generated-redirect` | `2` | `Reference.lean` (`10ad0a16`) and `Coupling.lean` (`ac20d393`), generated by `redirect/{reference,coupling}.py` |
| `bch-bridge` | `1` | `docs/v2-128/lean-arklib/BCH/Bridge.lean` |
| `generated-campaign` | `1` | `Transfer.lean` (`b76d6ad9`), generated from `lean436/Priv/P16/SimSound.lean` by `docs/v2-128/campaign/transfer.py` |
| `generated-redirect2` | `1` | `Witness.lean` (`0ecbb194`), generated from `lean436/Priv/P15/NonVacuity.lean` by `docs/v2-128/redirect2/witness.py` |
| **Total compiled modules** | **`1,117`** | Plus `11` pinned toolchain/library rows and `2` binary fixtures |

The single pinned environment for every compiled module is Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`), Aeneas `0d21a9ec7bbbb110110cacc14464a47fd71c8705` (`Aeneas.olean` `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`), Mathlib `9d581dfff2e41de989072ea63abf3daf69311520`, and its eight pinned Lake dependencies (`batteries`, `aesop`, `Qq`, `plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `Cli`) recorded in [SELECTION-V2.tsv](SELECTION-V2.tsv). Note that `Cli` is a CLI-only inherited Lake package without a `.lake/build/lib/lean` directory, so `verify-v2.sh` verifies its git commit pin while excluding it from the `.olean` directory check. Note also that `docs/v2-128/refine/port.py` currently exits with a `ValueError` on the unused checked-in `docs/v2-128/refine/ClockExcerpt.lean` after emitting `Cells.lean`, so `build_manifest.py` and `verify-v2.sh` emit `Cells.lean` directly from `docs/v2-128/lean436/Sound/Powers.lean` using the exact algorithm of `port.py` and verify its SHA-256 (`f0fd641a730e8b585d6dfc35add6d47c46776095b71cba4b090794576c17c7ef`).

## 3. Collision, toolchain, and single-`LEAN_PATH` audit findings

Inspecting every `.lean` tree under `docs/v2-128/` and all three emitted Aeneas crates identified four structural hazards (**proved** by direct source scan and closure traversal):

1. **Duplicate module names across projects (`201` duplicates across all `docs/v2-128` trees; `0` unresolved collisions inside the staged `1,110`-module closure).** Scanning all thirteen directories under `docs/v2-128/` finds `175` duplicates between `lean436/` and the excluded Lean `4.32.0` `lean/` tree (`141` `lean436`/`lean` pairs plus `34` three-way duplicates with `lean-arklib/{Sound,P4}`), `13` duplicates between `prover-refine/` and `lean/`, `10` duplicates between rejected `prover-refine/` and `prover-refine2/`, and two duplicate filenames across active `4.36.0-rc2` directories: `Forward.lean` (`docs/v2-128/refine/Forward.lean` versus `docs/v2-128/campaign/Forward.lean`) and `Audit.lean` (`docs/v2-128/refine/Audit.lean` versus `docs/v2-128/campaign/Audit.lean` and `prover-refine/Audit.lean`). Because neither `refine/Forward.lean` nor `refine/Audit.lean` is imported by any module in the release closure, staging only the selected modules in [SELECTION-V2.tsv](SELECTION-V2.tsv) resolves `Forward` uniquely to `campaign/Forward.lean`. Putting raw `docs/v2-128/refine/` and `docs/v2-128/campaign/` directly on `LEAN_PATH` without manifest staging would shadow `Forward`.
2. **Resolved `redirect/` collision.** The earlier `docs/v2-128/redirect/Reduction.lean` shared top-level module name `Reduction` with `docs/v2-128/refine/Reduction.lean`, which is an active dependency of `Horner` and `Square` in the verifier refinement closure and is transitively required by `redirect/Interleaved.lean` via `fwd8`. Renaming that module to `docs/v2-128/redirect/RedirectReduction.lean` resolved the collision so all `16` modules and `25` headlines of `redirect/` and `redirect2/` now enter [SELECTION-V2.tsv](SELECTION-V2.tsv) with zero collisions.
3. **`TypesExternal` and `FunsExternal` top-level constant collisions between `AspisV2Pool`, `AspisV2`, and `AspisV2Prover`.** Aeneas emits `TypesExternal.lean` and `FunsExternal.lean` without wrapping them in `namespace AspisV2`, `namespace AspisV2Pool`, or `namespace AspisV2Prover`. Direct inspection of the pinned emitted files shows overlapping root-namespace axiom declarations across every pair of crates:
   - `AspisV2.TypesExternal` versus `AspisV2Pool.TypesExternal` (`6` colliding types): `alloc.rc.Rc`, `core.cell.Ref`, `core.cell.RefCell`, `core.str.error.Utf8Error`, `solana_hash.Hash`, `solana_pubkey.Pubkey`.
   - `AspisV2.FunsExternal` versus `AspisV2Pool.FunsExternal` (`17` colliding functions): `Slice.Insts.CoreCmpPartialEqArray.eq`, `Slice.Insts.CoreCmpPartialEqArray.ne`, `core.cell.Ref.Insts.CoreOpsDerefDeref.deref`, `core.option.Option.Insts.CoreCmpPartialEqOption.eq`, `core.str.converts.from_utf8`, `solana_account_info.AccountInfo.try_borrow_data`, `solana_clock.Clock.Insts.Solana_sysvarSysvar.get`, `solana_hash.Hash.to_bytes`, `solana_program.program.set_return_data`, `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq`, `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref`, `solana_pubkey.Pubkey.create_program_address`, `solana_pubkey.Pubkey.create_with_seed`, `solana_pubkey.Pubkey.new_from_array`, `solana_pubkey.Pubkey.to_bytes`, `solana_sdk_ids.bpf_loader_upgradeable.id`, `solana_sha256_hasher.hashv`.
   - `AspisV2` versus `AspisV2Prover`: `2` colliding types (`alloc.collections.TryReserveError`, `core.array.iter.IntoIter`) and `11` colliding functions.
   - `AspisV2Prover` versus `AspisV2Pool`: `1` colliding type (`core.mem.maybe_uninit.MaybeUninit`) and `4` colliding functions.
   Because `docs/v2-128/funds3/joint_externals.py` unifies the six shared external types via `public import AspisV2.TypesExternal` and scopes the seventeen colliding `AspisV2Pool/FunsExternal.lean` declarations under `namespace AspisV2Pool` while leaving `AspisV2Pool/{Types,Funs}.lean` byte-identical, `AspisV2` and `AspisV2Pool` now coexist in one Lean environment (`audit_pool.lean` imports all `funds2` and `funds3` headlines together), while `AspisV2Prover` remains disjoint (`audit_prover.lean`). Note that the seventeen scoped `AspisV2Pool.*` functions remain separate declarations from the root-namespace `AspisV2` functions rather than shared single axioms (detailed in [REFEREE-FUNDS3.md](../REFEREE-FUNDS3.md)). All `1,117` modules build cleanly into one `lib/` directory under one `LEAN_PATH` with zero unresolved collisions.
4. **Toolchain and library mismatches.** Two trees under `docs/v2-128/` target different pins and must never be mixed into the `4.36.0-rc2` `LEAN_PATH`: `docs/v2-128/lean/` targets Lean `4.32.0` (`8c9756b28d64`) and Mathlib `81a5d257c8e4`, and the standalone `docs/v2-128/lean-arklib/` Lake project pins `leanprover/lean4:v4.36.0` (only its `BCH/Bridge.lean` file is compiled here on `4.36.0-rc2` against `lean436/Sound/` and `bchlink/vendor/`). In addition, `refine/rev/` was originally tested against both `5`-definition (`ba86a34a`) and `9`-definition (`85c5228c`) `AspisV2/FunsExternal.lean`; the unified manifest pins the single `9`-definition `85c5228c` copy used by `fwd8`, `iff`, `bchlink`, and `campaign` and already verified for all `16` `rev/` modules in [REFEREE-REVERSE.md](../REFEREE-REVERSE.md).

## 4. Replay script and allow-listed axiom audit (`verify-v2.sh`)

[verify-v2.sh](verify-v2.sh) verifies [SELECTION-V2.tsv](SELECTION-V2.tsv) via [build_manifest.py](build_manifest.py), checks the Lean `4.36.0-rc2` binary version, Aeneas revision, `Aeneas.olean` digest, and all Mathlib Lake package commits, requires an empty `<work_dir>/lib` object directory, stages and SHA-256-verifies every source and fixture into `<work_dir>/src`, compiles each module in topological order inside its own `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scope (`lean -j1 -M7000 -DElab.async=false`, adding `-DautoImplicit=false` on `ArkLib.*`), logs per-module exit status, wall time, peak RSS, swap count, and SHA-256 to `<work_dir>/runs.tsv`, runs the `#print axioms` audit across all built headlines against [ALLOWLIST.tsv](ALLOWLIST.tsv) into `<work_dir>/axioms.tsv` (failing on any missing report, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or unlisted axiom), and writes a V1-style summary line to `<work_dir>/SUMMARY.txt` and standard output. All cryptographic assumptions in V2 (Poseidon2 bounds and runtime rows) are explicit theorem hypotheses rather than Lean `axiom` declarations, so [ALLOWLIST.tsv](ALLOWLIST.tsv) permits only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus the exact named Aeneas and Solana host externs per profile (`0` externs for `standard`, `2` allocator externs for `verifier_pure`, `5` allocator and SHA-256 externs for `verifier_host`, `39` verifier entrypoint and adapter externs for `verifier_adapter_host`, `46` prover externs for `prover_host`, and `65` joint pool externs for `pool_host`).

```bash
export LEAN_BIN_DIR=/path/to/lean-4.36.0-rc2/bin
export AENEAS_LEAN=/path/to/aeneas/backends/lean
export ASPIS_V2_EMIT_DIR=/path/to/AspisV2/emission/raw
export ASPIS_V2_PROVER_EMIT_DIR=/path/to/AspisV2Prover/emission/raw
export ASPIS_V2_POOL_EMIT_DIR=/path/to/AspisV2Pool/emission/raw

# Manifest-only check (local or host)
bash docs/v2-128/replay/verify-v2.sh /tmp/unused --check-only

# Stage and SHA-256-verify all 1,110 modules without compiling
bash docs/v2-128/replay/verify-v2.sh /path/to/work-stage --stage-only

# Smoke test: 10-module prefix or one small headline closure
bash docs/v2-128/replay/verify-v2.sh /path/to/work-prefix10 --prefix 10
bash docs/v2-128/replay/verify-v2.sh /path/to/work-headline --headline funds2.MarkerUniqueness24

# Full replay (run once by the lead after pending passes land)
bash docs/v2-128/replay/verify-v2.sh /path/to/work-full
```

## 5. Capped smoke tests on `BUILD_HOST` and full-run resource estimate

We executed three bounded verification checks on `BUILD_HOST` inside a new sibling workspace (never running the full `1,094`-module replay):

1. **Full-closure staging check (`--stage-only`, measured).** Passed exit `0`, staging and verifying SHA-256 digests for all `1,094` modules (including `library.py` + `library4.py` on raw `AspisV2/FunsExternal_Template.lean`, `histories.py` generating `Observe1`–`Observe48`, `transfer.py`, `Cells.lean`, `online_sources.py`, `AspisV2Prover`, `AspisV2Pool`, both binary fixtures, and all `11` toolchain and library pins).
2. **Ten-module prefix smoke test (`--prefix 10`, measured).** Compiled modules `1` through `10` (`ArkLib.*`) from an empty object directory in individual `6G / 8G / Swap=0` scopes: `10/10` exit `0`, `0` swaps, elapsed `10.0` s, peak RSS `1,326,640` KiB (`1.27` GiB, `ArkLib.Data.CodingTheory.ReedSolomon.Agreement`). Summary line: `total: 10 | done: 10 | failed: 0 | blocked: 0 | remaining: 0 | headlines: 0/0 | axioms_ok: yes | elapsed_s: 10.0 | max_rss_KiB: 1326640 | swaps: 0`.
3. **Small-headline closure smoke test (`--headline funds2.MarkerUniqueness24`, measured).** Compiled the `7`-module closure (`AspisV2Pool.{TypesExternal,Types,FunsExternal,Funs}` with `Funs.lean` `19acebaa`, `funds.DoubleSpend`, `funds2.RuntimeRows24`, and `funds2.MarkerUniqueness24`) from an empty object directory in individual `6G / 8G / Swap=0` scopes and audited both headlines (`v2_pin1_bump_exploit_impossible` and `pinned_pool_no_double_spend_24`) in `audit_pool.lean` (`1.42` s, `2,693,348` KiB RSS, `0` swaps): `7/7` exit `0`, `2/2` headlines PASS against [ALLOWLIST.tsv](ALLOWLIST.tsv), `0` swaps, elapsed `39.9` s, peak RSS `2,757,940` KiB (`2.63` GiB). Summary line: `total: 7 | done: 7 | failed: 0 | blocked: 0 | remaining: 0 | headlines: 2/2 | axioms_ok: yes | elapsed_s: 39.9 | max_rss_KiB: 2757940 | swaps: 0`.

| Target (`--headline funds2.MarkerUniqueness24`, measured) | Order | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 prefix |
|---|---:|---:|---:|---:|---:|---|
| `AspisV2Pool.TypesExternal` | `177` | `0` | `1.12` | `1,478,728` | `0` | `35a52c2ffa51` |
| `AspisV2Pool.Types` | `178` | `0` | `4.13` | `1,701,704` | `0` | `03cdf99dedf1` |
| `AspisV2Pool.FunsExternal` | `179` | `0` | `1.26` | `1,498,560` | `0` | `ec2903ec8c2f` |
| `AspisV2Pool.Funs` | `180` | `0` | `24.65` | `2,433,788` | `0` | `19acebaa3332` |
| `funds.DoubleSpend` | `1041` | `0` | `0.52` | `485,652` | `0` | `b35aa8c3ce93` |
| `funds2.RuntimeRows24` | `1044` | `0` | `1.74` | `2,728,604` | `0` | `25d0f9bd4651` |
| `funds2.MarkerUniqueness24` | `1046` | `0` | `4.55` | `2,757,940` | `0` | `717ca637d91e` |
| `audit_pool.lean` (`2` headlines) | audit | `0` | `1.42` | `2,693,348` | `0` | generated |

**Full-replay estimate (estimated from measured single-module receipts).** Matching [SELECTION-V2.tsv](SELECTION-V2.tsv) against committed `runs.tsv` receipts covers `1,036` of `1,094` modules directly (`4,048.9` s summed wall time, peak RSS `6,008,560` KiB on `iff.OracleIff`), referee and smoke-test receipts cover another `19` modules (`214.2` s summed wall time across `AspisV2.{TypesExternal,Types}`, `AspisV2Prover.*`, `AspisV2Pool.*`, `prover-refine3`, `LogUpPole`, and `Referee.XCost2Probe`), and the remaining `39` `refine`/`Online*` modules (`~150` s at the `3.84` s/module mean of matched `refine` modules) plus `3` audit buckets (`~15` s) and per-scope launch overhead (`~110` s) give a full sequential replay estimate of **`1,094` modules**, **`~4,540` s (`76` minutes, range `70–85` minutes)** single-worker wall time, and **`~6.01` GiB peak single-module RSS** (`0` swaps inside the `MemoryHigh=6G` / `MemoryMax=8G` / `MemorySwapMax=0` cap).

## Where this comes from

Worktree branch `v2-128-manifest` at base commit `e7319171795`, targeting `V2-PIN-2` (`bash docs/v2-128/pin_check2.sh .` passed `33/33` and `bash docs/v2-128/pin_check.sh .` passed `28/28`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). Smoke tests ran on `BUILD_USER@BUILD_HOST` in a new sibling workspace inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with Lean `4.36.0-rc2` (`b35cb10c`), Aeneas `0d21a9ec` (`Aeneas.olean` `1847435c`), and Mathlib `9d581dff`.
