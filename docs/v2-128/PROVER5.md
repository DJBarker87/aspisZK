# V2-PIN-5 prover linking (`prover-refine5`)

> Historical result, superseded by [PROVER6.md](PROVER6.md). The replay and circle hypotheses in this version were false. The campaign privacy result concerns the mathematical model alone. The account and measurements below refer to the earlier source.

We ported and compiled the Lean refinement stack linking the translated V2-PIN-5 Rust prover (`AspisV2Prover/Funs.lean`, SHA-256 `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8`) to the Option B3 / Faerie Gold D1 mathematical model (`Priv3.*` / `V2.ZK3.*`). All 29 Lean modules in `docs/v2-128/prover-refine5/` compile cleanly under Lean `v4.36.0-rc2` into a fresh isolated object directory with zero errors and zero `sorryAx` dependencies. A `strace` `openat` audit on the headline end module `Prover5End` recorded zero `.olean`, `.ilean`, or `.so` reads outside the fresh object directory, the pinned `bchlink` library, Aeneas/Mathlib, and the Lean toolchain.

Target not yet established. Overall classical security above 128 bits without grinding and end-to-end Rust-to-model equivalence still depend on explicit remaining obligations listed below.

## Pin and prerequisite check

Before staging, `bash docs/v2-128/pin_check5.sh .` returned `38 passed, 0 failed` against base commit `82a7e0bdf3d87babae8d82141c3ace2217bea3e3` on branch `v2-128-prover5`. The staged V2-PIN-5 translations matched the pinned hashes byte-for-byte, with `AspisV2/Funs.lean` at `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d`, `AspisV2/Types.lean` at `7db8c82121895934b7d630f577accd18ff6ee42b09f02d13e2b0e7b67c39fb61`, `AspisV2Prover/Funs.lean` at `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8`, and `AspisV2Prover/Types.lean` at `00040b7f2cbe7e177edb67e1c04bb3f0179045e17b1316f69f7e999b8d465d38`. No PIN-3 or PIN-4 files were mixed onto `LEAN_PATH`.

We staged the 1,209-module PORT5B baseline using `docs/v2-128/port5b/stage.py --compiled-only` into a fresh workspace on `BUILD_HOST` under `BUILD_USER` and compiled all prerequisites into a fresh `lib/` directory with `LEAN_PATH` restricted to `$BUILD_WORKSPACE/lib:$BCHLINK_LIB:$AENEAS_LEAN/.lake/build/lib/lean` (plus Aeneas package library directories). Every Lean invocation ran inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j1 -M7000 -DElab.async=false`.

## Changes from `prover-refine4` (PIN-3) to `prover-refine5` (V2-PIN-5 / Option B3)

The V2-PIN-5 prover translation adopts Option B3 (explicit occupancy bit, Faerie Gold D1 included, `delta = 0`), which changes the copy-helper geometry, active-row counts, header strings, and inactive-mask table relative to PIN-3.

- In `CopyHelperPin5.lean` and `CopyHelperRefine5.lean`, we proved that the 138 translated copy links match `V2.Sound.IOP.Payment.Pin3.edges` and that `build_copy_helper_f5w24` computes `V2.Helper3.rustActOf` over the 12 copy patterns (`COPY_LINKS_24_COUNT = 138`, `COPY_PATTERNS_24_COUNT = 12`, `N_GL = 29`, `N_SCRATCH = 74`). Because the V2-PIN-5 translation indexes `COPY_LINKS_24` directly without `recipient_salt_offsets_24` or `IntoIter`, the `ArrayIntoIterSpec` external assumption from `prover-refine4` is eliminated entirely.
- In `TraceNoisePin5.lean` and `AttemptRefine5.lean`, we aligned the free-cell count to `8,246` (with `B63_FREE[11] = 4`) and fixed a namespace collision so `AttemptRefine5` resolves `V2.ZK3.Concrete.inactive` rather than the PIN-2 `V2.ZK.Concrete.inactive`.
- In `PublicBytesRefine.lean`, `PaymentPublic24.validate` has no lane-9 nonzero checks, matching Option B3 directly.
- In `OpeningAndFoldRefine.lean`, we updated `S2_INACTIVE_MASKS` from `14` to `12` entries.
- In `RankGuardsRefine.lean` and `HidingElimRefine.lean`, we targeted the Option B3 dimensions (`213` active rows, `811` inactive rows, `426` doubled active rows, `8,246` free cells, and `ASPIS5F5` / `v2-f5h-a2t-gaff-b21-q21-fg5` wire constants).
- In `Prover4Base.lean`, we replaced the intermediate `Pin5Compat` import with direct imports of `LazyCoinsAndSetup`, `ErrorSurface5`, `AttemptRefine5`, and `Priv3.P9.Node`, removing the unused `Pin5Compat.lean` file.
- In `WireAssemblyPart1.lean`, we added four small definitional bridge lemmas (`zk3_mul_eq`, `zk3_power_eq`, `zk3_factored_eq`, `zk3_node_eq`) relating `V2.ZK3.Honest.Trial.Domain` to `V2.ZK.Honest.Trial.Domain` inside `geometry_row_refines`, avoiding deep kernel unfolding.
- In `AttemptComposeRefine.lean`, we dropped the removed `hiter : ArrayIntoIterSpec` argument when calling `commit_helpers_refines_to_prove_opening` and pointed the header check at `V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes` (`"ASPIS5F5"`).
- `pair_leaf_compress_24` does not appear in `AspisV2Prover/Funs.lean` (`6dd16b61`); `f5w24_prover.prove_f5w24_attempt` receives an already-constructed `Trace24`.

## Memory incidents and module splits

Two modules hit the `-M7000` heap limit (`lean::memory_exception`) during initial compilation and were split rather than rerun with a higher cap.

1. `HidingRankRefine.lean` exhausted `-M7000` (`7,212,704 KiB` peak RSS). We moved `ranks_joint_g_loop6` into `HidingRankLoop6.lean`. After the split, `HidingRankLoop6` compiled in `11.76 s` (`5,201,272 KiB` peak RSS, `0` swap) and `HidingRankRefine` compiled in `39.89 s` (`6,404,120 KiB` peak RSS, `0` swap).
2. `WireAssemblyRefine.lean` exhausted `-M7000` (`7,184,156 KiB` peak RSS). We split it before `build_certificate_and_hints_f5_refines` into `WireAssemblyPart1.lean` and `WireAssemblyRefine.lean`. After the split and the four `zk3_*_eq` bridge lemmas, `WireAssemblyPart1` compiled in `21.00 s` (`5,656,396 KiB` peak RSS, `0` swap) and `WireAssemblyRefine` compiled in `35.82 s` (`7,093,664 KiB` peak RSS, `0` swap).

## End theorems

We added two end modules, `Priv3End.lean` and `Prover5End.lean`, to state and audit both headline results together under a single import target (`Prover5End`).

1. **`V2.ProverRefine5.End.prove_f5w24_attempt_refines_wire_of_valid`** (`docs/v2-128/prover-refine5/Prover5End.lean`) composes `PublicBytesRefine.encode_public_bytes_ok` (discharging `hpub_eq` and `hpub_len = 2037`) with `AttemptComposeRefine.prove_f5w24_attempt_refines_wire`. Under the premises listed below, executing `f5w24_prover.prove_f5w24_attempt inst pub trace shared1024 shared256 hash seed` terminates with `Result.ok res` where either `res = Err Rejected`, `res = Err Transcript`, or `res = Ok (proof, ranks)` and `AttemptWireOk` holds for the 65,372-byte wire output prefixed by `V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes` (`"ASPIS5F5"`). Its axiom audit reports `[propext, Classical.choice, Quot.sound]` plus the 34 Aeneas external Rust declarations listed below, with zero `sorryAx`.
2. **`V2.ProverRefine5.End.pin5_campaign_privacy_130_rustSkipOnPole`** (`docs/v2-128/prover-refine5/Priv3End.lean`, re-exported and audited in `Prover5End.lean`) composes `V2.Helper3.realWitnesses_rustSkipOnPole` (for the translated 138-link `V2.Helper3.rustActOf` active function), `V2.MultiRho3.campaignEq` (for any joint CSPRNG-uniform randomness law `law`), and `V2.ZK3.Campaign.Seeded.Online.Wire.Joint.ownerPrivacy130`. It proves `Close (campaignFrom e family w t law) (interact e family t start) (dy 130)` at `n = k = p = 2^20` and `q = 2^96`. Its axiom audit reports only `[propext, Classical.choice, Quot.sound]`.

## Remaining premises and open obligations

Every remaining premise of `prove_f5w24_attempt_refines_wire_of_valid` appears verbatim in its theorem signature (`docs/v2-128/prover-refine5/Prover5End.lean`):

- **Oracle contract**: `hO : SingleOracle inst hash O`.
- **Rust stdlib external specifications** (15 hypotheses): `ArrayLtU64Spec`, `RangeContainsUsizeSpec`, `FreshBTreeSetInsertSpec`, `ZeroizingSpec`, `BoxArray27InitSpec`, `OptionTrySpec`, `TryReserveExactSpec`, `VecTruncateSpec`, `VecClearSpec`, `ResultIsErrSpec`, `SliceSortUnstableU32Spec`, `VecDedupU32Spec`, `U32ReverseBitsExactSpec`, `U8ReverseBitsExactSpec`, and `CoreMemDropSpec`.
- **Statement, witness, and terminal constraint**: `hv : PaymentPublic24Valid pub.payment`, `hvar` (variant agreement between `pub.payment` and `rustVariantOf s`), `happ : s.appendIndex = pub.transition.live_snapshot.next_pair_index.val`, and `hterm : TerminalF5W24Spec pub termFn`.
- **Input trace and precomputed tables**: `hwf : Trace24WF trace`, `hsh1024 : SharedLoPointsInv 1024 shared1024`, and `hsh256 : SharedLoPointsInv 256 shared256`.
- **Per-attempt derivation and nonce non-zero checks**: `hder`, `hctx`, `hbind`, `hsr`, `hc1s`, `hc2s`, `hfs`, `hn1 : mask_nonce ≠ zeroBlk`, `hn3 : leaf_seed ≠ zeroBlk`, and `hmat_run` (successful execution of `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref`, which discharges `hn2 : field_entropy ≠ zeroBlk` internally via `mask_material_success_sets_consumed`).
- **Noise and helper-column draws**: `hseq` (running-counter `rustRunningSeq` draw of `8,246` field elements), `hd_ok`, `hh1_ok`, and `hh2_ok`.
- **Trace, sumcheck, parameterisation, and verifier replay bridges**: `htr_ref` (`TraceStateRefines` against `V2.Sound.IOP.Payment.base (Joint.realTrace t x 0)`), `hsum_zero` (vanishing sum over `Finset.range 1024` and `SumcheckDeg27`), `hparam` (circle-group rational parameterisation for canonical OOD triples), and `hrep` (`VerifierReplaySpec` on the 64,472-byte prefix).

Every remaining premise of `pin5_campaign_privacy_130_rustSkipOnPole` is `queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20`, `hmask` (`IsRealMasked` under `rustActOf` for every payment `i`), and `hentropy : CSPRNGUniform law`.

The 34 Aeneas external Rust declarations remaining in `#print axioms` for `prove_f5w24_attempt_refines_wire_of_valid` are:

```text
Array.Insts.CoreCmpOrd.cmp
Array.Insts.CoreCmpPartialOrdArray.lt
Array.Insts.CoreCmpPartialOrdArray.partial_cmp
Array.Insts.ZeroizeZeroize.zeroize
Box.Insts.CoreFmtDebug.fmt
BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from
Pair.Insts.CoreCmpOrd.cmp
Pair.Insts.CoreCmpPartialEqPair.eq
Pair.Insts.CoreCmpPartialEqPair.ne
Pair.Insts.CoreCmpPartialOrdPair.lt
Pair.Insts.CoreCmpPartialOrdPair.partial_cmp
Slice.Insts.CoreFmtDebug.fmt
alloc.collections.TryReserveError
alloc.collections.btree.set.BTreeSet
alloc.collections.btree.set.BTreeSet.insert
alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default
alloc.vec.Vec.clear
alloc.vec.Vec.dedup
alloc.vec.Vec.into_boxed_slice
alloc.vec.Vec.truncate
alloc.vec.Vec.try_reserve_exact
core.iter.traits.iterator.Iterator.any.default
core.num.U32.reverse_bits
core.num.U8.reverse_bits
core.ops.range.Range.contains
core.result.Result.is_err
core.slice.Slice.sort_unstable
speed_kernels.sha256_fast.sha256
zeroize.Zeroize.Blanket.zeroize
zeroize.Zeroizing
zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
zeroize.Zeroizing.new
```

Open formal obligations outside this work are: connecting the single-attempt theorem (`prove_f5w24_attempt_refines_wire_of_valid` / `AttemptComposeRefine.attempt_refinesUntilFailure`) to the 8-attempt campaign loop `V2.MultiRho3.campaignFrom`, proving byte-for-byte equality between `AttemptWireOk` and `V2.ZK3.Campaign.Seeded.Online.Wire.encode` (including `Wire.hintsAt` and transcript framing), proving `pair_leaf_compress_24` (which lives outside `AspisV2Prover/Funs.lean`), discharging the 15 external Rust stdlib specifications and 34 external declarations, and formalising the verifier and Pool refinement bridges.

## Measured compilation results

All 29 modules compiled with `exit = 0`, `swap = 0`, and zero `sorryAx` entries (recorded verbatim in `docs/v2-128/prover-refine5/runs.tsv` and `docs/v2-128/prover-refine5/compiled.sha256`). Total summed wall time across the 29 passing module compilations was `715.42 s`, and maximum peak RSS was `7,215,752 KiB` (`CommitC1C2Refine`).

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swap | SHA-256 (prefix) |
| --- | ---: | ---: | ---: | ---: | --- |
| `TraceNoisePin5` | 0 | 3.36 | 4,231,324 | 0 | `1b0f2cc7c25d` |
| `CopyHelperPin5` | 0 | 2.14 | 4,235,168 | 0 | `8792413358a9` |
| `CopyHelperRefine5` | 0 | 6.64 | 4,939,960 | 0 | `d3a3667ac039` |
| `ErrorSurface5` | 0 | 3.09 | 4,406,096 | 0 | `3787194a2594` |
| `AttemptRefine5` | 0 | 14.51 | 5,663,656 | 0 | `9b5d464a618c` |
| `Prover4Base` | 0 | 7.69 | 4,887,164 | 0 | `3a7f14cb249a` |
| `PublicBytesRefine` | 0 | 3.37 | 4,792,088 | 0 | `3b0725505515` |
| `MaskMaterialRefine` | 0 | 2.38 | 4,772,080 | 0 | `09faf84adfbc` |
| `MerkleTreeRefine` | 0 | 9.71 | 4,979,324 | 0 | `17d8057d5c14` |
| `MultiproofRefine` | 0 | 10.37 | 4,972,992 | 0 | `f5a57b9842ad` |
| `CircleOrderAndSimd` | 0 | 6.21 | 4,889,000 | 0 | `e2bc0f66a5c6` |
| `BlockDomainRefine` | 0 | 23.96 | 5,786,840 | 0 | `2adf77998133` |
| `CommitC1C2Refine` | 0 | 69.03 | 7,215,752 | 0 | `166d7c154a78` |
| `FastDomainRefine` | 0 | 8.62 | 4,865,756 | 0 | `c7c510ea83de` |
| `CommitFoldedAndOpenRefine` | 0 | 59.91 | 5,965,860 | 0 | `278afc5d76ea` |
| `TranscriptAndOodRefine` | 0 | 9.24 | 4,916,008 | 0 | `55867f220127` |
| `SumcheckRefine` | 0 | 107.76 | 5,748,556 | 0 | `5bcae36185ae` |
| `SumcheckDriverRefine` | 0 | 88.26 | 6,065,456 | 0 | `e70e69cce641` |
| `OpeningAndFoldRefine` | 0 | 44.32 | 5,727,068 | 0 | `b61ea47cbfc8` |
| `RankGuardsRefine` | 0 | 53.56 | 6,731,184 | 0 | `4e68a8374138` |
| `HidingElimRefine` | 0 | 38.27 | 6,966,440 | 0 | `8535c7f425a2` |
| `HidingRankLoop6` | 0 | 11.76 | 5,201,272 | 0 | `b435bd683302` |
| `HidingRankRefine` | 0 | 39.89 | 6,404,120 | 0 | `a07bed09e559` |
| `CommitHelpersRefine` | 0 | 13.30 | 5,822,816 | 0 | `e08bfeb0d55d` |
| `WireAssemblyPart1` | 0 | 21.00 | 5,656,396 | 0 | `9ca6cbf367e7` |
| `WireAssemblyRefine` | 0 | 35.82 | 7,093,664 | 0 | `9e134d65c44b` |
| `AttemptComposeRefine` | 0 | 8.08 | 5,819,508 | 0 | `d8f58fa4d631` |
| `Priv3End` | 0 | 1.72 | 4,688,008 | 0 | `6d3ff13f0275` |
| `Prover5End` | 0 | 11.45 | 6,879,616 | 0 | `3973da7d398d` |

## `strace` `openat` audit and reproducibility

Running `strace -f -e trace=openat` on a probe importing `Prover5End` under the isolated `LEAN_PATH` exited with status `0` and opened `1,050` files from `$BUILD_WORKSPACE/lib` (`1,034` base `.olean` files, including `27/29` `prover-refine5` modules; the two standalone sanity modules `CopyHelperPin5` and `TraceNoisePin5` are not imported by `Prover5End`), `545` from `$BCHLINK_LIB`, `11,502` from `$AENEAS_LEAN`, `7,273` from the Lean `v4.36.0-rc2` toolchain, and `0` from outside those directories (`docs/v2-128/prover-refine5/strace.txt`). No historical workspace or earlier pin directory appeared anywhere in the trace.

We extended `docs/v2-128/port5b/stage.py` with an optional `--with-prover5` flag that overlays `docs/v2-128/prover-refine5/*.lean` and verifies every entry against `docs/v2-128/prover-refine5/compiled.sha256` while preserving default behaviour. Fresh staging runs reproduced `1,209` files (`0` mismatches) without `--with-prover5` and `1,238` files (`1,209` verified plus `29` `prover-refine5`, `0` mismatches) with `--with-prover5`.

The full axiom table is recorded in `docs/v2-128/prover-refine5/axioms.tsv` (`176` entries, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero `into_iter` entries). All scratch build outputs on `BUILD_HOST` and locally were removed after verification.
