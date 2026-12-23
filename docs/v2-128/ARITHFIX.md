# Audit repairs and discharge of all thirteen value-only `RustStdLib` contracts (`docs/v2-128/arith/`)

I applied all four fixes requested in [REFEREE-ARITH.md](REFEREE-ARITH.md) and discharged all thirteen value-only contracts of `RustStdLib` (`ArrayLess`, `Contains`, `Zeroizing`, `Truncate`, `Clear`, `IsErr`, `Sort32`, `Dedup32`, `Reverse32`, `Reverse8`, `IteratorAnySpec`, `SliceSortUnstableU16Spec`, and `VecDedupSpec`) unconditionally with zero external axioms via the shared-externals construction ([JOINT-EXTERNALS.md](JOINT-EXTERNALS.md), [CLIENTPROOF8.md](CLIENTPROOF8.md)). Every Aeneas-generated `Types.lean` and `Funs.lean` file remains byte-identical to its pinned [V2-PIN-5](V2-PIN-5.md) hash (`323ccaad` for `AspisV2`, `6dd16b61` for `AspisV2Prover`, `5b6689ea` for `AspisV2Pool`). Zero value-only contracts remain unproved, so no candidate value-only standard-library rows are required. The three heap-allocation contracts (`FreshInsert`, `Box27`, and the tightened 262,144-byte `ReserveElemSize`-restricted `Reserve`) remain explicit premises inside `HonestDeviceAllocations` alongside `SharedLoPoints.new` per the 19 December 2026 allocation rule.

Target not yet established. The overall objective remains more than 128 bits of classical security without grinding, with verification and pool settlement in one Solana transaction after proof staging within 1,300,000 CU. The proofs reported here remain conditional on the explicit premises listed below, on the random-oracle model, and on correspondence between the Aeneas-translated Lean functions and the compiled SBF (`72256713`, `48502802`) and WebAssembly binaries.

## Four fixes from `REFEREE-ARITH.md`

1. **Restored the 262,144-byte `ReserveElemSize`-restricted `TryReserveExactSpec`.** In [stage_geometry.py](arith/stage_geometry.py), I removed the string replacements that had broadened `V2.Prover7.Reserve.reserve_eq` from `ReserveElemSize T sz → (v.val.length + n.val) * sz ≤ reserveByteBound` (`262,144` bytes) to arbitrary types with `v.val.length + n.val ≤ 2 ^ 25`, and restored the verbatim `Contracts7.lean` and `Ops11.lean` sources from `prover7/` and `prover11/`. I built `p5b` directly from `docs/v2-128/prover-refine5/` (which defines `ReserveElemSize` and `reserveByteBound := 2 ^ 18` in `Prover4Base.lean`) and updated the single direct `htr` call in [ArithReplaySem.lean](arith/ArithReplaySem.lean) (line 816, `120` `Quintic` elements = `2,400 ≤ 262,144` bytes) to supply `.quintic`. A direct Lean kernel `#check @V2.Prover7.Reserve.reserve_eq` against the compiled `ArithBound.olean` confirmed the tightened type (**proved**).
2. **Removed the vacuous disjunct in `validate_delivery_carrier_err` and qualified `PreRollbackCall`.** In [ArithPoolRollback.lean](arith/ArithPoolRollback.lean), I deleted the vacuous `(∃ rs, rs = [] ∧ Aborted rs)` branch from `validate_delivery_carrier_err` and proved the exact four-branch non-vacuous case split of every failing `validate_delivery_carrier_w24` call: pre-borrow guard failure (`InvalidInstructionsSysvar` because the sysvar key differs from `solana_sdk_ids.sysvar.instructions.ID`, or `sysvar.is_writable = true`, or `sysvar.is_signer = true`; zero `hashv` calls), `try_borrow_data` failure returning `.Err e` (zero `hashv` calls), carrier-byte rejection inside `inspect15` (zero `hashv` calls), or digest rejection inside `check15` after one `hashv` call on `a_del`. Because `FailedTransactionRollbackRow24` constrains only account-state rollback and Aeneas's pure `Result` monad does not emit a syscall log on failing executions, `PreRollbackCall` cannot be derived from `FailedTransactionRollbackRow24` alone; I revised the docstrings on `PreRollbackCall` and `actualHistory_replay` (and the corresponding section of [ARITH.md](ARITH.md)) to state plainly that committed spends derive all four outer hash arguments via `actualSpend` while rolled-back transactions supply pre-rollback syscall logs as an explicit premise through `PreRollbackCall`.
3. **Closed the `check.sh` staging gap.** In [check.sh](arith/check.sh) and [stage_replay.py](arith/stage_replay.py), I replaced the hand-written-only digest loop with live regeneration into a temporary directory. On a default local invocation without `AspisV2Prover/Funs.lean`, `check.sh` regenerates and SHA-256 checks all 21 `Funs.lean`-independent generated modules (`FieldValues`, `OrderedBound15`, `OrderedCampaign15`, `ArithTerminal`, and 17 of the 18 `Replay*` modules) alongside all 36 hand-written modules (57/58 verified), and reports explicitly that `ReplayTagRow` requires `--prover-funs`. When invoked with `--prover-funs <path-to-pinned-AspisV2Prover/Funs.lean> --strict`, `check.sh` verifies the pinned `6dd16b61...` hash, regenerates all 22 generated modules (including `ReplayTagRow`), runs `stage_replay.py --check`, runs `stage_geometry.py` and asserts that `Contracts7.lean` uses `ReserveElemSize` and `reserveByteBound` rather than `2 ^ 25`, and SHA-256 verifies all 58/58 modules (100%) against [runs.tsv](arith/runs.tsv).
4. **Updated `ARITH.md`.** [ARITH.md](ARITH.md) now states in its opening paragraphs that `discrepancy_eq_zero` and `comparison_zero` prove \(\Pr(E) = 0\) for the restated `OrderedBound15` event under `R3.FieldOrder.layout` rather than `traceOrder`, lists `valid` (`ValidTrace`), `budget : r ≤ rMax`, and all allocation-success clauses in `HonestDeviceAllocations`, distinguishes the rounded proved bound \(-\log_2(620901 / 10^{45} + 2^{-211}) = 130.2427605402452\) bits from [V2-PIN-5.md](V2-PIN-5.md)'s unrounded \(130.242761971634553\) bits, and aligns the rollback summary with the explicit `PreRollbackCall` premise.

## Discharge of all thirteen value-only `RustStdLib` contracts

The script [externals_arith.py](arith/externals_arith.py) verifies all eight pinned V2-PIN-5 input hashes in `AspisV2` and `AspisV2Prover`, copies every generated `Types.lean` and `Funs.lean` byte-for-byte unchanged, and writes faithful Lean definitions only in the three hand-supplied external files (**measured** via `externals_arith.py --check`):

| File | SHA-256 | Relation to pinned V2-PIN-5 |
|---|---|---|
| `AspisV2/TypesExternal.lean` | `0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910` | Byte-identical to V2-PIN-5 |
| `AspisV2/Types.lean` | `7db8c82121895934b7d630f577accd18ff6ee42b09f02d13e2b0e7b67c39fb61` | Byte-identical to V2-PIN-5 |
| `AspisV2/FunsExternal.lean` | `2be795919b60f4357fdbbdc1fea00da293ffec92e65786d40e78963ec33e8f76` | Defines `Result.is_err` and `Iterator.any.default` |
| `AspisV2/Funs.lean` | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` | Byte-identical to V2-PIN-5 |
| `AspisV2Prover/TypesExternal.lean` | `76903e197ce8443bba34489f435a3cc7cb9cf7f5e9da6681f75b023243ed0f61` | Defines `structure zeroize.Zeroizing (Z : Type _) where val : Z` |
| `AspisV2Prover/Types.lean` | `00040b7f2cbe7e177edb67e1c04bb3f0179045e17b1316f69f7e999b8d465d38` | Byte-identical to V2-PIN-5 |
| `AspisV2Prover/FunsExternal.lean` | `70c994cd7cac00c3ab98fc19a68430e82c930194d39b23132f6622822dd02c7e` | Defines 14 pure stdlib and `zeroize` functions |
| `AspisV2Prover/Funs.lean` | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` | Byte-identical to V2-PIN-5 |

In [ArithStdLib.lean](arith/ArithStdLib.lean), every one of the thirteen value-only contracts is proved unconditionally with zero external axioms (**proved**, verified by `#print axioms` in [axioms.tsv](arith/axioms.tsv)):

| Contract | External symbol(s) defined | Theorem in `ArithStdLib.lean` | `#print axioms` |
|---|---|---|---|
| `ArrayLess` | `Array.Insts.CoreCmpPartialOrdArray.lt` (`arrayLexLt`) | `arrayLess_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `Contains` | `core.ops.range.Range.contains` | `contains_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `Zeroizing` | `zeroize.Zeroizing`, `Zeroizing.{new,deref,as_ref,zeroize}`, `Array.zeroize`, `Blanket.zeroize` | `zeroizing_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `Truncate` | `alloc.vec.Vec.truncate` (`List.take`) | `truncate_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `Clear` | `alloc.vec.Vec.clear` (`Vec.new`) | `clear_proved` | `propext`, `Quot.sound` |
| `IsErr` | `core.result.Result.is_err` (pattern match) | `isErr_proved` | `propext`, `Quot.sound` |
| `Sort32` | `core.slice.Slice.sort_unstable` (`List.mergeSort`) | `sort32_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `Dedup32` | `alloc.vec.Vec.dedup` (`listDedupBy`) | `dedup32_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `Reverse32` | `core.num.U32.reverse_bits` (`reverseBitsBv`) | `reverse32_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `Reverse8` | `core.num.U8.reverse_bits` (`reverseBitsBv`) | `reverse8_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `IteratorAnySpec` | `core.iter.traits.iterator.Iterator.any.default` (`loop`) | `iteratorAny_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `SliceSortUnstableU16Spec` | `core.slice.Slice.sort_unstable` (`List.mergeSort`) | `sliceSortUnstableU16_proved` | `propext`, `Classical.choice`, `Quot.sound` |
| `VecDedupSpec` | `alloc.vec.Vec.dedup` (`listDedupBy`) | `vecDedup16_proved` | `propext`, `Classical.choice`, `Quot.sound` |

No value-only contracts remain unproved, so the candidate list of value-only standard-library rows for the owner is empty.

## Before and after premise lists

In [ArithDecision.lean](arith/ArithDecision.lean) and [ArithBound.lean](arith/ArithBound.lean), the quantifiers, carriers, failure events, and conclusions of `aligned_exact`, `discrepancy_eq_zero`, and `comparison_zero` are unchanged. The 16-field `RustStdLib` hypothesis and separate `large`/`small` hypotheses are replaced by `HonestDeviceAllocations lo hi`, which retains only the three heap-allocation contracts (with `Reserve` tightened from arbitrary-type `2^25` elements to `262,144`-byte `ReserveElemSize`) and the two `SharedLoPoints.new` constructor equations.

| Theorem | Premises before (`ARITH`) | Premises after (`ARITHFIX`) |
|---|---|---|
| `aligned_exact` | `lib : RustStdLib` (13 value-only + `FreshInsert` + `Box27` + broadened `2^25` `Reserve`), `large`, `small`, `valid`, `hfp`, `htrans`, `hbuilt` | `alloc : HonestDeviceAllocations lo hi` (`FreshInsert` + `Box27` + tightened 262,144-byte `Reserve` + `shared_lo_1024` + `shared_lo_256`), `valid`, `hfp`, `htrans`, `hbuilt` |
| `discrepancy_eq_zero` | `lib : RustStdLib`, `large`, `small`, `valid`, `hbuilt`, `hfp`, `htrans` | `alloc : HonestDeviceAllocations lo hi`, `valid`, `hbuilt`, `hfp`, `htrans` |
| `comparison_zero` | `lib : RustStdLib`, `large`, `small`, `valid`, `calls` (`Client.built ∧ Client.linked ∧ Client.stored`), `hfp`, `htrans`, `budget : r ≤ rMax` | `alloc : HonestDeviceAllocations lo hi`, `valid`, `calls` (`Client.built ∧ Client.linked ∧ Client.stored`), `hfp`, `htrans`, `budget : r ≤ rMax` |
| `validate_delivery_carrier_err` | `h : validate_delivery_carrier_w24 ... = .ok (.Err e)` concluding vacuous `(∃ rs, rs = [] ∧ Aborted rs) ∨ ...` | Same hypothesis concluding exact non-vacuous four-branch disjunction (pre-borrow guard failure ∨ `try_borrow_data` error ∨ `inspect15` error ∨ `check15` error on `a_del`) |
| `actualHistory_replay` | `sha`, `spec`, `sdk`, `hist : ActualHistory` (with `PreRollbackCall`), `ok` | Unchanged statement; docstring and `ARITH.md` now state explicitly that `PreRollbackCall` is an assumed premise on failed-transaction syscall logs |

## Before and after `#print axioms` audit

Across `aligned_exact`, `discrepancy_eq_zero`, and `comparison_zero`, the axiom count drops from **36 to 19** (**measured** in [axioms.tsv](arith/axioms.tsv); zero `sorryAx`, zero `ofReduceBool`, zero `trustCompiler`, zero hash-oracle axioms):

- **17 axioms eliminated:** `Array.Insts.CoreCmpPartialOrdArray.lt`, `Array.Insts.ZeroizeZeroize.zeroize`, `alloc.vec.Vec.clear`, `alloc.vec.Vec.dedup`, `alloc.vec.Vec.truncate`, `core.iter.traits.iterator.Iterator.any.default`, `core.num.U32.reverse_bits`, `core.num.U8.reverse_bits`, `core.ops.range.Range.contains`, `core.result.Result.is_err`, `core.slice.Slice.sort_unstable`, `zeroize.Zeroize.Blanket.zeroize`, `zeroize.Zeroizing`, `zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref`, `zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref`, `zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize`, `zeroize.Zeroizing.new`.
- **19 axioms retained:** 3 Lean logical axioms (`propext`, `Classical.choice`, `Quot.sound`), 7 allocation symbols inside `HonestDeviceAllocations` (`alloc.collections.TryReserveError`, `alloc.collections.btree.set.BTreeSet`, `alloc.collections.btree.set.BTreeSet.insert`, `alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default`, `alloc.vec.Vec.into_boxed_slice`, `alloc.vec.Vec.try_reserve_exact`, `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`), and 9 uninvoked `Ord`/`PartialOrd`/`PartialEq`/`Debug` trait-dictionary fields referenced by `AspisV2Prover/Funs.lean` (`Array.Insts.CoreCmpOrd.cmp`, `Array.Insts.CoreCmpPartialOrdArray.partial_cmp`, `Box.Insts.CoreFmtDebug.fmt`, `Pair.Insts.CoreCmpOrd.cmp`, `Pair.Insts.CoreCmpPartialEqPair.eq`, `Pair.Insts.CoreCmpPartialEqPair.ne`, `Pair.Insts.CoreCmpPartialOrdPair.lt`, `Pair.Insts.CoreCmpPartialOrdPair.partial_cmp`, `Slice.Insts.CoreFmtDebug.fmt`).
- **`actualHistory_replay`:** unchanged at 83 axioms (the Solana SDK, verifier adapter, and Pool account primitives listed in [axioms.tsv](arith/axioms.tsv)).

## Build-host compilation receipts and verification

Because [externals_arith.py](arith/externals_arith.py) updates `AspisV2/FunsExternal.lean`, `AspisV2Prover/TypesExternal.lean`, and `AspisV2Prover/FunsExternal.lean` and [stage_geometry.py](arith/stage_geometry.py) restores `prover-refine5`'s tightened `TryReserveExactSpec`, I rebuilt the entire clean dependent V2-PIN-5 cone and all `arith/` modules on `BUILD_HOST` using [cone_arith.py](arith/cone_arith.py) into fresh per-package object directories (no mixed pins on `LEAN_PATH`, no writes into any existing workspace cache), with every Lean invocation inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` running `lake env lean -j1 -M7000 -DElab.async=false` (Lean `v4.36.0-rc2`, source revision `ec5a438f44b` on branch `v2-128-arithfix`).

| Package | Modules compiled | Exit / Swaps | Summed wall (s) | Peak RSS (KiB) | Peak module |
|---|---:|---|---:|---:|---|
| `ext` (`AspisV2` + `AspisV2Prover`) | 8 | 0 / 0 | 106.61 | 4,270,776 | `AspisV2/Funs` |
| `pin5_cone` (namespace-closed PIN-5 cone) | 444 | 0 / 0 | 1,655.09 | 5,800,044 | `Priv3.Priv.P12.Direct` |
| `main_cone` (`f10`, `funds*`) | 22 | 0 / 0 | 72.97 | 3,160,260 | `f10.Writes` |
| `bal` (balanced `B12*` hierarchy) | 102 | 0 / 0 | 550.42 | 6,320,580 | `B12P14Match` |
| `join` (`coupling15` / `Outer15` / `Correspondence15`) | 62 | 0 / 0 | 180.87 | 4,747,916 | `Journal15` |
| `p5b` (`prover-refine5` with tightened `TryReserveExactSpec`) | 29 | 0 / 0 | 1,080.75 | 7,188,968 | `CommitC1C2Refine` |
| `arith` (58 recorded `arith/` + 62 staged `prover7..11` geometry/terminal) | 120 | 0 / 0 | 1,018.02 | 6,832,508 | `ArithOpening` |
| **Full clean build total** | **787** | **0 / 0** | **4,664.73** | **7,188,968** | `p5b/CommitC1C2Refine` |

Recorded `arith/` targets (**measured** in [runs.tsv](arith/runs.tsv)): 58/58 modules (36 hand-written + 22 generated), exit 0, swap 0, summed wall time 650.74 s, peak RSS 6,832,508 KiB (`ArithOpening`), 218 `#print axioms` declarations verified in [axioms.tsv](arith/axioms.tsv) (173 pure-logic, 0 `sorryAx`, 0 `ofReduceBool`, 0 `trustCompiler`).

Verification commands run:

- `bash docs/v2-128/pin_check5.sh .`: 38 passed, 0 failed.
- `bash docs/v2-128/arith/check.sh` (local, without `Funs.lean`): exit 0, 36 hand-written + 21 regenerated = 57/58 SHA-256 verified, `ReplayTagRow` flagged as requiring `--prover-funs`, 218 declarations checked in `axioms.tsv`, 0 forbidden tokens.
- Strict `check.sh` step 3 on `BUILD_HOST` with pinned `AspisV2Prover/Funs.lean` (`6dd16b61...`) and `--strict`: exit 0, 36 hand-written + 22 regenerated = 58/58 (100%) SHA-256 verified, `Contracts7.lean` confirmed to require `ReserveElemSize` and `reserveByteBound` without `2 ^ 25`, `stage_replay.py --check` passed.
- Direct Lean kernel `#check @V2.Prover7.Reserve.reserve_eq` against compiled `ArithBound.olean`: confirmed `ReserveElemSize T sz → ((↑v).length + ↑n) * sz ≤ reserveByteBound`.

All temporary build-host object directories created for this work were deleted after receipt collection; no existing workspace caches or key files were modified.

## Where this comes from

This record covers `docs/v2-128/ARITH.md`, `docs/v2-128/ARITHFIX.md`, and `docs/v2-128/arith/` on branch `v2-128-arithfix` targeting [V2-PIN-5](V2-PIN-5.md) (base Git commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`). The proof and staging changes are recorded in commit `ec5a438f44b`, followed by the documentation commit on the same branch.
