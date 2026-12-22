# Tightening the `Reserve` library contract for V2-PIN-5

The independent audit of the prover and coupling packages ([`AUDIT-PC.md`](AUDIT-PC.md)) noted that the `Reserve` contract in [`Contracts7.lean`](prover7/Contracts7.lean) and the matching `TryReserveExactSpec` definition in [`Prover4Base.lean`](prover-refine5/Prover4Base.lean) asserted that `alloc::vec::Vec::try_reserve_exact` always returns `Ok ((), v)` whenever `v.len() + n ≤ 2^25`, for every element type `T`. On 32-bit targets such as `wasm32`, a slice allocation cannot exceed `isize::MAX` (`2^31 - 1` bytes), so that claim fails as soon as `size_of::<T>() > 64` at `2^25` elements.

This document replaces that element-count bound with a byte bound restricted to the five element types that the V2-PIN-5 prover passes to `Vec::try_reserve_exact`. The smallest power of two covering every call site in the V2-PIN-5 prover translation (`AspisV2Prover/Funs.lean`, SHA-256 prefix `6dd16b61`) is `B = 2^18 = 262,144` bytes (256 KiB), which is smaller than `2^31` by a factor of `8,192`. Target not yet established: tightening `Reserve` removes an unsatisfiable `wasm32` allocation claim while leaving the overall 128-bit security obligations (including full Merkle-tree replay for `Prover14` and the open coupling, wallet, replay, stopping, and publication hypotheses listed in [`AUDIT-PC.md`](AUDIT-PC.md)) unchanged.

## Before and after statements

Previously, [`Prover4Base.lean`](prover-refine5/Prover4Base.lean) stated:

```lean
def TryReserveExactSpec : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize),
    v.val.length + n.val ≤ 2 ^ 25 →
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n =
      Result.ok (core.result.Result.Ok (), v)
```

and [`Contracts7.lean`](prover7/Contracts7.lean) stated the same bound inside `structure Reserve`. The tightened definitions in [`Prover4Base.lean`](prover-refine5/Prover4Base.lean) fix the byte ceiling and enumerate the exact Rust element sizes for the five types reserved by the V2-PIN-5 prover:

```lean
def reserveByteBound : ℕ := 2 ^ 18

inductive ReserveElemSize : Type → ℕ → Prop where
  | u32 : ReserveElemSize U32 4
  | pointM31 : ReserveElemSize (aspis_core.r0.domain.Point aspis_core.field.M31) 8
  | copyLink : ReserveElemSize aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 8
  | quintic : ReserveElemSize aspis_core.field.quintic.Quintic 20
  | block32 : ReserveElemSize (Array U8 32#usize) 32

def TryReserveExactSpec : Prop :=
  ∀ {T : Type} {sz : ℕ} (v : alloc.vec.Vec T) (n : Usize),
    ReserveElemSize T sz →
    (v.val.length + n.val) * sz ≤ reserveByteBound →
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n =
      Result.ok (core.result.Result.Ok (), v)
```

Because `aspis_core.field.M31` is definitionally `Std.U32`, the constructor `ReserveElemSize.u32` covers both `u32` and `M31`. None of the five types contains `usize`, `isize`, or pointers, so the element size and alignment are identical on 32-bit `wasm32` and 64-bit targets. For any type outside `ReserveElemSize`, or any request with `(v.len() + n) * sz > 2^18`, `TryReserveExactSpec` and `Reserve` impose no requirement on `Vec::try_reserve_exact`.

The helper lemma `heap_filled_ok` in [`Prover4Base.lean`](prover-refine5/Prover4Base.lean) now takes `(hsz : ReserveElemSize T sz)` and `(hn : n.val * sz ≤ reserveByteBound)`. In [`Contracts7.lean`](prover7/Contracts7.lean), `Reserve.reserve_eq` uses the identical signature so `V2.Prover7.pinned_iff` continues to relate `Contracts pinned` to `TryReserveExactSpec`. In [`Ops11.lean`](prover11/Ops11.lean), `reserve` is restricted to `Vec PoolV1PairCopyRowLinkV1` with the computable guard `(v.val.length + i.val) * 8 ≤ reserveByteBound`, keeping `Schedule11` decidable without adding `Classical.choice`.

## Element sizes (measured with `rustc 1.94.1`)

We measured the layout of every reserved element type using `rustc 1.94.1` (`core::mem::size_of` and `core::mem::align_of`):

| Element type | Underlying fields | `size_of` (bytes) | `align_of` (bytes) | Max elements within `2^18` bytes |
| --- | --- | ---: | ---: | ---: |
| `u32` | scalar `u32` | 4 | 4 | 65,536 |
| `M31` | newtype over `u32` | 4 | 4 | 65,536 |
| `Point<M31>` | `{ x: M31, y: M31 }` | 8 | 4 | 32,768 |
| `PoolV1PairCopyRowLinkV1` | `{ kind: PoolV1PairCopyRowLinkKindV1, producer_row: u16, consumer_row: u16 }` (`kind` has size 3, align 1) | 8 | 2 | 32,768 |
| `Quintic` | `[M31; 5]` | 20 | 4 | 13,107 |
| `[u8; 32]` | fixed 32-byte array | 32 | 1 | 8,192 |

## Call sites in the V2-PIN-5 prover

Scanning `AspisV2Prover/Funs.lean` (`6dd16b61`) finds exactly two definitions that call `alloc.vec.Vec.try_reserve_exact`: `aspis_core.r0.heap.filled` (line 3752) and `aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1` (line 6522). Expanding every caller of `aspis_core.r0.heap.filled` in `AspisV2Prover/Funs.lean` yields 16 call sites in total, matching the PIN-5 Rust source tree (`f5w24_*.rs` and `pair_forest_hiding.rs`).

| # | Calling function (Rust source) | Lean line (`AspisV2Prover/Funs.lean`) | Element type | `size_of` | Initial `v.len()` | Requested `n` | Max `v.len() + n` | Max bytes |
| ---: | --- | ---: | --- | ---: | ---: | --- | ---: | ---: |
| 1 | `build_pool_v1_pair_forest_copy_row_schedule_v1` (`pair_forest_hiding.rs:170`) | 6522 (direct) | `PoolV1PairCopyRowLinkV1` | 8 | 64 | `3 * 24 = 72` | 136 | 1,088 |
| 2 | `PointWeightsF5W24::new` (`f5w24_weights.rs:171`) | 22419 (`heap::filled`) | `Quintic` | 20 | 0 | 60 | 60 | 1,200 |
| 3 | `decode_f_slice` (`f5w24_verify.rs:244`), called from `read_state_f5_with_slices` (`f5w24_verify.rs:391`) | 23400 (`heap::filled`), callers 23489 and 23680 | `Quintic` | 20 | 0 | `4 * 30 = 120` | 120 | 2,400 |
| 4 | `BlockDomainF5::new` `xy` (`f5w24_prover.rs:263`) | 26780 (`heap::filled`) | `Point<M31>` | 8 | 0 | `len ∈ {256, 1024}` | 1,024 | 8,192 |
| 5 | `BlockDomainF5::new` `lvl_even[0]` (`f5w24_prover.rs:265`) | 26791 (`heap::filled`) | `u32` | 4 | 0 | `len >> 1 ∈ {128, 512}` | 512 | 2,048 |
| 6 | `BlockDomainF5::new` `lvl_even[1]` (`f5w24_prover.rs:266`) | 26800 (`heap::filled`) | `u32` | 4 | 0 | `len >> 2 ∈ {64, 256}` | 256 | 1,024 |
| 7 | `BlockDomainF5::new` `lvl_even[2]` (`f5w24_prover.rs:267`) | 26809 (`heap::filled`) | `u32` | 4 | 0 | `len >> 3 ∈ {32, 128}` | 128 | 512 |
| 8 | `BlockDomainF5::new` `lvl_even[3]` (`f5w24_prover.rs:268`) | 26818 (`heap::filled`) | `u32` | 4 | 0 | `len >> 4 ∈ {16, 64}` | 64 | 256 |
| 9 | `BlockDomainF5::new` `lvl_even[4]` (`f5w24_prover.rs:269`) | 26827 (`heap::filled`) | `u32` | 4 | 0 | `len >> 5 ∈ {8, 32}` | 32 | 128 |
| 10 | `BlockDomainF5::new` `lvl_even[5]` (`f5w24_prover.rs:270`) | 26837 (`heap::filled`) | `u32` | 4 | 0 | `len >> 6 ∈ {4, 16}` | 16 | 64 |
| 11 | `BlockDomainF5::new` `lvl_even[6]` (`f5w24_prover.rs:271`) | 26847 (`heap::filled`) | `u32` | 4 | 0 | `len >> 7 ∈ {2, 8}` | 8 | 32 |
| 12 | `BlockDomainF5::new` `lvl_even[7]` (`f5w24_prover.rs:272`) | 26857 (`heap::filled`) | `u32` | 4 | 0 | `len >> 8 ∈ {1, 4}` | 4 | 16 |
| 13 | `BlockDomainF5::new` `lvl_tmp` (`f5w24_prover.rs:274`) | 26866 (`heap::filled`) | `M31` | 4 | 0 | `len ∈ {256, 1024}` | 1,024 | 4,096 |
| 14 | `commit_c1_f5` `top_leaves` (`f5w24_prover.rs:1032`) | 31405 (`heap::filled`) | `[u8; 32]` | 32 | 0 | `2^21 >> 8 = 8,192` | 8,192 | 262,144 |
| 15 | `commit_c2_f5` `top_leaves` (`f5w24_prover.rs:1151`) | 32266 (`heap::filled`) | `[u8; 32]` | 32 | 0 | `2^21 >> 8 = 8,192` | 8,192 | 262,144 |
| 16 | `commit_folded_g` `top_leaves` (`f5w24_prover.rs:1221`) | 33008 (`heap::filled`) | `[u8; 32]` | 32 | 0 | `2^21 >> 8 = 8,192` | 8,192 | 262,144 |

In site 1, the legacy copy-row schedule contains `127` links, `links_without_private_paths` removes the `63` private-path links (`3 * 21`), and the subsequent loop updates indices in place before reserving `3 * 24 = 72` additional links to reach `136` links (`POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1`). In sites 4 through 13, `BlockDomainF5::new` is called at lines 1037, 1156, 1226, 1299, 1340, and 1392 of `f5w24_prover.rs` with `shared1024.len = 1024` or `SUBTREE_LEAVES = 256`. In sites 14 through 16, `TOP_LEAVES = FIBRE_COUNT >> SUBTREE_BITS = 2^21 >> 8 = 8,192`, so `8,192 * 32 = 262,144 = 2^18` bytes attains `B` with equality. In the Rust source tree, `f5w24_one_tx.rs:407` (`equality_tables_f5`) also calls `heap::filled(64, F::ZERO)` (`64 * 20 = 1,280` bytes), which lives in the verifier crate (`AspisV2/Funs.lean`) rather than `AspisV2Prover/Funs.lean`.

## Verification and receipts (measured)

We staged a fresh V2-PIN-5 Lean source tree using [`port5b/stage.py`](port5b/stage.py) with `--with-prover5`, which verified all `1,209` base modules and all `32` `prover-refine5` modules (zero mismatches after updating [`prover-refine5/compiled.sha256`](prover-refine5/compiled.sha256) for the five edited files). We reused the compiled object directory from the matching V2-PIN-5 `v2-port5b-r2-20261221` build read-only on `LEAN_PATH` and compiled into a fresh `lib/` directory inside one `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scope on `BUILD_HOST` with Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`).

Across all `213` compiled modules (`32` in `prover-refine5`, `compose/Prover`, and `180` across `prover7` through `prover11` plus `Regions14`), every target exited with status `0`, zero swaps, summed wall time `1,699.98 s`, and peak RSS `7,211,476 KiB` (`6.88 GiB`). No log contained `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source SHA-256 prefix | Key theorem (`#print axioms`) |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| `Prover4Base` | 0 | 9.00 | 4,892,100 | 0 | `f49de0d9284c` | `heap_filled_ok` (3 std + 2 ext) |
| `BlockDomainRefine` | 0 | 28.12 | 5,787,728 | 0 | `8c2d807c6ac9` | `block_domain_new_refines` (3 std + 2 ext) |
| `CommitC1C2Refine` | 0 | 90.79 | 7,211,476 | 0 | `725db31c9af7` | `commit_c1_f5_refines`, `commit_c2_f5_refines` (3 std + 6 ext) |
| `CommitFoldedAndOpenRefine` | 0 | 70.00 | 5,965,320 | 0 | `074742fb5d6d` | `commit_folded_g_refines` (3 std + 6 ext) |
| `OpeningAndFoldRefine` | 0 | 49.28 | 5,733,264 | 0 | `ec02c515a652` | `point_weights_new_refines` (3 std + 2 ext) |
| `Prover5End` | 0 | 1.87 | 4,836,804 | 0 | `494768b723e9` | `prove_f5w24_attempt_refines_wire_of_valid` (3 std + 34 ext) |
| `Contracts7` | 0 | 2.03 | 4,767,152 | 0 | `8b7aee7c2e14` | `reference_ok` (3 std + 0 ext); `pinned_iff` (3 std + 31 ext) |
| `End7` | 0 | 1.81 | 4,840,524 | 0 | `6a68a8331975` | `Withdrawal.attempt_layout` (3 std + 34 ext) |
| `Contracts8` | 0 | 1.86 | 4,750,764 | 0 | `1266ebc89681` | `reference_ok` (3 std + 0 ext) |
| `Contracts9` | 0 | 1.73 | 4,747,424 | 0 | `b8b5bd020888` | `reference_ok` (3 std + 0 ext); `pinned_iff` (3 std + 33 ext) |
| `Prefix9` | 0 | 2.03 | 4,796,204 | 0 | `0a6a1ad7f814` | `first_tree` (3 std + 35 ext) |
| `Certificate9` | 0 | 1.98 | 4,896,224 | 0 | `e634026f0f4f` | `certificate` (3 std + 33 ext) |
| `Contracts11` | 0 | 1.81 | 4,751,660 | 0 | `6ec14e17d18d` | `reference_ok` (3 std + 0 ext) |
| `Ops11` | 0 | 1.81 | 4,745,024 | 0 | `94099eafa593` | `reserve_ok` (3 std + 2 ext) |
| `Schedule11` | 0 | 2.53 | 4,757,672 | 0 | `4cc1b39fb210` | schedule simulation (unchanged source) |
| `Rows11` | 0 | 1.85 | 4,792,012 | 0 | `76838175df0e` | `schedule`, `raw` (3 std + 2 ext); `enumeration`, `counts` (3 std + 33 ext) |
| `Regions14` | 0 | 2.23 | 5,051,716 | 0 | `9e314f515a02` | `Opening.decode_last` (3 std + 33 ext) |

The three standard axioms in every row are `propext`, `Classical.choice`, and `Quot.sound`. For `heap_filled_ok`, `block_domain_new_refines`, `point_weights_new_refines`, `reserve_ok`, `Rows11.schedule`, and `Rows11.raw`, the only two external declarations are `alloc.collections.TryReserveError` and `alloc.vec.Vec.try_reserve_exact`.

## Remaining limits

`Reserve` remains an allocator-liveness assumption stating that `Vec::try_reserve_exact` does not return `TryReserveError` on out-of-memory conditions within `2^18` bytes for the five listed element types. `Box27` remains a separate allocator-liveness assumption. We did not recompile `coupling/`, `coupling4/`, or the 89 `Digest14_*` SHA-256 chunk modules in `prover14`; `coupling/Attempt.lean` passes `lib.reserve_eq` through opaquely without inspecting the bound hypothesis.

## Where this comes from

Worktree branch `v2-128-reserve` (base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, V2-PIN-5 `AspisV2Prover/Funs.lean` `6dd16b61`). Modified files: [`prover-refine5/Prover4Base.lean`](prover-refine5/Prover4Base.lean), [`prover-refine5/BlockDomainRefine.lean`](prover-refine5/BlockDomainRefine.lean), [`prover-refine5/OpeningAndFoldRefine.lean`](prover-refine5/OpeningAndFoldRefine.lean), [`prover-refine5/CommitC1C2Refine.lean`](prover-refine5/CommitC1C2Refine.lean), [`prover-refine5/CommitFoldedAndOpenRefine.lean`](prover-refine5/CommitFoldedAndOpenRefine.lean), [`prover-refine5/compiled.sha256`](prover-refine5/compiled.sha256), [`prover7/Contracts7.lean`](prover7/Contracts7.lean), [`prover11/Ops11.lean`](prover11/Ops11.lean), [`prover14/Regions14.lean`](prover14/Regions14.lean), and [`TRUST-V2.md`](TRUST-V2.md).
