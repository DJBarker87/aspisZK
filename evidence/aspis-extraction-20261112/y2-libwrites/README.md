# Y2: clean-emission gate (x), positive tests of the translator library's mutable-borrow definitions

Status: target not yet established. A tool record. Nothing here is a proof; a case that evaluates equal to Rust is a
test on the inputs listed, nothing more. Branch `aspis/y2-libwrites-20261114` (cut from future-version f8c521f75ed).
Host directory `W/y2` (`W` = `~/project-offloads/future-version-20261111`).

## Result in brief (final run r7, attempt `Y2-gate-7`)

- Gate (x) **fails**, and should: two positive cases fail, both on `alloc::vec::Vec::insert` at `index == len`
  (finding F1). The library fails with `arrayOutOfBounds` where Rust appends. The prover's `sorted_unique_indices`
  relies on that insertion. No on-chain emission reaches `Vec.insert`.
- All other 46 positive cases give the Rust result in both emission forms (crate form, built MIR; dependency form,
  optimized MIR). Both whole-crate emissions are clean: Charon exit 0, Aeneas `-abort-on-error` exit 0, and the raw
  output compiles against the native library with zero edits.
- On-chain: every mutable-borrow library definition that the verifier and Pool emissions reach (at 4dceeaab48e, and
  at the head 0e08c52c3ca, whose emitted `Funs.lean` is byte-identical) either has a case that keeps the write
  (outcome (a), 40 definition-case pairs) or takes no mutable borrow, or is a field of a library instance that nothing
  calls (section 4).
- The lead's two items for Y1's rule E2 (section 5):
  - TryFrom `&mut [u64]` to `&mut [u64; 416]`, in the shape of `base_lanes_tight`, is (a) kept: case a12, two inputs,
    both forms.
  - `IntoIterator::into_iter` on IterMut is never called in the emitted Lean. The translator drops the identity
    `into_iter` of a forward `for` loop and walks `IteratorIterMut.next` directly. The write lands: cases e01 to e04
    are (a) kept. ChunksMut has no library definition. `chunks_mut` and `ChunksMut::next` are bodiless std
    externals of this pair. The emitted text gives the written chunk back through `next`'s backward function, but
    the result cannot be evaluated (x13). None of the three emissions reaches `chunks_mut`.
- Adapters over a mutable iterator: none of them loses a write silently. Enumerate, Zip, StepBy, Take and Skip over
  IterMut, `for_each` and `position` with a writing closure, `from_fn` with a closure that writes a captured local,
  a generic by-value walk (x16), and Rev over IterMut are all (c): the zero-edit compile fails (section 6). Silent losses
  (b) were seen only through std externals with no library definition (`Cell::set`, negative control n03).

## 1. The specification, and one correction to its premise

The soundness lead's text, accepted by the lead:

> ChunksExactMut::next was a std external at X1 and is now a definition of the 0d21a9ec library, as are the other
> IterMut-yielding adapters the code may reach (IterMut, ChunksExactMut, Zip or Enumerate over IterMut, step_by,
> take, skip). For each one the code actually uses, add one small Rust function that writes through it, emit it with
> the same tool pair, and run it in Lean on a concrete input to show the write is in the result. Exit 0 and a passing
> negative gate say nothing about whether the library definition keeps writes.

The library the emissions compile against (`W/x3/aeneas-src/backends/lean/Aeneas/Std`) has no `ChunksExactMut`.
In this pair, `chunks_exact_mut` and `ChunksExactMut::next` are still bodiless std externals: case x08 emits both as
axioms. The library's mutable-iterator definitions are `core.slice.Slice.iter_mut`,
`core.slice.iter.IteratorIterMut.next` and `MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter`
(`SliceIter.lean`). Its adapters (Enumerate, StepBy, Take, Zip, Rev, TakeWhile; `Core/Iter.lean`) are written
against the `Iterator` structure, and that structure's `next` returns no backward function
(`next : Self → Result ((Option Self_Item) × Self)`). An IterMut therefore cannot be an instance of it. This agrees
with lane Y1 (`../y1-backfn/`): Iterator.next and DoubleEndedIterator.next_back carry no item give-back, and only
`IteratorIterMut.next` gives an item back. Neither on-chain emission reaches IterMut or any adapter over it.

## 2. Inventory (`y2_inventory.py`, `y2_inventory_all.py`; sources in `emissions.tsv`)

| label | emission (read only) | LLBC sha256 | raw Funs.lean sha256 |
|---|---|---|---|
| verifier | X7 run `W/x7/runs/4dceeaab48e/verifier` | 803648b5179548b002886c8cc55a7a9df6cbdfc9eb15a36907835e2896839e5b | 9d3a2bea0ada1bcfe8ba5ed71c436f5b898f4a4202b528b47af3b9e3361e6a22 |
| pool | X7 run `W/x7/runs/4dceeaab48e/pool` | d9deb525d9957353662e27ac942bff653fa8c6fd4863183213d88634812d41ff | 6504610852b86a06f549ac542fd65b438109a1a65294f1220d6faef14e332bd7 |
| verifier-head | Stream C run `X7-0e08c52c3ca-emit`, `W/sc-x7gates/x7/runs/0e08c52c3ca/verifier` | f678d86801dcdb4e92d4ac06e2c674087447312f2b70ccb920e3ce40c58b81f5 | 9d3a2bea… (identical) |
| pool-head | the same run, `pool` | e9cfa558520a7f4dabfa040ef0375280c0a2925b2670c4b02511b7044453eb18 | 6504610852b8… (identical) |
| client | the privacy lead's p2-rb3, `~/project-offloads/codex-pv-aspis-hashfn-20261112/p2-rb3` (8657ba438e3 on 4e8dec876c7; Aeneas exit 1; 182 Lean errors; not the final client emission) | 7319ca27e2ec65cedc698dbcd481ab92b4643045dc6333c021348a7e333fa503 | 6d34c5be6323c009d37a39b4aac11b329c71b566e4bcb7f88f6bd6a9d0d7b2b6 |

The client emission is read only. To rerun on the re-emission rebased onto 0e08c52c3ca, add a row to
`emissions.tsv` and run the gate again.

Library: `W/x3/aeneas-src/backends/lean`. Its lean-toolchain, lake-manifest and lakefile are checked by hash, with the
values of `fv_emit_job.sh`.

Method. The inventory joins two independent sources:

- LLBC side. Every call from a body of an `aspis_*` crate to a function outside those crates, where the callee's Rust
  signature holds `&mut` or a mutable iterator type in an input or the output. Hash-consed types are resolved through
  the type table only. Each call is recorded with the callee signature instantiated at the call's generic types, and
  with its callers. Calls through a generic trait clause are listed by trait method. Aspis traits and closure calls
  are translated with the emission and are not library definitions.
- Lean side. Every identifier of the raw `Funs.lean` that resolves to a declaration of the library (and not of the
  emission), closed over the library's own bodies.
- Flags. A reached definition is flagged
  - M1 if its `rust_fun` or `rust_trait_impl` pattern holds `mut`;
  - M2 if its Lean result holds a backward function (a returned `&mut`);
  - M3 if it is the library form of an LLBC `&mut` call: the same method, the same receiver type, and the same
    `&mut Self` or not. The builtin indexing forms join through an explicit alias table;
  - M4 if it takes an `FnMut` closure;
  - M5 if it returns an updated copy of its receiver (a taken `&mut self`).
- Coverage. Every flagged definition that the code uses (named directly, or the form of an LLBC call) must be named
  by a positive case, or listed in `y2_notcovered.tsv` with a reason. An LLBC `&mut` call that matches no library
  definition, no external and no Aspis trait must also be listed there. Otherwise coverage fails.

Counts (run r7, `run-r7/inventory/<label>/summary.txt`):

| emission | library declarations named / closure | flagged | LLBC `&mut` callees | unmatched LLBC callees |
|---|---|---|---|---|
| verifier (and verifier-head) | 128 / 218 | 43 | 26 | 0 |
| pool (and pool-head) | 95 / 169 | 27 | 19 | 0 |
| client | 171 / 257 | 53 | 79 | 3 (`Vec::reserve`, whose caller has no emitted declaration; two `Formatter` methods of derived Debug impls) |

The full table, one row per emission and library definition with flags, references and verdict, is in
`run-r7/coverage.tsv`. Section 4 condenses it.

## 3. Tests: method

- Crates (`rust/`). `y2_pos` has one function per used definition, written the way the Aspis code writes: the
  borrow is passed to a helper, and the element types are u8, u32, u64, an M31-like newtype, CM31/QM31-like nested
  structs, arrays of arrays, and `Vec<Vec<u32>>`. Each function takes its input as parameters, so optimized MIR
  cannot fold it, and returns `[u64; 8]`. `y2_neg` holds the negative control. `y2_explore` holds shapes the
  specification or the other lanes name that the Aspis code does not use, or uses only in failing client functions.
  `y2_root` and `y2_rust` are generated by `y2_gen.py` from `y2_cases.tsv`, which lists 69 cases with their inputs.
- Emission (`fv_emit_gate_libwrites.sh`, run inside one `fv_slot.sh` scope). Charon 454586e9 runs with
  `--preset aeneas --mir built --sysroot default`, the program runs' Option/Result includes, toolchain
  nightly-2026-09-17, `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false`, release, and single-threaded rustc. Aeneas
  0d21a9ec runs with `-abort-on-error -max-recdepth 4096` (the tool hashes are checked). There are two forms: the
  crate form (`y2_pos` as the root crate) and the dependency form (`y2_root --start-from crate::root_all --include
  y2_pos`, so `y2_pos` is read from optimized MIR, as the program emissions read the Aspis library crates). The whole
  crate is emitted once per form. If anything fails, each function is also emitted alone. `y2_neg` and `y2_explore`
  are always emitted per function, and `y2_explore` without `-abort-on-error`.
- Compile. The raw output is compiled against the native library with zero edits, by `W/x7/bin/fv_emit_native.sh`
  unchanged.
- Lean result. `lean/<form>.lean` (generated) holds one `#eval` per case of the emitted definition on the case
  input, printing the eight numbers or the failure. The evaluation is compiled, as `#eval` is. There is no kernel
  reduction and no `native_decide`.
- Rust result. `cargo run --release` of `y2_rust` (overflow checks off, as deployed).
- Outcome per case. The lead's classes (from the Y1 input): (a) kept; (b) lost silently, meaning it compiles and
  evaluates to a different value; (c) rejected, by the translator or at the zero-edit compile. Two further classes:
  (b') refused at run time, meaning it compiles but Lean fails where Rust returns; and (n) not evaluable, meaning
  the emission compiles but depends on a bodiless external.

## 4. Results (`run-r7/table.tsv`; outcomes per library definition)

Per case (outcome classes as in section 3; Lean results are the `#eval` output of the emitted definition; "no Funs.olean" means the zero-edit compile failed):

| case | outcome | Rust function | library definitions exercised | Rust result | Lean, crate form | Lean, dependency form / neg fixture |
|---|---|---|---|---|---|---|
| a01-1 | a kept | `a01_array_update` | Array.update | [1, 70, 3, 6, 800, 2, 900, 0] | [1, 70, 3, 6, 800, 2, 900, 0] | [1, 70, 3, 6, 800, 2, 900, 0] |
| a01-2 | a kept | `a01_array_update` | Array.update | [100, 70, 7, 105, 800, 0, 900, 0] | [100, 70, 7, 105, 800, 0, 900, 0] | [100, 70, 7, 105, 800, 0, 900, 0] |
| a02-1 | a kept | `a02_array_index_mut_usize` | Array.index_mut_usize | [10, 60, 7, 2814797012533261, 5629589735014423, 0, 0, 0] | [10, 60, 7, 2814797012533261, 5629589735014423, 0, 0, 0] | [10, 60, 7, 2814797012533261, 5629589735014423, 0, 0, 0] |
| a02-2 | a kept | `a02_array_index_mut_usize` | Array.index_mut_usize | [0, 4294967240, 7, 4295098371, 18446743669982625699, 0, 0, 0] | [0, 4294967240, 7, 4295098371, 18446743669982625699, 0, 0, 0] | [0, 4294967240, 7, 4295098371, 18446743669982625699, 0, 0, 0] |
| a03-1 | a kept | `a03_array_nested` | Array.index_mut_usize, Array.update | [1, 60, 3, 70, 5, 50, 0, 0] | [1, 60, 3, 70, 5, 50, 0, 0] | [1, 60, 3, 70, 5, 50, 0, 0] |
| a03-2 | a kept | `a03_array_nested` | Array.index_mut_usize, Array.update | [255, 60, 9, 70, 0, 50, 0, 0] | [255, 60, 9, 70, 0, 50, 0, 0] | [255, 60, 9, 70, 0, 50, 0, 0] |
| a04-1 | a kept | `a04_array_range_index_mut` | core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.SliceIndexRangeUsizeSlice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice | [1, 9, 8, 4, 33, 6, 21673620452147213, 21673706352803873] | [1, 9, 8, 4, 33, 6, 21673620452147213, 21673706352803873] | [1, 9, 8, 4, 33, 6, 21673620452147213, 21673706352803873] |
| a04-2 | a kept | `a04_array_range_index_mut` | core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.SliceIndexRangeUsizeSlice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice | [1, 9, 8, 0, 33, 0, 21673581796851716, 21673590386917382] | [1, 9, 8, 0, 33, 0, 21673581796851716, 21673590386917382] | [1, 9, 8, 0, 33, 0, 21673581796851716, 21673590386917382] |
| a05-1 | a kept | `a05_slice_range_index_mut` | core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Array.to_slice_mut | [24, 21, 22, 23, 5, 0, 0, 0] | [24, 21, 22, 23, 5, 0, 0, 0] | [24, 21, 22, 23, 5, 0, 0, 0] |
| a05-2 | a kept | `a05_slice_range_index_mut` | core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Array.to_slice_mut | [24, 21, 22, 23, 9, 0, 0, 0] | [24, 21, 22, 23, 9, 0, 0, 0] | [24, 21, 22, 23, 9, 0, 0, 0] |
| a06-1 | a kept | `a06_slice_index_usize` | Slice.update, Slice.index_mut_usize, core.slice.index.Usize.index_mut | [3, 4, 7, 2815033235734541, 5629589729968183, 0, 0, 0] | [3, 4, 7, 2815033235734541, 5629589729968183, 0, 0, 0] | [3, 4, 7, 2815033235734541, 5629589729968183, 0, 0, 0] |
| a06-2 | a kept | `a06_slice_index_usize` | Slice.update, Slice.index_mut_usize, core.slice.index.Usize.index_mut | [3, 252, 7, 1970608305405962, 2251838469046327, 0, 0, 0] | [3, 252, 7, 1970608305405962, 2251838469046327, 0, 0, 0] | [3, 252, 7, 1970608305405962, 2251838469046327, 0, 0, 0] |
| a07-1 | a kept | `a07_array_to_slice_mut` | Array.to_slice_mut | [11, 2, 12, 5, 1000000, 0, 0, 0] | [11, 2, 12, 5, 1000000, 0, 0, 0] | [11, 2, 12, 5, 1000000, 0, 0, 0] |
| a07-2 | a kept | `a07_array_to_slice_mut` | Array.to_slice_mut | [11, 0, 12, 5, 1000000, 0, 0, 0] | [11, 0, 12, 5, 1000000, 0, 0, 0] | [11, 0, 12, 5, 1000000, 0, 0, 0] |
| a08-1 | a kept | `a08_array_as_mut` | Array.Insts.CoreConvertAsMutSlice.as_mut | [1, 44, 3, 0, 0, 0, 0, 0] | [1, 44, 3, 0, 0, 0, 0, 0] | [1, 44, 3, 0, 0, 0, 0, 0] |
| a09-1 | a kept | `a09_try_from_mut` | core.array.TryFromMutArraySlice.try_from | [1, 91, 92, 4, 1, 0, 0, 0] | [1, 91, 92, 4, 1, 0, 0, 0] | [1, 91, 92, 4, 1, 0, 0, 0] |
| a09-2 | a kept | `a09_try_from_mut` | core.array.TryFromMutArraySlice.try_from | [5, 91, 92, 8, 1, 0, 0, 0] | [5, 91, 92, 8, 1, 0, 0, 0] | [5, 91, 92, 8, 1, 0, 0, 0] |
| a10-1 | a kept | `a10_vec_index_mut_deref_mut` | alloc.vec.Vec.index_mut, alloc.vec.Vec.deref_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut | [2, 5, 9, 3, 200, 0, 0, 0] | [2, 5, 9, 3, 200, 0, 0, 0] | [2, 5, 9, 3, 200, 0, 0, 0] |
| a10-2 | a kept | `a10_vec_index_mut_deref_mut` | alloc.vec.Vec.index_mut, alloc.vec.Vec.deref_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut | [1, 5, 9, 3, 0, 0, 0, 0] | [1, 5, 9, 3, 0, 0, 0, 0] | [1, 5, 9, 3, 0, 0, 0, 0] |
| a11-1 | a kept | `a11_split_at_mut` | core.slice.Slice.split_at_mut | [1, 5, 6, 5, 0, 0, 0, 0] | [1, 5, 6, 5, 0, 0, 0, 0] | [1, 5, 6, 5, 0, 0, 0, 0] |
| a11-2 | a kept | `a11_split_at_mut` | core.slice.Slice.split_at_mut | [10, 5, 6, 17, 0, 0, 0, 0] | [10, 5, 6, 17, 0, 0, 0, 0] | [10, 5, 6, 17, 0, 0, 0, 0] |
| a12-1 | a kept | `a12_try_into_u64_416` | core.array.TryFromMutArraySlice.try_from, alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut | [416, 100, 101, 102, 103, 5, 5, 105] | [416, 100, 101, 102, 103, 5, 5, 105] | [416, 100, 101, 102, 103, 5, 5, 105] |
| a12-2 | a kept | `a12_try_into_u64_416` | core.array.TryFromMutArraySlice.try_from, alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut | [416, 18446744073709551615, 0, 1, 2, 0, 0, 18446744073709551615] | [416, 18446744073709551615, 0, 1, 2, 0, 0, 18446744073709551615] | [416, 18446744073709551615, 0, 1, 2, 0, 0, 18446744073709551615] |
| b01-1 | a kept | `b01_copy_from_slice` | core.slice.Slice.copy_from_slice | [1, 8, 9, 4, 2814797012533261, 5629589729968151, 0, 0] | [1, 8, 9, 4, 2814797012533261, 5629589729968151, 0, 0] | [1, 8, 9, 4, 2814797012533261, 5629589729968151, 0, 0] |
| b01-2 | a kept | `b01_copy_from_slice` | core.slice.Slice.copy_from_slice | [0, 255, 254, 0, 281483566841860, 281483566841860, 0, 0] | [0, 255, 254, 0, 281483566841860, 281483566841860, 0, 0] | [0, 255, 254, 0, 281483566841860, 281483566841860, 0, 0] |
| b02-1 | a kept | `b02_fill` | core.slice.Slice.fill | [1, 7, 7, 0, 0, 0, 0, 0] | [1, 7, 7, 0, 0, 0, 0, 0] | [1, 7, 7, 0, 0, 0, 0, 0] |
| b03-1 | a kept | `b03_swap` | core.slice.Slice.swap | [4, 2, 3, 1, 2, 1, 2, 1] | [4, 2, 3, 1, 2, 1, 2, 1] | [4, 2, 3, 1, 2, 1, 2, 1] |
| b03-2 | a kept | `b03_swap` | core.slice.Slice.swap | [1, 0, 0, 9, 2, 1, 0, 9] | [1, 0, 0, 9, 2, 1, 0, 9] | [1, 0, 0, 9, 2, 1, 0, 9] |
| c01-1 | a kept | `c01_vec_push` | alloc.vec.Vec.push | [2, 1, 2, 1, 3, 1, 2, 0] | [2, 1, 2, 1, 3, 1, 2, 0] | [2, 1, 2, 1, 3, 1, 2, 0] |
| c02-1 | a kept | `c02_vec_extend_from_slice` | alloc.vec.Vec.extend_from_slice | [7, 1, 3, 5, 4, 5, 0, 0] | [7, 1, 3, 5, 4, 5, 0, 0] | [7, 1, 3, 5, 4, 5, 0, 0] |
| c03-1 | a kept | `c03_vec_resize` | alloc.vec.Vec.resize | [4, 9, 1, 1, 0, 0, 0, 0] | [4, 9, 1, 1, 0, 0, 0, 0] | [4, 9, 1, 1, 0, 0, 0, 0] |
| c04-1 | b' REFUSED AT RUN TIME (compiles; Lean fails where Rust returns) | `c04_vec_insert` | alloc.vec.Vec.insert | [4, 1, 50, 2, 60, 0, 0, 0] | fail Aeneas.Std.Error.arrayOutOfBounds | fail Aeneas.Std.Error.arrayOutOfBounds |
| c05-1 | b' REFUSED AT RUN TIME (compiles; Lean fails where Rust returns) | `c05_vec_insert_empty` | alloc.vec.Vec.insert | [1, 7, 0, 0, 0, 0, 0, 0] | fail Aeneas.Std.Error.arrayOutOfBounds | fail Aeneas.Std.Error.arrayOutOfBounds |
| d01-1 | a kept | `d01_range_next` | core.iter.range.IteratorRange.next | [1, 4, 7, 10, 0, 0, 0, 0] | [1, 4, 7, 10, 0, 0, 0, 0] | [1, 4, 7, 10, 0, 0, 0, 0] |
| d02-1 | a kept | `d02_range_inclusive_next` | core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next | [1, 12, 13, 14, 0, 0, 0, 0] | [1, 12, 13, 14, 0, 0, 0, 0] | [1, 12, 13, 14, 0, 0, 0, 0] |
| d03-1 | a kept | `d03_step_by_next` | core.iter.adapters.step_by.IteratorStepBy.next, core.iter.adapters.step_by.skipN | [100, 2, 3, 103, 5, 6, 106, 0] | [100, 2, 3, 103, 5, 6, 106, 0] | [100, 2, 3, 103, 5, 6, 106, 0] |
| d04-1 | a kept | `d04_enumerate_chunks_exact` | core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorChunksExact.next, core.slice.iter.IteratorSliceIter.next | [1, 3, 5, 258, 772, 1286, 8, 543] | [1, 3, 5, 258, 772, 1286, 8, 543] | [1, 3, 5, 258, 772, 1286, 8, 543] |
| d05-1 | a kept | `d05_rev_range` | core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next, core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back | [14, 23, 32, 41, 0, 0, 0, 0] | [14, 23, 32, 41, 0, 0, 0, 0] | [14, 23, 32, 41, 0, 0, 0, 0] |
| d07-1 | a kept | `d07_vec_into_iter` | alloc.vec.into_iter.IteratorIntoIter.next, alloc.vec.IntoIteratorVec.into_iter | [8, 10, 12, 0, 0, 0, 0, 3] | [8, 10, 12, 0, 0, 0, 0, 3] | [8, 10, 12, 0, 0, 0, 0, 3] |
| d08-1 | a kept | `d08_zip_shared` | core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next | [1004, 2005, 3006, 0, 0, 0, 0, 0] | [1004, 2005, 3006, 0, 0, 0, 0, 0] | [1004, 2005, 3006, 0, 0, 0, 0, 0] |
| e01-1 | a kept | `e01_iter_mut_u32` | core.slice.Slice.iter_mut, core.slice.iter.IteratorIterMut.next | [3, 6, 9, 0, 0, 0, 0, 0] | [3, 6, 9, 0, 0, 0, 0, 0] | [3, 6, 9, 0, 0, 0, 0, 0] |
| e01-2 | a kept | `e01_iter_mut_u32` | core.slice.Slice.iter_mut, core.slice.iter.IteratorIterMut.next | [0, 300, 4294967293, 0, 0, 0, 0, 0] | [0, 300, 4294967293, 0, 0, 0, 0, 0] | [0, 300, 4294967293, 0, 0, 0, 0, 0] |
| e03-1 | a kept | `e03_iter_mut_struct` | core.slice.Slice.iter_mut, core.slice.iter.IteratorIterMut.next | [2, 3, 4, 0, 0, 0, 0, 0] | [2, 3, 4, 0, 0, 0, 0, 0] | [2, 3, 4, 0, 0, 0, 0, 0] |
| e02-1 | a kept | `e02_mut_array_into_iter` | MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter, core.slice.iter.IteratorIterMut.next | [28428981237907460, 28710460509650949, 0, 0, 0, 0, 0, 0] | [28428981237907460, 28710460509650949, 0, 0, 0, 0, 0, 0] | [28428981237907460, 28710460509650949, 0, 0, 0, 0, 0, 0] |
| e04-1 | a kept | `e04_mut_array_into_iter_u32` | MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter, core.slice.iter.IteratorIterMut.next | [8, 9, 10, 0, 0, 0, 0, 0] | [8, 9, 10, 0, 0, 0, 0, 0] | [8, 9, 10, 0, 0, 0, 0, 0] |
| f01-1 | a kept | `f01_option_take` | core.option.Option.take | [8, 0, 0, 0, 0, 0, 0, 0] | [8, 0, 0, 0, 0, 0, 0, 0] | [8, 0, 0, 0, 0, 0, 0, 0] |
| g01-1 | a kept | `g01_from_fn` | core.array.from_fn | [8, 6, 4, 2, 10, 21, 32, 0] | [8, 6, 4, 2, 10, 21, 32, 0] | [8, 6, 4, 2, 10, 21, 32, 0] |
| g02-1 | a kept | `g02_take_while` | core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next, core.iter.traits.iterator.Iterator.take_while.trait_default | [3, 2, 0, 0, 0, 0, 0, 0] | [3, 2, 0, 0, 0, 0, 0, 0] | [3, 2, 0, 0, 0, 0, 0, 0] |
| n01-1 | c rejected at elaboration (zero-edit compile fails); with the fixture: c rejected at elaboration (zero-edit compile fails) | `n01_rev_iter_mut` | core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next (over IterMut) | [1003, 1002, 1001, 0, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | no Funs.olean (zero-edit compile failed) |
| n02-1 | c rejected at elaboration (zero-edit compile fails); with the fixture: c rejected at elaboration (zero-edit compile fails) | `n02_rev_iter_mut_count` | core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next (over IterMut, no write) | [1, 2, 3, 3, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | no Funs.olean (zero-edit compile failed) |
| n03-1 | n not evaluable (depends on a bodiless external); with the fixture: b LOST SILENTLY (compiles, evaluates to a different value) | `n03_cell_set` | core::cell::Cell::set (std external, evaluation fixture) | [3003, 0, 0, 0, 0, 0, 0, 0] | not evaluable: depends on a bodiless external | [5, 0, 0, 0, 0, 0, 0, 0] |
| n03-2 | n not evaluable (depends on a bodiless external); with the fixture: a kept | `n03_cell_set` | core::cell::Cell::set (std external, evaluation fixture); input equal to the written value | [3003, 0, 0, 0, 0, 0, 0, 0] | not evaluable: depends on a bodiless external | [3003, 0, 0, 0, 0, 0, 0, 0] |
| n04-1 | n not evaluable (depends on a bodiless external); with the fixture: a kept | `n04_cell_no_set` | core::cell::Cell (no write, evaluation fixture) | [5, 0, 0, 0, 0, 0, 0, 0] | not evaluable: depends on a bodiless external | [5, 0, 0, 0, 0, 0, 0, 0] |
| x01-1 | c rejected at elaboration (zero-edit compile fails) | `x01_enumerate_iter_mut` | core.iter.adapters.enumerate.IteratorEnumerate.next over IterMut | [10, 21, 32, 0, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x02-1 | c rejected at elaboration (zero-edit compile fails) | `x02_zip_iter_mut` | core.iter.adapters.zip.Zip...next over IterMut | [11, 22, 33, 0, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x03-1 | c rejected at elaboration (zero-edit compile fails) | `x03_step_by_iter_mut` | core.iter.adapters.step_by.IteratorStepBy.next over IterMut | [0, 2, 0, 4, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x04-1 | c rejected at elaboration (zero-edit compile fails) | `x04_take_iter_mut` | core.iter.adapters.take.IteratorTake.next over IterMut | [9, 9, 3, 0, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x05-1 | c rejected at elaboration (zero-edit compile fails) | `x05_skip_iter_mut` | skip over IterMut | [1, 8, 8, 0, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x06-1 | n not evaluable (depends on a bodiless external) | `x06_mut_vec_into_iter` | IntoIterator for &mut Vec | [6, 7, 0, 0, 0, 0, 0, 0] | not evaluable: depends on a bodiless external | - |
| x07-1 | c rejected at elaboration (zero-edit compile fails) | `x07_from_fn_mut_capture` | core.array.from_fn with a closure writing a captured local | [2, 4, 7, 8, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x08-1 | n not evaluable (depends on a bodiless external) | `x08_chunks_exact_mut` | chunks_exact_mut / ChunksExactMut.next | [2, 2, 4, 4, 0, 0, 0, 0] | not evaluable: depends on a bodiless external | - |
| x09-1 | c rejected at elaboration (zero-edit compile fails) | `x09_vec_iter_mut_enumerate` | Vec deref_mut + iter_mut + Enumerate | [1, 3, 5, 0, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x10-1 | c rejected by the translator | `x10_slice_iter_next_back` | core.slice.iter.IteratorSliceIter.next_back on a local iterator | [3, 1, 2, 2, 0, 0, 0, 0] | not evaluable: sorry body (translator error) | - |
| x11-1 | c rejected at elaboration (zero-edit compile fails) | `x11_iter_mut_two_loops` | iter_mut, two loops in one helper (r2 e01) | [2, 3, 4, 3, 6, 9, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x12-1 | c rejected by the translator (function not emitted) | `x12_zip_local` | Zip over iterators of local arrays (r2 d08) | [1004, 2005, 3006, 0, 0, 0, 0, 0] | LEAN ERROR: Unknown identifier `AspisY2Explore.x12_zip_local` | - |
| x13-1 | n not evaluable (depends on a bodiless external) | `x13_chunks_mut_forward` | IntoIterator::into_iter on ChunksMut, ChunksMut::next (forward for loop) | [3, 2, 5, 4, 7, 6, 0, 0] | not evaluable: depends on a bodiless external | - |
| x14-1 | c rejected at elaboration (zero-edit compile fails) | `x14_for_each_iter_mut` | Iterator::for_each over IterMut with a writing closure | [6, 7, 8, 0, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x15-1 | c rejected at elaboration (zero-edit compile fails) | `x15_position_iter_mut` | Iterator::position over IterMut with a writing closure | [2, 3, 4, 4, 2, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |
| x16-1 | c rejected at elaboration (zero-edit compile fails) | `x16_fwd_generic` | generic by-value forward walk of an Iterator<Item = &mut u32> (IterMut instance) | [4007, 4007, 4007, 0, 0, 0, 0, 0] | no Funs.olean (zero-edit compile failed) | - |

Per library definition (all five emissions; the head rows equal the 4dceeaab48e rows and are left out; "covered" names the cases; "not used" is a field of a library instance with no direct reference and no LLBC call):

| library definition | flags | reached (emission: direct refs or via) | verdict |
|---|---|---|---|
| `alloc.vec.CloneVec.clone` | M5 | client (15 refs) | not a case: `Clone::clone(&self)`: a shared borrow; flagged by M5 only (returns a value of the receiver's type) |
| `alloc.vec.into_iter.IteratorIntoIter.next` | M5+M3 | client (1 refs) | covered: d07 |
| `alloc.vec.Vec.deref_mut` | M1+M3 | verifier (3 refs); client (30 refs) | covered: a10 |
| `alloc.vec.Vec.extend_from_slice` | M5+M3 | verifier (36 refs); pool (4 refs); client (76 refs) | covered: c02 |
| `alloc.vec.Vec.index_mut` | M1+M2+M3 | verifier (6 refs); client (47 refs) | covered: a10, a12 |
| `alloc.vec.Vec.insert` | M5+M3 | client (2 refs) | covered: c04, c05 |
| `alloc.vec.Vec.push` | M5+M3 | verifier (19 refs); pool (23 refs); client (261 refs) | covered: c01 |
| `alloc.vec.Vec.resize` | M5+M3 | verifier (2 refs); client (2 refs) | covered: c03 |
| `alloc::vec::{Vec<T0>}::reserve` | LLBC | client - | not a case: client only: its caller (build_pool_v1_pair_forest_copy_row_schedule_v1 family) has no emitted Lean declaration in p2-rb3 (translator error); no library definition named; recheck on the re-emission |
| `Array.index_mut_usize` | M1+M2+M3 | verifier (52 refs); pool (1 refs); client (18 refs) | covered: a02, a03 |
| `Array.Insts.CoreConvertAsMutSlice.as_mut` | M1+M2 | client via Array.Insts.CoreConvertAsMutSlice | covered: a08 |
| `Array.to_slice_mut` | M1+M3 | verifier (3 refs); pool (3 refs); client (6 refs) | covered: a05, a07 |
| `Array.update` | M5+M3 | verifier (211 refs); pool (97 refs); client (138 refs) | covered: a01, a03 |
| `core.array.Array.index_mut` | M1+M2+M3 | verifier (26 refs); pool (87 refs); client (9 refs) | covered: a04 |
| `core.array.CloneArray.clone` | M5 | verifier via core.clone.CloneArray; pool via core.clone.CloneArray; client (1 refs) | not a case: `Clone::clone(&self)`: a shared borrow; flagged by M5 only |
| `core.array.from_fn` | M4 | verifier (24 refs); pool (1 refs); client (25 refs) | covered: g01 |
| `core.array.TryFromMutArraySlice.try_from` | M1+M2 | verifier (1 refs) | covered: a09, a12 |
| `core.fmt.Formatter.write_str` | M5+M3 | client (17 refs) | not a case: FINDING, see README: the library model drops the write by design (`.ok (.Ok (), fmt)`, "this is a simplistic model"); reached only from aspis_core::r0::{impl Debug for Error}::fmt in the client emission; the formatter's content is not observable through any translated function, so no case can compare it |
| `core.iter.adapters.enumerate.IteratorEnumerate.next` | M5+M3 | verifier (5 refs); pool (9 refs); client (2 refs) | covered: d04 |
| `core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next` | M5+M3 | client (2 refs) | covered: d05 |
| `core.iter.adapters.step_by.IteratorStepBy.next` | M5+M3 | verifier (1 refs); client (1 refs) | covered: d03 |
| `core.iter.adapters.step_by.skipN` | M5 | verifier via core.iter.adapters.step_by.IteratorStepBy.next; client via core.iter.adapters.step_by.IteratorStepBy.next | covered: d03 |
| `core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next` | M4+M5 | client (1 refs) | covered: g02 |
| `core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next` | M5+M3 | client (1 refs) | covered: d08 |
| `core.iter.range.IteratorRange.next` | M5+M3 | verifier (64 refs); pool (6 refs); client (51 refs) | covered: d01 |
| `core.iter.traits.collect.IntoIterator.Blanket.into_iter` | M5 | client via core.iter.traits.collect.IntoIterator.Blanket | not a case: `IntoIterator for I: Iterator`, the identity on an iterator taken by value; flagged by M5 only |
| `core.iter.traits.iterator.Iterator.take_while.trait_default` | M4 | client (8 refs) | covered: g02 |
| `core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back` | M5 | client via core.ops.range.Range.Insts.DoubleEndedIterator | covered: d05 |
| `core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next` | M5+M3 | verifier (2 refs); client (1 refs) | covered: d02 |
| `core.option.Option.take` | M3 | client (2 refs) | covered: f01 |
| `core.slice.index.Slice.index_mut` | M1+M2+M3 | verifier (22 refs); pool (23 refs); client (5 refs) | covered: a05 |
| `core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut` | M1+M2 | verifier via core.slice.index.SliceIndexRangeFromUsizeSlice; pool via core.slice.index.SliceIndexRangeFromUsizeSlice; client via core.slice.index.SliceIndexRangeFromUsizeSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice), no direct reference, no LLBC call |
| `core.slice.index.SliceIndexRangeFromUsizeSlice.get_unchecked_mut` | M1 | verifier via core.slice.index.SliceIndexRangeFromUsizeSlice; pool via core.slice.index.SliceIndexRangeFromUsizeSlice; client via core.slice.index.SliceIndexRangeFromUsizeSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice), no direct reference, no LLBC call |
| `core.slice.index.SliceIndexRangeFromUsizeSlice.index` | M5 | verifier via core.slice.index.SliceIndexRangeFromUsizeSlice; pool via core.slice.index.SliceIndexRangeFromUsizeSlice; client via core.slice.index.SliceIndexRangeFromUsizeSlice | not a case: `Index::index` (shared); flagged by M5 only |
| `core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut` | M1+M2+M5+M3 | verifier via core.slice.index.SliceIndexRangeFromUsizeSlice; pool via core.slice.index.SliceIndexRangeFromUsizeSlice; client via core.slice.index.SliceIndexRangeFromUsizeSlice | covered: a04, a05 |
| `core.slice.index.SliceIndexRangeFullSlice.get_mut` | M1+M2 | verifier via core.slice.index.SliceIndexRangeFullSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexRangeFullSlice), no direct reference, no LLBC call |
| `core.slice.index.SliceIndexRangeFullSlice.get_unchecked_mut` | M1 | verifier via core.slice.index.SliceIndexRangeFullSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexRangeFullSlice), no direct reference, no LLBC call |
| `core.slice.index.SliceIndexRangeFullSlice.index_mut` | M1+M2 | verifier via core.slice.index.SliceIndexRangeFullSlice | covered: a10, a12 |
| `core.slice.index.SliceIndexRangeToUsizeSlice.get_mut` | M1+M2 | verifier via core.slice.index.SliceIndexRangeToUsizeSlice; pool via core.slice.index.SliceIndexRangeToUsizeSlice; client via core.slice.index.SliceIndexRangeToUsizeSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice), no direct reference, no LLBC call |
| `core.slice.index.SliceIndexRangeToUsizeSlice.get_unchecked_mut` | M1 | verifier via core.slice.index.SliceIndexRangeToUsizeSlice; pool via core.slice.index.SliceIndexRangeToUsizeSlice; client via core.slice.index.SliceIndexRangeToUsizeSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice), no direct reference, no LLBC call |
| `core.slice.index.SliceIndexRangeToUsizeSlice.index_mut` | M1+M2 | verifier via core.slice.index.SliceIndexRangeToUsizeSlice; pool via core.slice.index.SliceIndexRangeToUsizeSlice; client via core.slice.index.SliceIndexRangeToUsizeSlice | covered: a04, a05 |
| `core.slice.index.SliceIndexRangeUsizeSlice.get_mut` | M1+M2 | verifier via core.slice.index.SliceIndexRangeUsizeSlice; pool via core.slice.index.SliceIndexRangeUsizeSlice; client via core.slice.index.SliceIndexRangeUsizeSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice), no direct reference, no LLBC call |
| `core.slice.index.SliceIndexRangeUsizeSlice.get_unchecked_mut` | M1 | verifier via core.slice.index.SliceIndexRangeUsizeSlice; pool via core.slice.index.SliceIndexRangeUsizeSlice; client via core.slice.index.SliceIndexRangeUsizeSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice), no direct reference, no LLBC call |
| `core.slice.index.SliceIndexRangeUsizeSlice.index_mut` | M1+M2 | verifier via core.slice.index.SliceIndexRangeUsizeSlice; pool via core.slice.index.SliceIndexRangeUsizeSlice; client via core.slice.index.SliceIndexRangeUsizeSlice | covered: a04, a05 |
| `core.slice.index.Usize.get_mut` | M1+M2 | verifier via core.slice.index.SliceIndexUsizeSlice; client via core.slice.index.SliceIndexUsizeSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexUsizeSlice), no direct reference, no LLBC call |
| `core.slice.index.Usize.get_unchecked_mut` | M1 | verifier via core.slice.index.SliceIndexUsizeSlice; client via core.slice.index.SliceIndexUsizeSlice | not used: a field of a library instance (via Aeneas.Std.core.slice.index.SliceIndexUsizeSlice), no direct reference, no LLBC call |
| `core.slice.index.Usize.index_mut` | M1+M2+M3 | verifier via core.slice.index.SliceIndexUsizeSlice; client via core.slice.index.SliceIndexUsizeSlice | covered: a06 |
| `core.slice.iter.IteratorChunksExact.next` | M5+M3 | verifier (2 refs); client (1 refs) | covered: d04 |
| `core.slice.iter.IteratorIterMut.next` | M1+M2+M5+M3 | client (2 refs) | covered: e01, e02, e03, e04 |
| `core.slice.iter.IteratorSliceIter.next` | M5+M3 | verifier (5 refs); pool via core.iter.traits.iterator.IteratorSliceIter; client (7 refs) | covered: d04 |
| `core.slice.iter.IteratorSliceIter.next_back` | M5 | client (1 refs) | not a case: client only: named only as the next_back field of the emitted DoubleEndedIterator impl for slice Iter; the LLBC has no call of it (the client's only Rev is over Range, case d05); `it.next_back()` on a local slice iterator is rejected by Aeneas (Unimplemented, exploratory case x10) |
| `core.slice.Slice.copy_from_slice` | M5+M3 | verifier (44 refs); pool (107 refs); client (19 refs) | covered: a04, b01 |
| `core.slice.Slice.fill` | M5+M3 | verifier (3 refs); pool (3 refs) | covered: b02 |
| `core.slice.Slice.iter_mut` | M1+M2+M3 | client (1 refs) | covered: e01, e03 |
| `core.slice.Slice.split_at` | M5 | pool (1 refs) | not a case: `split_at(&self)`: a shared borrow; flagged by M5 only (its result tuple holds the receiver's type) |
| `core.slice.Slice.split_at_mut` | M1+M2+M5+M3 | verifier (1 refs) | covered: a11 |
| `core.slice.Slice.swap` | M5+M3 | verifier (1 refs); client (1 refs) | covered: b03 |
| `core::fmt::{Formatter}::debug_struct_field2_finish` | LLBC | client - | not a case: client only: derived Debug impls; no emitted Lean declaration calls it in p2-rb3; the library model returns the formatter unchanged like write_str |
| `core::fmt::{Formatter}::debug_tuple_field1_finish` | LLBC | client - | not a case: client only: derived Debug impls; no emitted Lean declaration calls it in p2-rb3; the library model returns the formatter unchanged like write_str |
| `lift` | M5 | verifier (1613 refs); pool (924 refs); client (1670 refs) | not a case: `lift x = ok x`: the identity lift of a pure value; flagged by M5 only (its result type is its argument type); no borrow |
| `MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter` | M1+M2+M3 | client (1 refs) | covered: e02, e04 |
| `Slice.index_mut_usize` | M1+M2+M3 | verifier via core.slice.index.Usize.index_mut; client (1 refs) | covered: a06 |
| `Slice.update` | M5+M3 | verifier (5 refs); pool (11 refs); client (12 refs) | covered: a06 |

## 5. The lead's two items for Y1's rule E2

(a) `<&mut [u64; 416]>::try_from(&mut [u64])`, the shape of the verifier's `base_lanes_tight` (`one_tx.rs` 483-490
at 0e08c52c3ca: `Vec<u64>` of 416, `(&mut acc[..]).try_into()`, the array reference passed to a helper that writes
through it). Case a12 (`y2_pos::a12_try_into_u64_416`) writes `acc[0]`, `acc[415]` and, in a loop, `acc[1..4]`
through the array reference. Inputs are `[5, 100]` and `[0, u64::MAX]`; the second wraps at `acc[1]`, as the deployed
build does with overflow checks off. The emitted Lean is `alloc.vec.Vec.index_mut (SliceIndexRangeFullSlice U64) v ()`
then `core.array.TryFromMutArraySlice.try_from 416#usize s`, the same calls as the verifier emission (its Funs.lean
lines 8005-8009). Both forms evaluate equal to Rust. **Kept (a).**

(b) `IntoIterator::into_iter` on IterMut and ChunksMut in forward `for` loops.
- IterMut: the emitted Lean of `for e in t.iter_mut() { .. }` is `core.slice.Slice.iter_mut t`, then a loop over
  `core.slice.iter.IteratorIterMut.next` with its backward function, then the slice's backward function. No
  `into_iter` occurs: the translator drops the identity `into_iter` of an iterator, and the library's
  `IntoIterator.Blanket.into_iter` is not referenced by these loops. Cases e01 (u32, two inputs), e03 (M31-like
  struct), and e02 and e04 (`for e in &mut array`, through
  `MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter`): **kept (a)** in both forms.
- ChunksMut: `core.slice.Slice.chunks_mut` and
  `core.slice.iter.ChunksMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next` are axioms in the emission's
  `FunsExternal_Template.lean` (case x13), not library definitions. The emitted loop gives the written chunk back
  through `next`'s backward function (`next_back cm (some s)`), so the write is in the text, but nothing can be
  evaluated: **(n) not evaluable**. No `into_iter` occurs here either. None of the five emissions reaches
  `chunks_mut`; the inventory has no such call.

## 6. Adapters and other shapes: kept, lost silently, or rejected

Compared with the privacy lead's table (REVIEW.md section H.3, branch codex/pv-aspis-rev2b-20261112, commit
d56f70c663e). That table reads emitted Lean that was not compiled; this one compiles and evaluates.

| shape | case | outcome here | privacy lead (H.3) | agree? |
|---|---|---|---|---|
| `iter_mut()` forward | e01, e03 | (a) kept | `r_fwd_iter_mut`: write kept | yes |
| `for e in &mut array` | e02, e04 | (a) kept | (not in H.3) | - |
| two `iter_mut()` loops in one helper | x11 | (c) rejected at the compile: Aeneas emits loop 0 returning only the back function, and the caller applies the slice's back function to it | (not in H.3) | - |
| `iter_mut().enumerate()` (client `Weights::materialize`), also over `Vec::iter_mut` | x01, x09 | (c) rejected at the compile (the IterMut `Iterator` instance does not type-check) | `t_ad_enumerate`: write in the text, Lean error on reading | yes |
| `iter_mut().zip(..)` | x02 | (c) rejected at the compile (`zip` is not a field of the library's `Iterator`) | `t_ad_zip_first/second`: same | yes |
| `iter_mut().step_by(2)`, `.take(2)`, `.skip(1)` | x03, x04, x05 | (c) rejected at the compile | `t_ad_step_by/take/skip`: same | yes |
| `iter_mut().rev()` | n01 (and n02, without the write) | (c) rejected at the compile (`rev` is not a field of `Iterator`; type mismatch) | `r_rev_iter_mut` and the other Rev shapes: write dropped at translation, no error; Lean fails on reading | yes: dropped in the text, and the zero-edit compile fails |
| `iter_mut().for_each(\|x\| ..)` | x14 | (c) rejected at the compile (the closure's FnOnce/FnMut instances do not type-check) | `x_for_each_fwd`: write not modelled, no warning (not compiled) | differs in kind; here it does not elaborate, so it is not silent |
| `iter_mut().position(\|x\| { *x += 1; .. })` | x15 | (c) rejected at the compile (same closure instances) | `x_rposition` (rposition): write not modelled | the closest shape tested here is rejected, not silent; rposition, nth_back, rfold, last, find not tested |
| generic by-value forward walk, `I: Iterator<Item = &mut u32>` | x16 | (c) rejected at the compile: the write is dropped in the emitted text (4007 does not occur; the generic loop matches `some _`), and the compile fails (the IterMut `Iterator` instance; the caller passes `Unit` to `iter_mut`'s backward function) | `x_fwd_generic`: write dropped, no error and no warning (not compiled) | yes on the text; compiled, it does not elaborate, so it is not silent |
| `chunks_mut(2)` forward | x13 | (n): chunks_mut and ChunksMut::next are std axioms; the write is in the text | `n_fwd_chunks_mut`: write kept (in the text) | yes on the text; not evaluable |
| `chunks_exact_mut(2)` forward | x08 | (n): both are std axioms | (not in H.3) | - |
| `for x in &mut vec` | x06 | (n): `MutAVec ... into_iter` is a std axiom | (not in H.3) | - |
| `from_fn` with a closure writing a captured local (opening::points_from_alphas before its rewrite) | x07 | (c) rejected at the compile (the closure's FnOnce instance does not type-check) | (not in H.3) | - |
| `iter().zip(iter())` on local arrays | x12 | (c) rejected by the translator (Unimplemented; the function is not emitted) | `n_ad_zip`: read only, translated | differs: the shape here borrows two local arrays, theirs takes slices. With the slices passed to a helper (d08) it translates and is kept |
| `it.next_back()` on a local slice iterator | x10 | (c) rejected by the translator (Unimplemented; `sorry` body) | `w_next_back` (on IterMut): write kept | different shapes |
| `Cell::set` | n03 | compiles with zero edits; not evaluable (axioms); with the evaluation fixture: **(b) lost silently** | `c_cell_set`: cell write lost, no warning | yes |
| RefMut writes, raw-pointer writes, thread-local writes | - | not tested here (std externals; gate (iv') and lane Y1 cover them) | lost, no warning, or rejected | - |

Only (b) is dangerous. In these runs, (b) occurs only through a std external with no library definition
(`Cell::set`). One library definition gives (b'): `Vec.insert` (F1).

## 7. Negative control (`rust/y2_neg`)

- n01, `for x in a.iter_mut().rev() { *x = .. }` (the specification's example): Rust gives [1003, 1002, 1001].
  Lean gives no value, because the zero-edit compile fails with 10 errors (`rev` is not a field of structure
  `core.iter.traits.iterator.Iterator`; type mismatches in the emitted IterMut instances). The check fires, but on
  the shape's compile failure, not on a different value. n02 (the same loop without the write) also fails to
  compile. With the native library, this lost-write shape is already caught by the zero-edit compile condition.
- n03, `Cell::set` through a helper (the privacy lead's `c_cell_set`): Charon 0, Aeneas 0, zero-edit compile
  0 errors. The case is not evaluable, because `Cell` and `Cell::new/get/set` are bodiless externals. The
  evaluation fixture (`y2_neg_fixture.py`) replaces only those externals in the templates: a cell is its value,
  new and get are the identity, and set returns Unit. The emitted Types.lean and Funs.lean are byte-identical to
  the raw output, which the script asserts. Because the emitted call of `Cell::set` returns Unit and no cell, no
  definition of set can bring the write back. With the fixture, Lean gives [5] where Rust gives [3003]: **the
  check fires on a different value**. Two controls: n03-2 (input 3003, equal to the written value) gives equal
  results, which shows a test can only see writes that change the value; n04 (the cell without the write) gives
  equal results.
- c04 and c05 are a second, unplanted detection: an evaluated Lean result (`fail arrayOutOfBounds`) differs from
  Rust's on a library write (F1).

## 8. Findings

F1 (major, a library definition does not perform a write the prover relies on). `alloc::vec::Vec::insert` at
`index == len`. Library text (`backends/lean/Aeneas/Std/Alloc/Vec.lean` 181-190):

```lean
@[expose, rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::insert" (keepParams := [true, false])]
def Vec.insert {α : Type u} (v: Vec α) (i: Usize) (x: α) : Result (Vec α) :=
  if i.val < v.length then
    if h : v.length < Usize.max then
      ok (.from (v.val.insertIdx i x)
        (List.length_insertIdx_le_succ.trans (Nat.succ_le_of_lt h)))
    else
      fail maximumSizeExceeded
  else
    fail arrayOutOfBounds
```

- Rust's `Vec::insert` panics only when `index > len`; `index == len` appends. The library fails with
  `arrayOutOfBounds` there. Case c04 inserts in the middle and then at `len`; Rust gives [4, 1, 50, 2, 60]. Case c05
  inserts at 0 into an empty vector; Rust gives [1, 7]. Lean gives `fail Aeneas.Std.Error.arrayOutOfBounds` for
  both, in both forms.
- Reaching function: the prover's `aspis_r1_cost_probe::prover::sorted_unique_indices` (`prover.rs` 507-518 at
  aspis-next 0e08c52c3ca: `if at==out.len() || out[at]!=value {out.insert(at,value);}`), emitted in p2-rb3
  `Funs.lean` (two calls, `alloc.vec.Vec.insert out «at» value`). Its first insertion is always at index 0 of an
  empty vector, so its emitted body fails whenever `begin < end`.
- Neither on-chain emission reaches `Vec.insert`.
- The compile does not catch this. The library is pinned unpatched, so the remedy is on the source side (for
  example `push` when `at == out.len()`), in the privacy lead's scope. Not done here.

F2. `core.fmt.Formatter.write_str` keeps no write by construction (`Core/Fmt.lean` 85-89: `.ok (.Ok (), fmt)`, with
the comment "TODO: this is a simplistic model"); `debug_struct_field2_finish` and `debug_tuple_field1_finish`
likewise. They are reached only from `aspis_core::r0::{impl Debug for Error}::fmt` in the client. Nothing translated
reads a formatter's content, so no case can compare it. Listed in `y2_notcovered.tsv`.

F3. Translator outcomes seen on the way. These are not library defects, and all are loud:
- two `iter_mut()` loops in one helper emit an ill-typed caller (x11);
- `it.next_back()` on a local slice iterator, and `zip` over iterators of two local arrays, hit Aeneas
  "Unimplemented" (x10, x12);
- an `i32` shift amount (`x << 48`) has no form in the library (this is the known u32 rewrite rule; it was hit by
  this lane's own helper in run r2 and fixed in the test code).

## 9. Runs and receipts (`receipts/`)

| attempt | source | exit | wall | peak RSS kB | cgroup peak B | swap / oom | what it showed |
|---|---|---|---|---|---|---|---|
| Y2-gate-1 | src-1 | 1 | 0:55.82 | 1,507,768 | 865,280,000 | 0 / 0 | Aeneas Unimplemented on the shared `next_back` shape (moved to x10); a failing Funs blocks every `#eval` of its emission, so per-function emission was added |
| Y2-gate-2 | src-2 | 1 | 13:15.12 | 2,705,232 | 982,237,184 | 0 / 0 | per-function fallback; F1 first seen; the i32 shift in the helper; zip on local arrays (moved to x12); two-loop iter_mut (moved to x11) |
| Y2-gate-3 | src-3 | 1 | 5:34.06 | 2,705,248 | 935,903,232 | 0 / 0 | both whole emissions clean; 44 of 46 positive cases equal; F1 |
| Y2-gate-4 | src-4 | 1 | 5:22.11 | 2,718,824 | 851,410,944 | 0 / 0 | the same, with the on-chain line and the outcome column |
| Y2-gate-5 | src-5 | 1 | 4:06.61 | 2,709,020 | 918,728,704 | 0 / 0 | a12 (u64, 416) kept; the Rust printer stopped at x13 (index out of bounds in the test's own input) |
| Y2-gate-6 | src-6 | 1 | 4:10.37 | 2,709,680 | 832,851,968 | 0 / 0 | superseded (the same x13 input fault); launched before the fault was seen |
| Y2-gate-7 | src-7 | 1 | 5:15.62 | 2,709,848 | 914,837,504 | 0 / 0 | final run; all results above |

Every job ran in one `fv_slot.sh` scope (MemoryHigh 6G, MemoryMax 8G, no swap). Exit 1 is the gate's own FAIL (F1),
not a tool failure. Inputs: `run-r7/inputs.sha256` lists the sources of the run; the hash of the transferred tree
was compared on both sides (ed3d0f66691d996bb9b9fa107d1c7eb6071a212e704e85a6dec24f9d0380a61f for src-7);
`run-r7/tools.tsv` gives the tool and library hashes, and `run-r7/llbc.sha256` the hashes of the emitted LLBCs.

## 10. Files

- `fv_emit_gate_libwrites.sh`: the host gate. Usage: `bash fv_emit_gate_libwrites.sh <copy of this directory>
  <label>` inside `fv_slot.sh`.
- `y2_inventory.py`, `y2_inventory_all.py`: the inventory and the coverage check.
- `y2_gen.py`: generates the Rust printer, the dependency root and the Lean test files from `y2_cases.tsv`.
- `y2_compare.py`: the result table and the gate lines.
- `y2_neg_fixture.py`: the negative control's evaluation fixture.
- Data: `y2_cases.tsv` (cases and inputs), `y2_notcovered.tsv` (rows with no case, with reasons), `emissions.tsv`
  (the inventory's sources).
- `rust/`: the crates. `rust/y2_rust/src/main.rs` and `rust/y2_root/src/lib.rs` are generated.
- `run-r7/`, the final run's outputs:
  - `table.tsv`, `emissions.tsv` (each emission's outcome), `coverage.tsv`, `gate.txt`, `steps.tsv`, `rust.out`;
  - `inventory/<label>/` (inventory, LLBC calls, library references, summary);
  - `lean/` (the generated test files);
  - `<form>/<whole|fn-*>/` (the raw emitted Lean, Aeneas errors, zero-edit compile records, test logs).
  The `native/src` copies, the oleans and the LLBCs are not copied; the hashes of the LLBCs are.

## 11. Not done

- The privacy lead's remaining std-walk shapes (rposition, nth_back, rfold, last, find) and the RefMut and
  raw-pointer writes were not run. They go through std externals, not library definitions.
- The client re-emission on 0e08c52c3ca does not exist yet. When it does, add it to `emissions.tsv` and rerun.
- F1 is not fixed. It needs a source change on the prover side.
- No kernel-checked evaluation (`decide`/`rfl`) was attempted: the loops are `partial_fixpoint` definitions.
