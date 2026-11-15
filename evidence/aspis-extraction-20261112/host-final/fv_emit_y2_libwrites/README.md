# Y2: clean-emission gate (x), positive tests of the translator library's mutable-borrow definitions

Status: target not yet established. A tool record. Nothing here is a proof; a case that evaluates equal to Rust is a
test on the inputs listed, nothing more.

Branch `aspis/y2-libwrites-20261114` (from future-version f8c521f75ed). Host directory
`W/y2` (`W` = `~/project-offloads/future-version-20261111`).

## The specification (the soundness lead's text, accepted by the lead)

> ChunksExactMut::next was a std external at X1 and is now a definition of the 0d21a9ec library, as are the other
> IterMut-yielding adapters the code may reach (IterMut, ChunksExactMut, Zip or Enumerate over IterMut, step_by,
> take, skip). For each one the code actually uses, add one small Rust function that writes through it, emit it with
> the same tool pair, and run it in Lean on a concrete input to show the write is in the result. Exit 0 and a passing
> negative gate say nothing about whether the library definition keeps writes.

One correction to the premise, from the library source (`W/x3/aeneas-src/backends/lean/Aeneas/Std`, the build the
emissions compile against): it has no `ChunksExactMut` and no `chunks_exact_mut`. Its mutable-iterator definitions are
`core.slice.Slice.iter_mut`, `core.slice.iter.IteratorIterMut.next` and
`MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter` (SliceIter.lean). Its generic adapters
(Enumerate, StepBy, Take, Zip, Rev, TakeWhile; Core/Iter.lean) are written against the `Iterator` structure, whose
`next` field has no backward function (`next : Self → Result ((Option Self_Item) × Self)`), so an IterMut cannot be
an instance of it. Neither on-chain emission reaches IterMut or any adapter over it (inventory below).

## 1. Inventory (`y2_inventory.py`, `y2_inventory_all.py`, sources in `emissions.tsv`)

Emissions (read only):

| label | emission | LLBC sha256 | raw Funs.lean sha256 |
|---|---|---|---|
| verifier | X7 run `W/x7/runs/4dceeaab48e/verifier` (sources unchanged at the head 0e08c52c3ca) | 803648b5179548b002886c8cc55a7a9df6cbdfc9eb15a36907835e2896839e5b | 9d3a2bea0ada1bcfe8ba5ed71c436f5b898f4a4202b528b47af3b9e3361e6a22 |
| pool | X7 run `W/x7/runs/4dceeaab48e/pool` | d9deb525d9957353662e27ac942bff653fa8c6fd4863183213d88634812d41ff | 6504610852b86a06f549ac542fd65b438109a1a65294f1220d6faef14e332bd7 |
| client | privacy lead's p2-rb3, `~/project-offloads/codex-pv-aspis-hashfn-20261112/p2-rb3` (8657ba438e3 on 4e8dec876c7; Aeneas exit 1, 182 Lean errors; not the final client emission) | 7319ca27e2ec65cedc698dbcd481ab92b4643045dc6333c021348a7e333fa503 | 6d34c5be6323c009d37a39b4aac11b329c71b566e4bcb7f88f6bd6a9d0d7b2b6 |

Library: `W/x3/aeneas-src/backends/lean` (lean-toolchain, lake-manifest and lakefile checked by hash, the values of
`fv_emit_job.sh`).

Method. Two independent sources, joined:

- LLBC side: every call from a body of an `aspis_*` crate to a function outside them whose Rust signature (read from the
  LLBC, hash-consed types resolved through the type table only) holds `&mut` or a mutable iterator type, with the
  callee signature instantiated with the call's generic types and the callers. Calls through a generic trait clause
  are listed with the trait method (Aspis traits and closure calls are translated with the emission, not library).
- Lean side: every identifier of the raw `Funs.lean` that resolves to a declaration of the library (and not of the
  emission), then the closure over the library's own bodies (a definition calling another, an instance whose field
  is another definition). A reached definition is flagged M1 (its `rust_fun`/`rust_trait_impl` pattern holds `mut`),
  M2 (its Lean result holds a backward function: the translator's form of a returned `&mut`), M3 (it is the library
  form of an LLBC `&mut` call: same method name, same receiver type, same `&mut Self` or not; the builtin forms of
  indexing, `Array/Slice.update` and `Array/Slice.index_mut_usize`, are joined by an explicit alias table),
  M4 (it takes an `FnMut` closure, whose state is a mutable borrow) or M5 (it returns an updated copy of its receiver:
  the translator's form of a taken `&mut self`).

INVENTORY-RESULTS

RESULTS-PLACEHOLDER

## Findings

F1 (reported to the lead as major). `alloc::vec::Vec::insert` at `index == len`. Library text
(`backends/lean/Aeneas/Std/Alloc/Vec.lean`, lines 181-190):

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

Rust's `Vec::insert` panics only when `index > len`; `index == len` appends. The library fails with
`arrayOutOfBounds` there, so the write is not in the Lean result: the emitted function fails where the Rust one
returns. Reaching function: the prover's `aspis_r1_cost_probe::prover::sorted_unique_indices`
(`crates/aspis-r1-cost-probe/src/prover.rs` 507-518 at aspis-next 0e08c52c3ca,
`if at==out.len() || out[at]!=value {out.insert(at,value);}`), emitted in p2-rb3 `Funs.lean` (two calls
`alloc.vec.Vec.insert out «at» value`). Its first insertion is always at index 0 of an empty vector, so its emitted
body fails whenever `begin < end`. Neither on-chain emission reaches `Vec.insert`. Cases c04 and c05. The library is
pinned unpatched, so the remedy is on the source side (for example `push` when `at == out.len()`), in the privacy
lead's scope; not done here.

F2. `core.fmt.Formatter.write_str` keeps no write by construction (`Core/Fmt.lean` 85-89:
`.ok (.Ok (), fmt)`, "TODO: this is a simplistic model"); `debug_struct_field2_finish` and
`debug_tuple_field1_finish` likewise. Reached only from `aspis_core::r0::{impl Debug for Error}::fmt` in the client;
nothing translated reads a formatter's content, so no case can compare it. Listed in `y2_notcovered.tsv`.
