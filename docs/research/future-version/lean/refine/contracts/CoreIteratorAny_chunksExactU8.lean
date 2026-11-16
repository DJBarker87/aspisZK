import AspisX1.Funs

/-! CoreIteratorAny, verifier trust map at research 3dbb6b35d88:
core::iter::traits::iterator::Iterator::any.
Restricted standard-library contract for pure unit-state predicates over the
library's ChunksExact U8 carrier constructed from a valid source slice at width 8. Only predicate calls on actual chunks must be
total; the returned iterator state is left existential because the verdict
caller discards it. No Aspis closure or verifier behaviour is assumed here.

Pinned MIR toolchain nightly-2026-09-17, rustc 923c95cdf:
library/core/src/iter/traits/iterator.rs:2897-2910 implements any via try_fold,
breaking on the first true predicate and otherwise continuing. Checked on host
in that toolchain's installed rust-src (read only).
https://github.com/rust-lang/rust/blob/923c95cdf/library/core/src/iter/traits/iterator.rs
This is a Prop-valued contract, to be supplied explicitly, not a new axiom.
-/
set_option autoImplicit false
namespace AspisX1
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreIteratorAny.chunksExactU8 : Prop :=
  ∀ (ops : core.ops.function.FnMut Unit (Slice U8) Bool)
      (source : Slice U8) (iter : core.slice.iter.ChunksExact U8) (predicate : Slice U8 → Bool),
    core.slice.Slice.chunks_exact source 8#usize = .ok iter →
    (∀ chunk ∈ iter.chunks, ops.call_mut () chunk = .ok (predicate chunk, ())) →
    ∃ next, core.iter.traits.iterator.Iterator.any.default
      (core.iter.traits.iterator.IteratorChunksExact U8) ops iter () =
      .ok (iter.chunks.any predicate, next)

end AspisX1
#print axioms AspisContracts.CoreIteratorAny.chunksExactU8
