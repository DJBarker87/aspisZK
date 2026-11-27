import AspisX1.Funs

/-! Contract of the opaque std item, not an Aspis arithmetic assumption.
Trust row: ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv, research 3dbb6b35d88,
alloc::vec::{alloc::vec::Vec<T>}::try_reserve_exact,
AllocatorABICompilerSourceToELF + TrustedStd.

Pinned MIR toolchain nightly-2026-09-17 (923c95cdf):
library/alloc/src/vec/mod.rs:1538-1580. The method delegates to
self.buf.try_reserve_exact(self.len, additional), without changing len or
initialized elements, on either returned Ok or returned Err. The buffer
reservation does not touch the initialized prefix. https://github.com/rust-lang/rust/blob/923c95cdf/library/alloc/src/vec/mod.rs#L1578
https://doc.rust-lang.org/std/vec/struct.Vec.html#method.try_reserve_exact

This is only preservation when the external returns. It does not promise
allocation succeeds or exclude abort. Capacity is absent from the emitted
Vec carrier. -/
open Aeneas Aeneas.Std

namespace AspisX1
/-- A returned reservation preserves the vector's initialized contents,
on both Ok and Err. No assumption of allocation success. -/
def _root_.AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact : Prop :=
  ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit alloc.collections.TryReserveError) (out : alloc.vec.Vec T),
    alloc.vec.Vec.try_reserve_exact A v n = Result.ok (r,out) → out = v
end AspisX1

#print axioms AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact
