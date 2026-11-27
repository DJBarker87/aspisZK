import AspisX1.Funs

/-! Contract hypothesis for CoreArraySliceOps (HM-D), verifier trust map
ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv at research 3dbb6b35d88, row
`core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::ne`.
No axiom is declared. Only the concrete emitted u8 comparison is specified.

Pinned MIR toolchain: rustc 1.100.0-nightly (923c95cdf 2026-09-16),
nightly-2026-09-17. library/core/src/array/equality.rs:43-67 implements ne
by returning true for a length mismatch and array inequality otherwise.
https://github.com/rust-lang/rust/blob/923c95cdf/library/core/src/array/equality.rs
-/
namespace AspisX1
open Aeneas Aeneas.Std

/-- Byte slice/array PartialEq::ne returns list inequality, without abort. -/
def _root_.AspisContracts.CoreArraySliceOps.sliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))

#print axioms AspisContracts.CoreArraySliceOps.sliceArrayNe
end AspisX1
