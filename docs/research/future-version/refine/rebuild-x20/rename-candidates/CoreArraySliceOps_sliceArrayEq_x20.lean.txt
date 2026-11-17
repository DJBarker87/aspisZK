import AspisX1.Funs

/-! Contract hypothesis for CoreArraySliceOps (HM-D), verifier trust map
ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv at research 3dbb6b35d88, row
`core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::eq`.
This file declares no axiom. The contract is restricted to the emitted u8
comparison instance, whose Rust equality is ordinary byte equality.

Pinned MIR toolchain: rustc 1.100.0-nightly (923c95cdf 2026-09-16),
nightly-2026-09-17. library/core/src/array/equality.rs:43-67 converts the
slice with as_array::<N>(), returning false on length mismatch and using
array equality otherwise. Source:
https://github.com/rust-lang/rust/blob/923c95cdf/library/core/src/array/equality.rs
-/
namespace AspisContracts.CoreArraySliceOps
open Aeneas Aeneas.Std

/-- Byte slice/array PartialEq returns ordinary list equality, without abort. -/
def sliceArrayEq : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a =
      .ok (decide (s.val = a.val))

#print axioms sliceArrayEq
end AspisContracts.CoreArraySliceOps
