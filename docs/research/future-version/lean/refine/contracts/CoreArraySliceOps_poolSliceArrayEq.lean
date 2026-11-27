import AspisX2.Funs

/-! Pool instance of the existing CoreArraySliceOps (HM-D) row, parallel to
CoreArraySliceOps_poolSliceArrayNe. Rust nightly-2026-09-17,
library/core/src/array/equality.rs:43-67: byte slice/array equality is
length-sensitive byte equality. This contract supplies no dispatch result.
https://github.com/rust-lang/rust/blob/923c95cdf/library/core/src/array/equality.rs
-/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreArraySliceOps.poolSliceArrayEq : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a =
      .ok (decide (s.val = a.val))
end AspisX2
