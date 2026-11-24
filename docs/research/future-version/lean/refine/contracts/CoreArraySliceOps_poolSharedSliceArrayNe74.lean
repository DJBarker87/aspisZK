import AspisX2.Funs

/-! CoreArraySliceOps (HM-D), shared byte-slice comparison with an array.
Rust core array/equality.rs implements length-sensitive element inequality. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74 : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Shared0Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))

#print axioms AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74
end AspisX2
