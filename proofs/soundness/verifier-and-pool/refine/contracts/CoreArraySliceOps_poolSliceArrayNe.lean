import AspisX2.Funs

/-! Pool CoreArraySliceOps (HM-D): slice/array PartialEq::ne, from
ASPIS-POOL-EXTERNALS-TRUST-MAP-d634ff96a62.tsv (research 3dbb6b35d88).
The nightly-2026-09-17 Rust library/core/src/array/equality.rs:43-67
implements length-sensitive element inequality. This contract is only for u8;
it asserts no Aspis parsing or codec property. Pool names are resolved inside
AspisX2, independently of the verifier environment. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreArraySliceOps.poolSliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))

#print axioms AspisContracts.CoreArraySliceOps.poolSliceArrayNe
end AspisX2
