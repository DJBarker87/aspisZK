import AspisX2.Funs

/-! CoreArraySliceOps / core::array::map, Pool declaration. Same text as `AspisContracts.CoreArraySliceOps.arrayMap` (contracts/CoreArraySliceOps_arrayMap.lean), which is stated for the
verifier emission's `core.array.Array.map` (namespace AspisX1) and so does not apply to the Pool's own constant `AspisX2.core.array.Array.map`. The Pool trust map lists
`core::array::{[T; N]}::map` (used by `plan_pair_forest_checkpoint_accounts_v1`) under the same row CoreArraySliceOps. DRAFT Pool-namespace copy; hypothesis only, never an axiom;
not adopted as a Lean contract file. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreArraySliceOps.mapListPool59 {T F U : Type}
    (inst : core.ops.function.FnMut F T U) : List T → F → Result (List U × F)
  | [], f => .ok ([], f)
  | x::xs, f => do
      let (y,f') ← inst.call_mut f x
      let (ys,f'') ← AspisContracts.CoreArraySliceOps.mapListPool59 inst xs f'
      .ok (y::ys,f'')

def _root_.AspisContracts.CoreArraySliceOps.arrayMapPool59 : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapListPool59 inst a.val f
        Result.ok ys)

end AspisX2
