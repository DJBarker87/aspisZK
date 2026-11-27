import AspisDig

/-! CoreArraySliceOps / core::array::map. The stateful closure is called in
increasing index order; the output has that same order. Result failures are
closure aborts, not Rust Result values. The discarded final closure is owned
by map. Contract hypothesis only, never an axiom. -/
set_option autoImplicit false
namespace AspisX1
open Aeneas Aeneas.Std

/-- Sequential FnMut semantics, retaining state between elements. -/
def _root_.AspisContracts.CoreArraySliceOps.mapList {T F U : Type}
    (inst : core.ops.function.FnMut F T U) : List T → F → Result (List U × F)
  | [], f => .ok ([], f)
  | x::xs, f => do
      let (y,f') ← inst.call_mut f x
      let (ys,f'') ← AspisContracts.CoreArraySliceOps.mapList inst xs f'
      .ok (y::ys,f'')

def _root_.AspisContracts.CoreArraySliceOps.arrayMap : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapList inst a.val f
        Result.ok ys)

end AspisX1
