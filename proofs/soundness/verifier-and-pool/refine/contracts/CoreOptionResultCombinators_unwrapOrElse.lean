import AspisDig

/-! CoreOptionResultCombinators (HM-C), core::result::Result::unwrap_or_else.
The Ok branch does not call the closure. The Err branch calls it once on the
error, propagating its abort, if any. This is a hypothesis, not an axiom. -/
set_option autoImplicit false
namespace AspisX1
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.unwrapOrElse : Prop :=
  ∀ {T E F : Type} (inst : core.ops.function.FnOnce F E T)
      (r : core.result.Result T E) (f : F),
    core.result.Result.unwrap_or_else inst r f =
      match r with
      | .Ok x => .ok x
      | .Err e => inst.call_once f e

end AspisX1
