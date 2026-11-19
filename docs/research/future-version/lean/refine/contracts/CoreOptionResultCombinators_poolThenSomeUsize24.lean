import AspisX2.Funs

/-! CoreOptionResultCombinators (HM-C), the Usize instance of bool::then_some.
The adopted row says these items are the Rust core/alloc semantics at the
extraction toolchain. This is a value equation, with no account or execution. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24 : Prop :=
  ∀ (b : Bool) (value : Usize),
    core.bool.Bool.then_some b value = .ok (if b then some value else none)

end AspisX2
