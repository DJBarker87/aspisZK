import AspisX2.Funs

/-! Candidate std instance of CoreOptionResultCombinators (HM-C): the Usize
instance of bool::then_some. This is a value equation with no account or
execution, and precondition none. The pinned nightly-2026-09-17 core source,
library/core/src/bool.rs:36-37, returns Some(t) on true and None on false.
Its SHA256 is 271348257cd1d54b53d0d675ecf165583604f735627e240ac8ba1c9fb2e18118.
Adoption of this additional universal return equation is left to review. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24 : Prop :=
  ∀ (b : Bool) (value : Usize),
    core.bool.Bool.then_some b value = .ok (if b then some value else none)

end AspisX2
