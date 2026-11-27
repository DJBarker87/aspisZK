import AspisX2.Funs

/-! Pool CoreOptionResultCombinators (HM-C), research 3dbb6b35d88.
core::result::Result::is_ok_and, pinned emission source reference
/rustc/library/core/src/result.rs:620: Err returns false; Ok calls the supplied
predicate once on the value. This contract specifies the external combinator,
not the Aspis address-check helper that uses it. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.poolIsOkAnd : Prop :=
  ∀ (T E F : Type) (inst : core.ops.function.FnOnce F T Bool)
    (r : core.result.Result T E) (f : F),
    core.result.Result.is_ok_and inst r f =
      match r with
      | .Ok value => inst.call_once f value
      | .Err _ => .ok false

#print axioms AspisContracts.CoreOptionResultCombinators.poolIsOkAnd
end AspisX2
