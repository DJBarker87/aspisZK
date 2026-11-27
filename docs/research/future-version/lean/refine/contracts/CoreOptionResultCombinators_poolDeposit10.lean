import AspisX2.Funs

/-! Successful deposit instances of the adopted CoreOptionResultCombinators
row: Rust core Option::unwrap_or_default, Result::is_err, Result::and_then.
Each calls exactly the given trait method when its constructor requires it.
No Aspis source result or execution success is asserted. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.poolDeposit10 : Prop :=
  (∀ (T : Type) (inst : core.default.Default T) (x : Option T),
    core.option.Option.unwrap_or_default inst x =
      match x with | some v => .ok v | none => inst.default) ∧
  (∀ (T E : Type) (r : core.result.Result T E),
    core.result.Result.is_err r = .ok (match r with | .Ok _ => false | .Err _ => true)) ∧
  (∀ (T E U F : Type) (inst : core.ops.function.FnOnce F T (core.result.Result U E))
      (r : core.result.Result T E) (f : F),
    core.result.Result.and_then inst r f =
      match r with | .Ok v => inst.call_once f v | .Err e => .ok (.Err e))

#print axioms AspisContracts.CoreOptionResultCombinators.poolDeposit10
end AspisX2
