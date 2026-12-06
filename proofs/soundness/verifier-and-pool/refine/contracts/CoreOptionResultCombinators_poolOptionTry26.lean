import AspisX2.Funs

/-! Candidate std instance of CoreOptionResultCombinators (HM-C): the `?` operator on
`Option`, i.e. `Try::branch` and `FromResidual<Option<!>>::from_residual`. These are value
equations with no account or execution, and precondition none. The pinned core source,
library/core/src/option.rs lines 2875 and 2889 (as cited by the pool emission), returns
`Continue(v)` for `Some(v)`, `Break(None)` for `None`, and `None` from the residual.
The pool emission leaves both as opaque externals; the delivery-carrier byte model (round 5)
needs them to evaluate `sysvar_u16_v1` and `sysvar_instruction_ranges_v1`.
Adoption of this additional universal return equation is left to review. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.poolOptionTry26 : Prop :=
  (∀ (T : Type) (x : Option T), core.option.Option.Insts.CoreOpsTry_traitTry.branch x =
    .ok (match x with
      | some v => core.ops.control_flow.ControlFlow.Continue v
      | none => core.ops.control_flow.ControlFlow.Break none)) ∧
  (∀ (T : Type) (r : Option Never),
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r = .ok none)

end AspisX2
