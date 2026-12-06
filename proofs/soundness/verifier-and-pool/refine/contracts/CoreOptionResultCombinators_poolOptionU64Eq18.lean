import AspisX2.Funs

/-! CoreOptionResultCombinators HM-C, Option equality at U64. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18 : Prop :=
  ∀ x y : Option U64,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 x y =
      .ok (decide (x = y))
end AspisX2
