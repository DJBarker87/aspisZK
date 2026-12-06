import AspisX2.Funs

/-! Pool CoreOptionResultCombinators (HM-C), research 3dbb6b35d88,
core::result::Result::ok. Pinned Rust nightly-2026-09-17 source:
https://github.com/rust-lang/rust/blob/923c95cdf/library/core/src/result.rs#L709-L717
Ok(x) becomes Some(x); Err becomes None. No registry content is asserted. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreOptionResultCombinators.poolResultOk : Prop :=
  ∀ (T E : Type) (r : core.result.Result T E),
    core.result.Result.ok r = .ok (match r with | .Ok x => some x | .Err _ => none)

#print axioms AspisContracts.CoreOptionResultCombinators.poolResultOk
end AspisX2
