import Aeneas.Std.Core.Convert

/-
Backport from Aeneas backends/lean/Aeneas/Std/Core/Convert.lean:113-123,
commit 86158eb2e18944c5225959712efb96bce188f40d.
Upstream text verbatim:
/-- `Result::from_residual` (`FromResidual`): converts an `Err`-residual,
    applying the `From` instance to the error. -/
@[rust_fun
  "core::result::{core::ops::try_trait::FromResidual<core::result::Result<@T, @F>, core::result::Result<core::convert::Infallible, @E>>}::from_residual"]
def core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  (T : Type) {E F : Type} (convertFromInst : core.convert.From F E)
  (r : core.result.Result core.convert.Infallible E) : Std.Result (core.result.Result T F) :=
  match r with
  | .Ok x => x.casesOn
  | .Err e => do
      let v ← convertFromInst.from e
      .ok (.Err v)

The pinned library renamed the empty residual carrier to Never. Only that
carrier spelling is adapted; the match body and error conversion are unchanged.
-/
namespace Aeneas.Std

def core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  (T : Type) {E F : Type} (convertFromInst : core.convert.From F E)
  (r : core.result.Result Never E) : Std.Result (core.result.Result T F) :=
  match r with
  | .Ok x => x.casesOn
  | .Err e => do
      let v ← convertFromInst.from e
      .ok (.Err v)

end Aeneas.Std
