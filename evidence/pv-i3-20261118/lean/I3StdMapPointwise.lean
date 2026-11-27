import I3StdMapAddSum
import I3StdPrepareMap
import I3StdValueMap
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

/-- Successful maps with a state-preserving callback return its pointwise results.
The callback may fail. No allocation or universal returningness is asserted. -/
def StdArrayMapPointwise19 : Prop :=
  ∀ {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F)
    (f : T → Result U)
    (_pure : ∀ a, inst.call_mut state a = (do let b ← f a; ok (b,state)))
    (output : Array U n), core.array.Array.map inst input state=ok output →
    ∀ i : Fin n.val, f input[i.val]! =ok output[i.val]!

end I3
