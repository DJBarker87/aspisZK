import I3StdPrepareMap
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem prepared_map_polynomial (mapRow : StdArrayMapPrepareThree19) (input : ThreeQ) (out : ThreePrepared)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ k : Fin 3, absQM31 input[k.val]! = (p k.val).eval x)
    (success : core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier input
      aspis_core.field.PreparedQm31Multiplier.new=ok out) :
    ∀ k : Fin 3, PreparedQ out[k.val]! ((p k.val).eval x) := by
  intro k
  have cq : CanonQM31 input[k.val]! := by
    simpa only [Array.getElem!_Nat_eq] using list_get_preserves _ _ ci k.val
      (by simpa only [Array.property,show (3#usize).val=3 from rfl] using k.isLt)
  have hp := returned_total (prepare_qm31 input[k.val]! cq) (mapRow input out success k)
  rw [ep k] at hp
  exact hp

#print axioms prepared_map_polynomial
end I3
