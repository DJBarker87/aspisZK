import SatFields

namespace PTOP.Satisfier

/-- Native interpolation uses the 28 embedded integers 0 through 27. -/
def nodes (i : Fin 28) : F := i.val

theorem nodes_injective : Function.Injective nodes := by
  intro i j h
  have hm : (i.val : FieldInstance54.M31) = (j.val : FieldInstance54.M31) := by
    simpa only [nodes, QuadraticAlgebra.natCast_re] using
      congrArg (fun x : F => x.re.re) h
  have hv := congrArg ZMod.val hm
  have hi : i.val < FieldInstance54.P := by
    have := i.isLt
    change i.val < 2147483647
    omega
  have hj : j.val < FieldInstance54.P := by
    have := j.isLt
    change j.val < 2147483647
    omega
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
  exact Fin.ext hv

#print axioms nodes_injective
end PTOP.Satisfier
