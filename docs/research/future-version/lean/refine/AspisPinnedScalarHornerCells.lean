import AspisPinnedArithmeticCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase

/-- A scalar multiplier acts coordinatewise in the fixed tower basis. -/
theorem scalar_horner_cells
    (x c0 c1 c2 c3 c4 c5 c6 c7 a0 a1 a2 a3 a4 a5 a6 a7 z0 z1 z2 z3 z4 z5 z6 z7 : Nat)
    (h0 : (c0 : ZMod AspisCircleGroupOrder.P) + (x : ZMod AspisCircleGroupOrder.P) * a0 = z0)
    (h1 : (c1 : ZMod AspisCircleGroupOrder.P) + (x : ZMod AspisCircleGroupOrder.P) * a1 = z1)
    (h2 : (c2 : ZMod AspisCircleGroupOrder.P) + (x : ZMod AspisCircleGroupOrder.P) * a2 = z2)
    (h3 : (c3 : ZMod AspisCircleGroupOrder.P) + (x : ZMod AspisCircleGroupOrder.P) * a3 = z3)
    (h4 : (c4 : ZMod AspisCircleGroupOrder.P) + (x : ZMod AspisCircleGroupOrder.P) * a4 = z4)
    (h5 : (c5 : ZMod AspisCircleGroupOrder.P) + (x : ZMod AspisCircleGroupOrder.P) * a5 = z5)
    (h6 : (c6 : ZMod AspisCircleGroupOrder.P) + (x : ZMod AspisCircleGroupOrder.P) * a6 = z6)
    (h7 : (c7 : ZMod AspisCircleGroupOrder.P) + (x : ZMod AspisCircleGroupOrder.P) * a7 = z7)
    : word c0 c1 c2 c3 c4 c5 c6 c7 + word x 0 0 0 0 0 0 0 *
      word a0 a1 a2 a3 a4 a5 a6 a7 = word z0 z1 z2 z3 z4 z5 z6 z7 := by
  ext <;> norm_num [word,wideU,qm31R]
  all_goals first
    | exact h0
    | exact h1
    | exact h2
    | exact h3
    | exact h4
    | exact h5
    | exact h6
    | exact h7

#print axioms scalar_horner_cells
end AspisRefine.PinnedArithmetic
