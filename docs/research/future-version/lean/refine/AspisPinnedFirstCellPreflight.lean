import AspisPinnedFirstCells
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem first_cell_preflight : (word 1120806679 1105945918 1377623905 1039550567 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1865633615 945347994 1517871896 327029392 0 0 0 0) = (word 2002692414 227267851 1584160579 1481562242 769390838 645162599 361013295 269203581) := by
  exact first_muladd_cells 1120806679 1105945918 1377623905 1039550567 0 0 0 0 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329 1865633615 945347994 1517871896 327029392 0 0 0 0 2002692414 227267851 1584160579 1481562242 769390838 645162599 361013295 269203581
    (by apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr; norm_num)
    (by apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr; norm_num)
    (by apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr; norm_num)
    (by apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr; norm_num)
    (by apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr; norm_num)
    (by apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr; norm_num)
    (by apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr; norm_num)
    (by apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr; norm_num)
#print axioms first_cell_preflight
end AspisRefine.PinnedArithmetic
