import AspisPinnedArithmeticGammaSum0
import AspisPinnedArithmeticGammaSum1
import AspisPinnedArithmeticGammaSum2
import AspisPinnedArithmeticGammaSum3
import AspisPinnedArithmeticGammaSum4
import AspisPinnedArithmeticGammaSum5
import AspisPinnedArithmeticKappaSum
import AspisPinnedOpeningBoundaryArithmetic
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
def PinnedY : Fin 6 → Fin 29 → WideExact := ![GammaSum0Coefficients,GammaSum1Coefficients,GammaSum2Coefficients,GammaSum3Coefficients,GammaSum4Coefficients,GammaSum5Coefficients]
def PinnedGamma : WideExact := (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329)
def PinnedKappa : WideExact := (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710)
def PinnedC0 : WideExact := (word 0 0 0 0 0 0 0 0)
attribute [local irreducible] horner word
theorem PinnedClaimedValue : JointFunctionalBinding.claimedValue PinnedY PinnedC0 PinnedGamma PinnedKappa = KappaSumValue := by
  rw [claimed_value_horner]
  have h (j : Fin 6) : horner PinnedGamma (List.ofFn (PinnedY j)) = ![GammaSum0Value,GammaSum1Value,GammaSum2Value,GammaSum3Value,GammaSum4Value,GammaSum5Value] j := by
    fin_cases j
    · exact GammaSum0Horner
    · exact GammaSum1Horner
    · exact GammaSum2Horner
    · exact GammaSum3Horner
    · exact GammaSum4Horner
    · exact GammaSum5Horner
  simp_rw [h]
  change horner KappaSumPoint (List.ofFn KappaSumCoefficients) = KappaSumValue
  exact KappaSumHorner
theorem FirstBoundaryQuarterCell : (word 0 0 0 0 0 0 0 0) + (word 536870912 0 0 0 0 0 0 0) * (word 116018044 1110049619 2132611052 1170457675 404832017 195049178 1260375072 1092919450) = (word 29004511 1888125140 533152763 1903227154 638078916 1122504118 315093768 1346971686) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (62286713090736128) 29004511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (595953351317782528) 1888125140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1144936840428519424) 533152763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (628384679434649600) 1903227154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (217342534173589504) 638078916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (104716230077710336) 1122504118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (676658714366705664) 315093768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (586756661864038400) 1346971686 2147483647).mpr (by norm_num)
theorem FirstOpeningBoundaryJoin : TwoRoundComparison.boundary
    (OpeningPolynomialView.polynomial Opening0Coefficients) = RoundPairing.quarter *
      JointFunctionalBinding.claimedValue PinnedY PinnedC0 PinnedGamma PinnedKappa := by
  rw [Opening0BoundaryValue,PinnedClaimedValue,QuarterValue]
  have h := FirstBoundaryQuarterCell
  rw [show (word 0 0 0 0 0 0 0 0) = (0 : WideExact) from rfl,zero_add] at h
  exact h.symm
#print axioms PinnedClaimedValue
#print axioms FirstOpeningBoundaryJoin
end AspisRefine.PinnedArithmetic
