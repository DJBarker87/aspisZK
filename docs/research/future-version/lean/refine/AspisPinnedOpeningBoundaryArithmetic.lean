import AspisPinnedOpeningBoundaryCertificates
import AspisPinnedFinalInitial
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
theorem FourQuarterCell : (word 0 0 0 0 0 0 0 0) + (word 4 0 0 0 0 0 0 0) * (word 536870912 0 0 0 0 0 0 0) = (word 1 0 0 0 0 0 0 0) := by
  ext <;> first
    | (change (0 : M31Exact) = 0; rfl)
    | (change (4 : M31Exact) * 536870912 = 1; norm_num; exact (ZMod.intCast_eq_intCast_iff' (2147483648) 1 2147483647).mpr (by norm_num))
theorem QuarterValue : (RoundPairing.quarter : WideExact) = (word 536870912 0 0 0 0 0 0 0) := by
  unfold RoundPairing.quarter
  apply inverse_of_product_one
  have h := FourQuarterCell
  rw [show (word 0 0 0 0 0 0 0 0) = (0 : WideExact) from rfl,zero_add,
    show (word 1 0 0 0 0 0 0 0) = (1 : WideExact) from rfl] at h
  exact h
theorem Opening0BoundaryCell : (word 863329223 1007486469 1721116756 997706120 1834414165 1832038896 992546709 13877736) + (word 1313158935 880638671 959519654 905521034 951148398 1437948869 1470030706 1333093950) = (word 29004511 1888125140 533152763 1903227154 638078916 1122504118 315093768 1346971686) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2176488158) 29004511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2680636410) 533152763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2785562563) 638078916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3269987765) 1122504118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2462577415) 315093768 2147483647).mpr (by norm_num)
theorem Opening0BoundaryValue : TwoRoundComparison.boundary
    (OpeningPolynomialView.polynomial Opening0Coefficients) = (word 29004511 1888125140 533152763 1903227154 638078916 1122504118 315093768 1346971686) := by
  rw [opening_boundary]
  exact Opening0BoundaryCell
theorem Opening1BoundaryCell : (word 1149139813 993817140 1289251705 294433471 1101165186 1152899332 1444545812 674489647) + (word 1008517000 88923538 1786430160 1356486103 1125181089 401558572 1732879017 171356471) = (word 10173166 1082740678 928198218 1650919574 78862628 1554457904 1029941182 845846118) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2157656813) 10173166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3075681865) 928198218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2226346275) 78862628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3177424829) 1029941182 2147483647).mpr (by norm_num)
theorem Opening1BoundaryValue : TwoRoundComparison.boundary
    (OpeningPolynomialView.polynomial Opening1Coefficients) = (word 10173166 1082740678 928198218 1650919574 78862628 1554457904 1029941182 845846118) := by
  rw [opening_boundary]
  exact Opening1BoundaryCell
theorem OpeningBoundaryQuarterCell : (word 0 0 0 0 0 0 0 0) + (word 536870912 0 0 0 0 0 0 0) * (word 40692664 35995418 1565309225 161227355 315450512 1922864322 1972281081 1235900825) = (word 10173166 1082740678 928198218 1650919574 78862628 1554457904 1029941182 845846118) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (21846707633389568) 10173166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19324892889481216) 1082740678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (840368991187763200) 928198218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (86558277118197760) 1650919574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (169356204068306944) 78862628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1032329922204401664) 1554457904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1058860342676815872) 1029941182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (663519203059302400) 845846118 2147483647).mpr (by norm_num)
theorem OpeningBoundaryJoin : TwoRoundComparison.boundary
    (OpeningPolynomialView.polynomial Opening1Coefficients) = RoundPairing.quarter *
      (OpeningPolynomialView.polynomial Opening0Coefficients).eval Opening0Point := by
  rw [Opening1BoundaryValue,Opening0Polynomial,QuarterValue]
  have h := OpeningBoundaryQuarterCell
  rw [show (word 0 0 0 0 0 0 0 0) = (0 : WideExact) from rfl,zero_add] at h
  exact h.symm
theorem FinalClaimSFromOpening :
    (OpeningPolynomialView.polynomial Opening1Coefficients).eval Opening1Point = FinalClaimS :=
  Opening1Polynomial
#print axioms QuarterValue
#print axioms Opening0BoundaryValue
#print axioms Opening1BoundaryValue
#print axioms OpeningBoundaryJoin
#print axioms FinalClaimSFromOpening
end AspisRefine.PinnedArithmetic
