import AspisPinnedArithmeticFinalFold2
import AspisPinnedArithmeticFinal03
import AspisPinnedFiniteIndexCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem FinalFold3Delta00 : (word 173949653 1304065894 1172631303 446681497 909029906 2073876591 2082312058 1870943882) - (word 1519952517 1553546142 758904355 191826774 331398509 2102911492 1334653998 2065303541) = (word 801480783 1898003399 413726948 254854723 577631397 2118448746 747658060 1953123988) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1346002864) 801480783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-249480248) 1898003399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-29034901) 2118448746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-194359659) 1953123988 2147483647).mpr (by norm_num)
theorem FinalFold3Cell00 : (word 1519952517 1553546142 758904355 191826774 331398509 2102911492 1334653998 2065303541) + (word 762970557 188417461 1205110411 1477221960 0 0 0 0) * (word 801480783 1898003399 413726948 254854723 577631397 2118448746 747658060 1953123988) = (word 1396627609 1925526297 1330415630 457830393 1294613849 1185872603 384672707 1450558343) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-420186035626413428) 1396627609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3557832571188758362) 1925526297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1570257064458854139) 1330415630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3743668700656538182) 457830393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7384998209059041576) 1294613849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6657336642760065547) 1185872603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2230870973499249043) 384672707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5037302355849483243) 1450558343 2147483647).mpr (by norm_num)
theorem FinalFold3Delta01 : (word 1031456383 1798927614 1299732388 1980812640 633046406 139326177 112991484 1141896374) - (word 1178318814 2075041741 1208322000 303621785 1052483963 920545454 659395973 2017491719) = (word 2000621216 1871369520 91410388 1677190855 1728046090 1366264370 1601079158 1271888302) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-146862431) 2000621216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-276114127) 1871369520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-419437557) 1728046090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-781219277) 1366264370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-546404489) 1601079158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-875595345) 1271888302 2147483647).mpr (by norm_num)
theorem FinalFold3Cell01 : (word 1178318814 2075041741 1208322000 303621785 1052483963 920545454 659395973 2017491719) + (word 762970557 188417461 1205110411 1477221960 0 0 0 0) * (word 2000621216 1871369520 91410388 1677190855 1728046090 1366264370 1601079158 1271888302) = (word 616318583 1850552076 1826326373 1485636641 1236377259 1834914958 1528642095 1193833577) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5717264305705197143) 616318583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3749795451419314395) 1850552076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-599727301004830463) 1826326373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6507439039651438968) 1485636641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2735663237535126243) 1236377259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9214459629367322656) 1834914958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1046140896318583547) 1528642095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5471291646552086241) 1193833577 2147483647).mpr (by norm_num)
theorem FinalFold3Delta02 : (word 547461574 463453180 1075879500 384469527 162766985 1732957414 851337888 39175383) - (word 2100553494 1599483910 1744417236 2094075868 250055779 1865047915 2057624058 1338071004) = (word 594391727 1011452917 1478945911 437877306 2060194853 2015393146 941197477 848588026) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1553091920) 594391727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1136030730) 1011452917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-668537736) 1478945911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1709606341) 437877306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-87288794) 2060194853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-132090501) 2015393146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1206286170) 941197477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1298895621) 848588026 2147483647).mpr (by norm_num)
theorem FinalFold3Cell02 : (word 2100553494 1599483910 1744417236 2094075868 250055779 1865047915 2057624058 1338071004) + (word 762970557 188417461 1205110411 1477221960 0 0 0 0) * (word 594391727 1011452917 1478945911 437877306 2060194853 2015393146 941197477 848588026) = (word 739713916 867229283 863756847 317729439 1780274403 439019097 1231206097 136516671) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-178591594112607308) 739713916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7443997474711410139) 867229283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (268055654928432074) 863756847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2709707680137251088) 317729439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1459479068538892838) 1780274403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6632556020756627769) 439019097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (63796416771615184) 1231206097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6296922060347982269) 136516671 2147483647).mpr (by norm_num)
theorem FinalFold3Delta03 : (word 572399264 198329483 1752956294 837906445 1051895203 2056057242 1934121239 849799728) - (word 637060436 2145229444 1338427681 850602402 504553894 1566152711 918291902 665794097) = (word 2082822475 200583686 414528613 2134787690 547341309 489904531 1015829337 184005631) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-64661172) 2082822475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1946899961) 200583686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-12695957) 2134787690 2147483647).mpr (by norm_num)
theorem FinalFold3Cell03 : (word 637060436 2145229444 1338427681 850602402 504553894 1566152711 918291902 665794097) + (word 762970557 188417461 1205110411 1477221960 0 0 0 0) * (word 2082822475 200583686 414528613 2134787690 547341309 489904531 1015829337 184005631) = (word 1339064553 221846801 238479896 2135887905 288212156 1908903542 195618057 913254120) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6941671901823759219) 1339064553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4261488344140180204) 221846801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2127766274877962697) 238479896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5025401169666863271) 2135887905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (507684932090753849) 288212156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4873985756802043396) 1908903542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (676286980532966959) 195618057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1730724515901971802) 913254120 2147483647).mpr (by norm_num)
def FinalFold3Values : Fin 4 → WideExact := ![(word 1396627609 1925526297 1330415630 457830393 1294613849 1185872603 384672707 1450558343),(word 616318583 1850552076 1826326373 1485636641 1236377259 1834914958 1528642095 1193833577),(word 739713916 867229283 863756847 317729439 1780274403 439019097 1231206097 136516671),(word 1339064553 221846801 238479896 2135887905 288212156 1908903542 195618057 913254120)]
theorem FinalFold3Input00 : FinalFold2Values ⟨0,by omega⟩ = (word 1519952517 1553546142 758904355 191826774 331398509 2102911492 1334653998 2065303541) := by rfl
theorem FinalFold3Input01 : FinalFold2Values ⟨1,by omega⟩ = (word 173949653 1304065894 1172631303 446681497 909029906 2073876591 2082312058 1870943882) := by rfl
theorem FinalFold3Input02 : FinalFold2Values ⟨2,by omega⟩ = (word 1178318814 2075041741 1208322000 303621785 1052483963 920545454 659395973 2017491719) := by rfl
theorem FinalFold3Input03 : FinalFold2Values ⟨3,by omega⟩ = (word 1031456383 1798927614 1299732388 1980812640 633046406 139326177 112991484 1141896374) := by rfl
theorem FinalFold3Input04 : FinalFold2Values ⟨4,by omega⟩ = (word 2100553494 1599483910 1744417236 2094075868 250055779 1865047915 2057624058 1338071004) := by rfl
theorem FinalFold3Input05 : FinalFold2Values ⟨5,by omega⟩ = (word 547461574 463453180 1075879500 384469527 162766985 1732957414 851337888 39175383) := by rfl
theorem FinalFold3Input06 : FinalFold2Values ⟨6,by omega⟩ = (word 637060436 2145229444 1338427681 850602402 504553894 1566152711 918291902 665794097) := by rfl
theorem FinalFold3Input07 : FinalFold2Values ⟨7,by omega⟩ = (word 572399264 198329483 1752956294 837906445 1051895203 2056057242 1934121239 849799728) := by rfl
theorem FinalFold3Output00 : FinalFold3Values ⟨0,by omega⟩ = (word 1396627609 1925526297 1330415630 457830393 1294613849 1185872603 384672707 1450558343) := by rfl
theorem FinalFold3Output01 : FinalFold3Values ⟨1,by omega⟩ = (word 616318583 1850552076 1826326373 1485636641 1236377259 1834914958 1528642095 1193833577) := by rfl
theorem FinalFold3Output02 : FinalFold3Values ⟨2,by omega⟩ = (word 739713916 867229283 863756847 317729439 1780274403 439019097 1231206097 136516671) := by rfl
theorem FinalFold3Output03 : FinalFold3Values ⟨3,by omega⟩ = (word 1339064553 221846801 238479896 2135887905 288212156 1908903542 195618057 913254120) := by rfl
theorem FinalFold3PointValue : AspisR1.LiteralOpeningView.eK Final03Point = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) := by rfl
theorem FinalFold3Index00 : FinalFold2Values ⟨0,by omega⟩ + AspisR1.LiteralOpeningView.eK Final03Point * (FinalFold2Values ⟨1,by omega⟩ - FinalFold2Values ⟨0,by omega⟩) = FinalFold3Values ⟨0,by omega⟩ := by
  rw [FinalFold3Input00,FinalFold3Input01,FinalFold3Output00,FinalFold3PointValue]
  exact fold_cell _ _ _ _ _ FinalFold3Delta00 FinalFold3Cell00
theorem FinalFold3Index01 : FinalFold2Values ⟨2,by omega⟩ + AspisR1.LiteralOpeningView.eK Final03Point * (FinalFold2Values ⟨3,by omega⟩ - FinalFold2Values ⟨2,by omega⟩) = FinalFold3Values ⟨1,by omega⟩ := by
  rw [FinalFold3Input02,FinalFold3Input03,FinalFold3Output01,FinalFold3PointValue]
  exact fold_cell _ _ _ _ _ FinalFold3Delta01 FinalFold3Cell01
theorem FinalFold3Index02 : FinalFold2Values ⟨4,by omega⟩ + AspisR1.LiteralOpeningView.eK Final03Point * (FinalFold2Values ⟨5,by omega⟩ - FinalFold2Values ⟨4,by omega⟩) = FinalFold3Values ⟨2,by omega⟩ := by
  rw [FinalFold3Input04,FinalFold3Input05,FinalFold3Output02,FinalFold3PointValue]
  exact fold_cell _ _ _ _ _ FinalFold3Delta02 FinalFold3Cell02
theorem FinalFold3Index03 : FinalFold2Values ⟨6,by omega⟩ + AspisR1.LiteralOpeningView.eK Final03Point * (FinalFold2Values ⟨7,by omega⟩ - FinalFold2Values ⟨6,by omega⟩) = FinalFold3Values ⟨3,by omega⟩ := by
  rw [FinalFold3Input06,FinalFold3Input07,FinalFold3Output03,FinalFold3PointValue]
  exact fold_cell _ _ _ _ _ FinalFold3Delta03 FinalFold3Cell03
attribute [local irreducible] FinalFold2Values FinalFold3Values
def FinalFold3Predicate (j : Fin 4) : Prop := FinalFold2Values ⟨2*j.val,by omega⟩ + AspisR1.LiteralOpeningView.eK Final03Point * (FinalFold2Values ⟨2*j.val+1,by omega⟩ - FinalFold2Values ⟨2*j.val,by omega⟩) = FinalFold3Values j
theorem FinalFold3All : ∀ j, FinalFold3Predicate j := by
  intro j
  fin_cases j
  · exact FinalFold3Index00
  · exact FinalFold3Index01
  · exact FinalFold3Index02
  · exact FinalFold3Index03
theorem FinalFold3Stage : AspisFuture.StageD.fold (AspisR1.LiteralOpeningView.eK Final03Point)
    (finiteValues FinalFold2Values) = finiteValues FinalFold3Values := by
  exact finite_fold (K := WideExact) (n := 4) (AspisR1.LiteralOpeningView.eK Final03Point) FinalFold2Values FinalFold3Values FinalFold3All
#print axioms FinalFold3Stage
end AspisRefine.PinnedArithmetic
