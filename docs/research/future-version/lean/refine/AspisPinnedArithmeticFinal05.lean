import AspisPinnedFinalRecurrence
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
def Final05Point : QM31Exact := (word 639854340 1505613629 721457992 715650501 0 0 0 0).re
def Final05Constant : WideExact := (word 1054764668 992809465 1479350102 2009553834 1986014121 567059581 1496613823 2117211881)
def Final05Quadratic : WideExact := (word 1730269869 2016097442 1453267931 898892282 2101471629 387719523 1590495207 820028951)
def Final05Claim : WideExact := (word 1232431669 799230449 684083200 1776088942 371399914 1377778 1652210692 1508502697)
theorem Final05Subtract0 : (word 1232431669 799230449 684083200 1776088942 371399914 1377778 1652210692 1508502697) - (word 1054764668 992809465 1479350102 2009553834 1986014121 567059581 1496613823 2117211881) = (word 177667001 1953904631 1352216745 1914018755 532869440 1581801844 155596869 1538774463) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-193579016) 1953904631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-795266902) 1352216745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-233464892) 1914018755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1614614207) 532869440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-565681803) 1581801844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-608709184) 1538774463 2147483647).mpr (by norm_num)
theorem Final05Subtract1 : (word 177667001 1953904631 1352216745 1914018755 532869440 1581801844 155596869 1538774463) - (word 1054764668 992809465 1479350102 2009553834 1986014121 567059581 1496613823 2117211881) = (word 1270385980 961095166 2020350290 2051948568 694338966 1014742263 806466693 1569046229) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-877097667) 1270385980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-127133357) 2020350290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-95535079) 2051948568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1453144681) 694338966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1341016954) 806466693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-578437418) 1569046229 2147483647).mpr (by norm_num)
theorem Final05Subtract2 : (word 1270385980 961095166 2020350290 2051948568 694338966 1014742263 806466693 1569046229) - (word 1730269869 2016097442 1453267931 898892282 2101471629 387719523 1590495207 820028951) = (word 1687599758 1092481371 567082359 1153056286 740350984 627022740 1363455133 749017278) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-459883889) 1687599758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1055002276) 1092481371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1407132663) 740350984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-784028514) 1363455133 2147483647).mpr (by norm_num)
theorem Final05Inner : (word 1687599758 1092481371 567082359 1153056286 740350984 627022740 1363455133 749017278) + (word 639854340 1505613629 721457992 715650501 0 0 0 0) * (word 1730269869 2016097442 1453267931 898892282 2101471629 387719523 1590495207 820028951) = (word 1150151427 1044230689 251195611 1985103685 1827935216 747683483 1594792728 520005416) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2806529940274314435) 1150151427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7677395534619247872) 1044230689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-618008796507133873) 251195611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5456018243282202598) 1985103685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (152267510207096564) 1827935216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7432419958606674292) 747683483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1021690328332308279) 1594792728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4703012917144304766) 520005416 2147483647).mpr (by norm_num)
theorem Final05Outer : (word 1054764668 992809465 1479350102 2009553834 1986014121 567059581 1496613823 2117211881) + (word 639854340 1505613629 721457992 715650501 0 0 0 0) * (word 1150151427 1044230689 251195611 1985103685 1827935216 747683483 1594792728 520005416) = (word 305334693 87280431 850435523 867060732 28506962 1249608562 168537627 2082717052) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4927042488445450310) 305334693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4384300204325828497) 87280431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2745588836470541628) 850435523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3224855766702510468) 867060732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (84281208390557874) 28506962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7041959075047236225) 1249608562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1021206219667509968) 168537627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4581454368497896585) 2082717052 2147483647).mpr (by norm_num)
def Final05Result : WideExact := (word 305334693 87280431 850435523 867060732 28506962 1249608562 168537627 2082717052)
theorem Final05Update : AspisFuture.StageD.nextClaim AspisR1.LiteralOpeningView.eK Final05Claim
    (Final05Point,Final05Constant,Final05Quadratic) = Final05Result := by
  exact next_claim_cells _ _ _ _ _ _ _ _ _ _ Final05Subtract0 Final05Subtract1 Final05Subtract2 Final05Inner Final05Outer
#print axioms Final05Update
end AspisRefine.PinnedArithmetic
