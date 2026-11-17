import AspisPinnedSecondGeometry00
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower7 : (g^(7:Nat)).val = (5042,1805511207) := by
  exact circle_power_odd 6 1351 1206744320 5042 1805511207 CirclePower6 (by norm_num) (by norm_num)
theorem CirclePower14 : (g^(14:Nat)).val = (50843527,408652122) := by
  exact circle_power_even 7 5042 1805511207 50843527 408652122 CirclePower7 (by norm_num) (by norm_num)
theorem CirclePower15 : (g^(15:Nat)).val = (189750626,1346701334) := by
  exact circle_power_odd 14 50843527 408652122 189750626 1346701334 CirclePower14 (by norm_num) (by norm_num)
theorem CirclePower30 : (g^(30:Nat)).val = (1662541195,209556625) := by
  exact circle_power_even 15 189750626 1346701334 1662541195 209556625 CirclePower15 (by norm_num) (by norm_num)
theorem CirclePower31 : (g^(31:Nat)).val = (1573085977,950501897) := by
  exact circle_power_odd 30 1662541195 209556625 1573085977 950501897 CirclePower30 (by norm_num) (by norm_num)
theorem CirclePower62 : (g^(62:Nat)).val = (440589667,369146577) := by
  exact circle_power_even 31 1573085977 950501897 440589667 369146577 CirclePower31 (by norm_num) (by norm_num)
theorem CirclePower63 : (g^(63:Nat)).val = (620740300,969723880) := by
  exact circle_power_odd 62 440589667 369146577 620740300 969723880 CirclePower62 (by norm_num) (by norm_num)
theorem CirclePower126 : (g^(126:Nat)).val = (647666107,883025679) := by
  exact circle_power_even 63 620740300 969723880 647666107 883025679 CirclePower63 (by norm_num) (by norm_num)
theorem CirclePower252 : (g^(252:Nat)).val = (1105406260,2088944411) := by
  exact circle_power_even 126 647666107 883025679 1105406260 2088944411 CirclePower126 (by norm_num) (by norm_num)
theorem CirclePower504 : (g^(504:Nat)).val = (1166538521,799975189) := by
  exact circle_power_even 252 1105406260 2088944411 1166538521 799975189 CirclePower252 (by norm_num) (by norm_num)
theorem CirclePower1008 : (g^(1008:Nat)).val = (1430834825,343589054) := by
  exact circle_power_even 504 1166538521 799975189 1430834825 343589054 CirclePower504 (by norm_num) (by norm_num)
theorem CirclePower2016 : (g^(2016:Nat)).val = (218579473,733898632) := by
  exact circle_power_even 1008 1430834825 343589054 218579473 733898632 CirclePower1008 (by norm_num) (by norm_num)
theorem CirclePower2017 : (g^(2017:Nat)).val = (169093355,1254280385) := by
  exact circle_power_odd 2016 218579473 733898632 169093355 1254280385 CirclePower2016 (by norm_num) (by norm_num)
theorem CirclePower4034 : (g^(4034:Nat)).val = (270197396,1066284800) := by
  exact circle_power_even 2017 169093355 1254280385 270197396 1066284800 CirclePower2017 (by norm_num) (by norm_num)
theorem CirclePower4035 : (g^(4035:Nat)).val = (1740485168,244608381) := by
  exact circle_power_odd 4034 270197396 1066284800 1740485168 244608381 CirclePower4034 (by norm_num) (by norm_num)
theorem CirclePower8070 : (g^(8070:Nat)).val = (368466381,941554176) := by
  exact circle_power_even 4035 1740485168 244608381 368466381 941554176 CirclePower4035 (by norm_num) (by norm_num)
theorem CirclePower16140 : (g^(16140:Nat)).val = (914471810,1991414743) := by
  exact circle_power_even 8070 368466381 941554176 914471810 1991414743 CirclePower8070 (by norm_num) (by norm_num)
theorem CirclePower32280 : (g^(32280:Nat)).val = (1663192940,153061583) := by
  exact circle_power_even 16140 914471810 1991414743 1663192940 153061583 CirclePower16140 (by norm_num) (by norm_num)
theorem CirclePower64560 : (g^(64560:Nat)).val = (204858171,673766491) := by
  exact circle_power_even 32280 1663192940 153061583 204858171 673766491 CirclePower32280 (by norm_num) (by norm_num)
theorem CirclePower64561 : (g^(64561:Nat)).val = (1411864139,892619502) := by
  exact circle_power_odd 64560 204858171 673766491 1411864139 892619502 CirclePower64560 (by norm_num) (by norm_num)
theorem CirclePower129122 : (g^(129122:Nat)).val = (780684964,427107687) := by
  exact circle_power_even 64561 1411864139 892619502 780684964 427107687 CirclePower64561 (by norm_num) (by norm_num)
theorem CirclePower258244 : (g^(258244:Nat)).val = (1319486841,1423252241) := by
  exact circle_power_even 129122 780684964 427107687 1319486841 1423252241 CirclePower129122 (by norm_num) (by norm_num)
theorem CirclePower258245 : (g^(258245:Nat)).val = (528082031,612628184) := by
  exact circle_power_odd 258244 1319486841 1423252241 528082031 612628184 CirclePower258244 (by norm_num) (by norm_num)
theorem CirclePower516490 : (g^(516490:Nat)).val = (1292029363,1950762676) := by
  exact circle_power_even 258245 528082031 612628184 1292029363 1950762676 CirclePower258245 (by norm_num) (by norm_num)
theorem CirclePower1032980 : (g^(1032980:Nat)).val = (1892881767,373083314) := by
  exact circle_power_even 516490 1292029363 1950762676 1892881767 373083314 CirclePower516490 (by norm_num) (by norm_num)
theorem CirclePower2065960 : (g^(2065960:Nat)).val = (437101052,857844054) := by
  exact circle_power_even 1032980 1892881767 373083314 437101052 857844054 CirclePower1032980 (by norm_num) (by norm_num)
theorem CirclePower4131920 : (g^(4131920:Nat)).val = (516486819,1087381083) := by
  exact circle_power_even 2065960 437101052 857844054 516486819 1087381083 CirclePower2065960 (by norm_num) (by norm_num)
theorem CirclePower8263840 : (g^(8263840:Nat)).val = (258618835,1689951808) := by
  exact circle_power_even 4131920 516486819 1087381083 258618835 1689951808 CirclePower4131920 (by norm_num) (by norm_num)
theorem CirclePower16527680 : (g^(16527680:Nat)).val = (869306702,1986675811) := by
  exact circle_power_even 8263840 258618835 1689951808 869306702 1986675811 CirclePower8263840 (by norm_num) (by norm_num)
theorem CirclePower33055360 : (g^(33055360:Nat)).val = (879097549,2096654090) := by
  exact circle_power_even 16527680 869306702 1986675811 879097549 2096654090 CirclePower16527680 (by norm_num) (by norm_num)
theorem CirclePower66110720 : (g^(66110720:Nat)).val = (306680785,1343302570) := by
  exact circle_power_even 33055360 879097549 2096654090 306680785 1343302570 CirclePower33055360 (by norm_num) (by norm_num)
theorem CirclePower132221440 : (g^(132221440:Nat)).val = (1942484083,727246805) := by
  exact circle_power_even 66110720 306680785 1343302570 1942484083 727246805 CirclePower66110720 (by norm_num) (by norm_num)
theorem CirclePower264442880 : (g^(264442880:Nat)).val = (1574952583,90144755) := by
  exact circle_power_even 132221440 1942484083 727246805 1574952583 90144755 CirclePower132221440 (by norm_num) (by norm_num)
theorem CirclePower528885760 : (g^(528885760:Nat)).val = (384992304,1272838055) := by
  exact circle_power_even 264442880 1574952583 90144755 384992304 1272838055 CirclePower264442880 (by norm_num) (by norm_num)
theorem CirclePower127 : (g^(127:Nat)).val = (215093227,1600453215) := by
  exact circle_power_odd 126 647666107 883025679 215093227 1600453215 CirclePower126 (by norm_num) (by norm_num)
theorem CirclePower254 : (g^(254:Nat)).val = (1336163041,934467179) := by
  exact circle_power_even 127 215093227 1600453215 1336163041 934467179 CirclePower127 (by norm_num) (by norm_num)
theorem CirclePower508 : (g^(508:Nat)).val = (448825931,2045579845) := by
  exact circle_power_even 254 1336163041 934467179 448825931 2045579845 CirclePower254 (by norm_num) (by norm_num)
theorem CirclePower1016 : (g^(1016:Nat)).val = (2040043404,655505031) := by
  exact circle_power_even 508 448825931 2045579845 2040043404 655505031 CirclePower508 (by norm_num) (by norm_num)
theorem CirclePower2032 : (g^(2032:Nat)).val = (921915899,1623882885) := by
  exact circle_power_even 1016 2040043404 655505031 921915899 1623882885 CirclePower1016 (by norm_num) (by norm_num)
theorem CirclePower4064 : (g^(4064:Nat)).val = (1890832283,1131752619) := by
  exact circle_power_even 2032 921915899 1623882885 1890832283 1131752619 CirclePower2032 (by norm_num) (by norm_num)
theorem CirclePower4065 : (g^(4065:Nat)).val = (1840785235,895790231) := by
  exact circle_power_odd 4064 1890832283 1131752619 1840785235 895790231 CirclePower4064 (by norm_num) (by norm_num)
theorem CirclePower8130 : (g^(8130:Nat)).val = (852369831,1450640410) := by
  exact circle_power_even 4065 1840785235 895790231 852369831 1450640410 CirclePower4065 (by norm_num) (by norm_num)
theorem CirclePower8131 : (g^(8131:Nat)).val = (1062741587,1429930481) := by
  exact circle_power_odd 8130 852369831 1450640410 1062741587 1429930481 CirclePower8130 (by norm_num) (by norm_num)
theorem CirclePower16262 : (g^(16262:Nat)).val = (810255022,283265116) := by
  exact circle_power_even 8131 1062741587 1429930481 810255022 283265116 CirclePower8131 (by norm_num) (by norm_num)
theorem CirclePower32524 : (g^(32524:Nat)).val = (1304689059,935161595) := by
  exact circle_power_even 16262 810255022 283265116 1304689059 935161595 CirclePower16262 (by norm_num) (by norm_num)
theorem CirclePower65048 : (g^(65048:Nat)).val = (2113856602,1362899393) := by
  exact circle_power_even 32524 1304689059 935161595 2113856602 1362899393 CirclePower32524 (by norm_num) (by norm_num)
theorem CirclePower130096 : (g^(130096:Nat)).val = (480019056,735829408) := by
  exact circle_power_even 65048 2113856602 1362899393 480019056 735829408 CirclePower65048 (by norm_num) (by norm_num)
theorem CirclePower130097 : (g^(130097:Nat)).val = (1218104811,543349197) := by
  exact circle_power_odd 130096 480019056 735829408 1218104811 543349197 CirclePower130096 (by norm_num) (by norm_num)
theorem CirclePower260194 : (g^(260194:Nat)).val = (2065314099,1169144692) := by
  exact circle_power_even 130097 1218104811 543349197 2065314099 1169144692 CirclePower130097 (by norm_num) (by norm_num)
theorem CirclePower520388 : (g^(520388:Nat)).val = (6936615,459364722) := by
  exact circle_power_even 260194 2065314099 1169144692 6936615 459364722 CirclePower260194 (by norm_num) (by norm_num)
theorem CirclePower520389 : (g^(520389:Nat)).val = (1038191004,2131789402) := by
  exact circle_power_odd 520388 6936615 459364722 1038191004 2131789402 CirclePower520388 (by norm_num) (by norm_num)
theorem CirclePower1040778 : (g^(1040778:Nat)).val = (1211479869,352295180) := by
  exact circle_power_even 520389 1038191004 2131789402 1211479869 352295180 CirclePower520389 (by norm_num) (by norm_num)
theorem CirclePower2081556 : (g^(2081556:Nat)).val = (911053424,625427375) := by
  exact circle_power_even 1040778 1211479869 352295180 911053424 625427375 CirclePower1040778 (by norm_num) (by norm_num)
theorem CirclePower4163112 : (g^(4163112:Nat)).val = (73082658,309732677) := by
  exact circle_power_even 2081556 911053424 625427375 73082658 309732677 CirclePower2081556 (by norm_num) (by norm_num)
theorem CirclePower8326224 : (g^(8326224:Nat)).val = (1352312766,252484079) := by
  exact circle_power_even 4163112 73082658 309732677 1352312766 252484079 CirclePower4163112 (by norm_num) (by norm_num)
theorem CirclePower16652448 : (g^(16652448:Nat)).val = (1653013275,1846177522) := by
  exact circle_power_even 8326224 1352312766 252484079 1653013275 1846177522 CirclePower8326224 (by norm_num) (by norm_num)
theorem CirclePower33304896 : (g^(33304896:Nat)).val = (483551076,1115816583) := by
  exact circle_power_even 16652448 1653013275 1846177522 483551076 1115816583 CirclePower16652448 (by norm_num) (by norm_num)
theorem CirclePower66609792 : (g^(66609792:Nat)).val = (1620970573,1594499740) := by
  exact circle_power_even 33304896 483551076 1115816583 1620970573 1594499740 CirclePower33304896 (by norm_num) (by norm_num)
theorem CirclePower133219584 : (g^(133219584:Nat)).val = (1898072453,1734433036) := by
  exact circle_power_even 66609792 1620970573 1594499740 1898072453 1734433036 CirclePower66609792 (by norm_num) (by norm_num)
theorem CirclePower266439168 : (g^(266439168:Nat)).val = (1423926318,1709089323) := by
  exact circle_power_even 133219584 1898072453 1734433036 1423926318 1709089323 CirclePower133219584 (by norm_num) (by norm_num)
theorem CirclePower532878336 : (g^(532878336:Nat)).val = (792552255,1354082175) := by
  exact circle_power_even 266439168 1423926318 1709089323 792552255 1354082175 CirclePower266439168 (by norm_num) (by norm_num)
theorem CirclePower1065756672 : (g^(1065756672:Nat)).val = (1272838055,1762491343) := by
  exact circle_power_even 532878336 792552255 1354082175 1272838055 1762491343 CirclePower532878336 (by norm_num) (by norm_num)
theorem CirclePower1057771520 : (g^(1057771520:Nat)).val = (1715299288,1636884420) := by
  exact circle_power_even 528885760 384992304 1272838055 1715299288 1636884420 CirclePower528885760 (by norm_num) (by norm_num)
theorem SecondGeometry01X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨143612,by omega⟩ = (384992304 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(528885760:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower528885760
#print axioms SecondGeometry01X0
theorem SecondGeometry01X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨143614,by omega⟩ = (1272838055 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(1065756672:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower1065756672
#print axioms SecondGeometry01X1
theorem SecondGeometry01X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨71806,by omega⟩ = (1715299288 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(1057771520:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower1057771520
#print axioms SecondGeometry01X2
end AspisRefine.PinnedArithmetic
