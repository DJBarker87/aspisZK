import AspisPinnedSecondGeometry20
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower247 : (g^(247:Nat)).val = (1816092284,1450828631) := by
  exact circle_power_odd 246 1542475593 236234992 1816092284 1450828631 CirclePower246 (by norm_num) (by norm_num)
theorem CirclePower494 : (g^(494:Nat)).val = (1055176129,673017746) := by
  exact circle_power_even 247 1816092284 1450828631 1055176129 673017746 CirclePower247 (by norm_num) (by norm_num)
theorem CirclePower988 : (g^(988:Nat)).val = (930302072,933399811) := by
  exact circle_power_even 494 1055176129 673017746 930302072 933399811 CirclePower494 (by norm_num) (by norm_num)
theorem CirclePower989 : (g^(989:Nat)).val = (2093022632,738991578) := by
  exact circle_power_odd 988 930302072 933399811 2093022632 738991578 CirclePower988 (by norm_num) (by norm_num)
theorem CirclePower1978 : (g^(1978:Nat)).val = (1641617761,264527588) := by
  exact circle_power_even 989 2093022632 738991578 1641617761 264527588 CirclePower989 (by norm_num) (by norm_num)
theorem CirclePower1979 : (g^(1979:Nat)).val = (46237185,1249472786) := by
  exact circle_power_odd 1978 1641617761 264527588 46237185 1249472786 CirclePower1978 (by norm_num) (by norm_num)
theorem CirclePower3958 : (g^(3958:Nat)).val = (795638158,2141894612) := by
  exact circle_power_even 1979 46237185 1249472786 795638158 2141894612 CirclePower1979 (by norm_num) (by norm_num)
theorem CirclePower7916 : (g^(7916:Nat)).val = (2117279722,1420040384) := by
  exact circle_power_even 3958 795638158 2141894612 2117279722 1420040384 CirclePower3958 (by norm_num) (by norm_num)
theorem CirclePower7917 : (g^(7917:Nat)).val = (2101688662,869277003) := by
  exact circle_power_odd 7916 2117279722 1420040384 2101688662 869277003 CirclePower7916 (by norm_num) (by norm_num)
theorem CirclePower15834 : (g^(15834:Nat)).val = (1469678752,1790416997) := by
  exact circle_power_even 7917 2101688662 869277003 1469678752 1790416997 CirclePower7917 (by norm_num) (by norm_num)
theorem CirclePower31668 : (g^(31668:Nat)).val = (265394386,460469624) := by
  exact circle_power_even 15834 1469678752 1790416997 265394386 460469624 CirclePower15834 (by norm_num) (by norm_num)
theorem CirclePower31669 : (g^(31669:Nat)).val = (1824571235,2074784681) := by
  exact circle_power_odd 31668 265394386 460469624 1824571235 2074784681 CirclePower31668 (by norm_num) (by norm_num)
theorem CirclePower63338 : (g^(63338:Nat)).val = (267815679,1170318288) := by
  exact circle_power_even 31669 1824571235 2074784681 267815679 1170318288 CirclePower31669 (by norm_num) (by norm_num)
theorem CirclePower126676 : (g^(126676:Nat)).val = (588454630,25604754) := by
  exact circle_power_even 63338 267815679 1170318288 588454630 25604754 CirclePower63338 (by norm_num) (by norm_num)
theorem CirclePower253352 : (g^(253352:Nat)).val = (1562900582,147891361) := by
  exact circle_power_even 126676 588454630 25604754 1562900582 147891361 CirclePower126676 (by norm_num) (by norm_num)
theorem CirclePower506704 : (g^(506704:Nat)).val = (2144064550,1964888288) := by
  exact circle_power_even 253352 1562900582 147891361 2144064550 1964888288 CirclePower253352 (by norm_num) (by norm_num)
theorem CirclePower1013408 : (g^(1013408:Nat)).val = (794125928,334048201) := by
  exact circle_power_even 506704 2144064550 1964888288 794125928 334048201 CirclePower506704 (by norm_num) (by norm_num)
theorem CirclePower2026816 : (g^(2026816:Nat)).val = (1460663516,1821084929) := by
  exact circle_power_even 1013408 794125928 334048201 1460663516 1821084929 CirclePower1013408 (by norm_num) (by norm_num)
theorem CirclePower4053632 : (g^(4053632:Nat)).val = (1046978512,1550517604) := by
  exact circle_power_even 2026816 1460663516 1821084929 1046978512 1550517604 CirclePower2026816 (by norm_num) (by norm_num)
theorem CirclePower8107264 : (g^(8107264:Nat)).val = (924942186,1060129468) := by
  exact circle_power_even 4053632 1046978512 1550517604 924942186 1060129468 CirclePower4053632 (by norm_num) (by norm_num)
theorem CirclePower16214528 : (g^(16214528:Nat)).val = (2029671501,17497757) := by
  exact circle_power_even 8107264 924942186 1060129468 2029671501 17497757 CirclePower8107264 (by norm_num) (by norm_num)
theorem CirclePower32429056 : (g^(32429056:Nat)).val = (1224461718,1414587434) := by
  exact circle_power_even 16214528 2029671501 17497757 1224461718 1414587434 CirclePower16214528 (by norm_num) (by norm_num)
theorem CirclePower64858112 : (g^(64858112:Nat)).val = (632657164,1186554367) := by
  exact circle_power_even 32429056 1224461718 1414587434 632657164 1186554367 CirclePower32429056 (by norm_num) (by norm_num)
theorem CirclePower143 : (g^(143:Nat)).val = (649500112,2034135325) := by
  exact circle_power_odd 142 2045471800 21567742 649500112 2034135325 CirclePower142 (by norm_num) (by norm_num)
theorem CirclePower286 : (g^(286:Nat)).val = (1312976075,1874233770) := by
  exact circle_power_even 143 649500112 2034135325 1312976075 1874233770 CirclePower143 (by norm_num) (by norm_num)
theorem CirclePower572 : (g^(572:Nat)).val = (1434583057,1273507208) := by
  exact circle_power_even 286 1312976075 1874233770 1434583057 1273507208 CirclePower286 (by norm_num) (by norm_num)
theorem CirclePower573 : (g^(573:Nat)).val = (489589684,671425308) := by
  exact circle_power_odd 572 1434583057 1273507208 489589684 671425308 CirclePower572 (by norm_num) (by norm_num)
theorem CirclePower1146 : (g^(1146:Nat)).val = (522730900,1672033877) := by
  exact circle_power_even 573 489589684 671425308 522730900 1672033877 CirclePower573 (by norm_num) (by norm_num)
theorem CirclePower1147 : (g^(1147:Nat)).val = (178606156,329409971) := by
  exact circle_power_odd 1146 522730900 1672033877 178606156 329409971 CirclePower1146 (by norm_num) (by norm_num)
theorem CirclePower2294 : (g^(2294:Nat)).val = (403996985,1073633660) := by
  exact circle_power_even 1147 178606156 329409971 403996985 1073633660 CirclePower1147 (by norm_num) (by norm_num)
theorem CirclePower2295 : (g^(2295:Nat)).val = (1140469905,131191427) := by
  exact circle_power_odd 2294 403996985 1073633660 1140469905 131191427 CirclePower2294 (by norm_num) (by norm_num)
theorem CirclePower4590 : (g^(4590:Nat)).val = (1560873980,1288426068) := by
  exact circle_power_even 2295 1140469905 131191427 1560873980 1288426068 CirclePower2295 (by norm_num) (by norm_num)
theorem CirclePower9180 : (g^(9180:Nat)).val = (1741524027,1994675725) := by
  exact circle_power_even 4590 1560873980 1288426068 1741524027 1994675725 CirclePower4590 (by norm_num) (by norm_num)
theorem CirclePower9181 : (g^(9181:Nat)).val = (521241953,962807099) := by
  exact circle_power_odd 9180 1741524027 1994675725 521241953 962807099 CirclePower9180 (by norm_num) (by norm_num)
theorem CirclePower18362 : (g^(18362:Nat)).val = (64281475,987467830) := by
  exact circle_power_even 9181 521241953 962807099 64281475 987467830 CirclePower9181 (by norm_num) (by norm_num)
theorem CirclePower18363 : (g^(18363:Nat)).val = (899670141,2012614579) := by
  exact circle_power_odd 18362 64281475 987467830 899670141 2012614579 CirclePower18362 (by norm_num) (by norm_num)
theorem CirclePower36726 : (g^(36726:Nat)).val = (1898992962,1151469029) := by
  exact circle_power_even 18363 899670141 2012614579 1898992962 1151469029 CirclePower18363 (by norm_num) (by norm_num)
theorem CirclePower73452 : (g^(73452:Nat)).val = (2054724505,1421280111) := by
  exact circle_power_even 36726 1898992962 1151469029 2054724505 1421280111 CirclePower36726 (by norm_num) (by norm_num)
theorem CirclePower73453 : (g^(73453:Nat)).val = (1577660965,1338624301) := by
  exact circle_power_odd 73452 2054724505 1421280111 1577660965 1338624301 CirclePower73452 (by norm_num) (by norm_num)
theorem CirclePower146906 : (g^(146906:Nat)).val = (50591569,156209505) := by
  exact circle_power_even 73453 1577660965 1338624301 50591569 156209505 CirclePower73453 (by norm_num) (by norm_num)
theorem CirclePower293812 : (g^(293812:Nat)).val = (1103834799,496597992) := by
  exact circle_power_even 146906 50591569 156209505 1103834799 496597992 CirclePower146906 (by norm_num) (by norm_num)
theorem CirclePower293813 : (g^(293813:Nat)).val = (631384697,413700604) := by
  exact circle_power_odd 293812 1103834799 496597992 631384697 413700604 CirclePower293812 (by norm_num) (by norm_num)
theorem CirclePower587626 : (g^(587626:Nat)).val = (444659300,1219534764) := by
  exact circle_power_even 293813 631384697 413700604 444659300 1219534764 CirclePower293813 (by norm_num) (by norm_num)
theorem CirclePower1175252 : (g^(1175252:Nat)).val = (1296202285,1995802709) := by
  exact circle_power_even 587626 444659300 1219534764 1296202285 1995802709 CirclePower587626 (by norm_num) (by norm_num)
theorem CirclePower2350504 : (g^(2350504:Nat)).val = (1951011546,1437723189) := by
  exact circle_power_even 1175252 1296202285 1995802709 1951011546 1437723189 CirclePower1175252 (by norm_num) (by norm_num)
theorem CirclePower4701008 : (g^(4701008:Nat)).val = (1109630298,38534586) := by
  exact circle_power_even 2350504 1951011546 1437723189 1109630298 38534586 CirclePower2350504 (by norm_num) (by norm_num)
theorem CirclePower9402016 : (g^(9402016:Nat)).val = (1660981154,501231524) := by
  exact circle_power_even 4701008 1109630298 38534586 1660981154 501231524 CirclePower4701008 (by norm_num) (by norm_num)
theorem CirclePower18804032 : (g^(18804032:Nat)).val = (1381138790,1261211726) := by
  exact circle_power_even 9402016 1660981154 501231524 1381138790 1261211726 CirclePower9402016 (by norm_num) (by norm_num)
theorem CirclePower37608064 : (g^(37608064:Nat)).val = (1734590265,463182883) := by
  exact circle_power_even 18804032 1381138790 1261211726 1734590265 463182883 CirclePower18804032 (by norm_num) (by norm_num)
theorem CirclePower75216128 : (g^(75216128:Nat)).val = (1289609303,401815569) := by
  exact circle_power_even 37608064 1734590265 463182883 1289609303 401815569 CirclePower37608064 (by norm_num) (by norm_num)
theorem CirclePower150432256 : (g^(150432256:Nat)).val = (1643032868,1804318195) := by
  exact circle_power_even 75216128 1289609303 401815569 1643032868 1804318195 CirclePower75216128 (by norm_num) (by norm_num)
theorem CirclePower300864512 : (g^(300864512:Nat)).val = (1491115340,189401941) := by
  exact circle_power_even 150432256 1643032868 1804318195 1491115340 189401941 CirclePower150432256 (by norm_num) (by norm_num)
theorem CirclePower601729024 : (g^(601729024:Nat)).val = (1186554367,1514826483) := by
  exact circle_power_even 300864512 1491115340 189401941 1186554367 1514826483 CirclePower300864512 (by norm_num) (by norm_num)
theorem CirclePower129716224 : (g^(129716224:Nat)).val = (968222885,1605753741) := by
  exact circle_power_even 64858112 632657164 1186554367 968222885 1605753741 CirclePower64858112 (by norm_num) (by norm_num)
theorem SecondGeometry21X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨187872,by omega⟩ = (632657164 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(64858112:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower64858112
#print axioms SecondGeometry21X0
theorem SecondGeometry21X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨187874,by omega⟩ = (1186554367 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(601729024:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower601729024
#print axioms SecondGeometry21X1
theorem SecondGeometry21X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨93936,by omega⟩ = (968222885 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(129716224:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower129716224
#print axioms SecondGeometry21X2
end AspisRefine.PinnedArithmetic
