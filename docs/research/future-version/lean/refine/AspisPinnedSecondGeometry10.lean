import AspisPinnedSecondGeometry09
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower19 : (g^(19:Nat)).val = (303421323,878022334) := by
  exact circle_power_odd 18 1273447563 566016170 303421323 878022334 CirclePower18 (by norm_num) (by norm_num)
theorem CirclePower38 : (g^(38:Nat)).val = (1101912995,1017254605) := by
  exact circle_power_even 19 303421323 878022334 1101912995 1017254605 CirclePower19 (by norm_num) (by norm_num)
theorem CirclePower39 : (g^(39:Nat)).val = (1144034002,1214860270) := by
  exact circle_power_odd 38 1101912995 1017254605 1144034002 1214860270 CirclePower38 (by norm_num) (by norm_num)
theorem CirclePower78 : (g^(78:Nat)).val = (781174115,499310652) := by
  exact circle_power_even 39 1144034002 1214860270 781174115 499310652 CirclePower39 (by norm_num) (by norm_num)
theorem CirclePower156 : (g^(156:Nat)).val = (58128200,444904138) := by
  exact circle_power_even 78 781174115 499310652 58128200 444904138 CirclePower78 (by norm_num) (by norm_num)
theorem CirclePower312 : (g^(312:Nat)).val = (715656401,189653281) := by
  exact circle_power_even 156 58128200 444904138 715656401 189653281 CirclePower156 (by norm_num) (by norm_num)
theorem CirclePower624 : (g^(624:Nat)).val = (1784074070,421362258) := by
  exact circle_power_even 312 715656401 189653281 1784074070 421362258 CirclePower312 (by norm_num) (by norm_num)
theorem CirclePower1248 : (g^(1248:Nat)).val = (202925653,1282518697) := by
  exact circle_power_even 624 1784074070 421362258 202925653 1282518697 CirclePower624 (by norm_num) (by norm_num)
theorem CirclePower2496 : (g^(2496:Nat)).val = (603512862,13573590) := by
  exact circle_power_even 1248 202925653 1282518697 603512862 13573590 CirclePower1248 (by norm_num) (by norm_num)
theorem CirclePower4992 : (g^(4992:Nat)).val = (2028012531,2010507233) := by
  exact circle_power_even 2496 603512862 13573590 2028012531 2010507233 CirclePower2496 (by norm_num) (by norm_num)
theorem CirclePower9984 : (g^(9984:Nat)).val = (1723471681,1868423509) := by
  exact circle_power_even 4992 2028012531 2010507233 1723471681 1868423509 CirclePower4992 (by norm_num) (by norm_num)
theorem CirclePower9985 : (g^(9985:Nat)).val = (2101555699,1236020776) := by
  exact circle_power_odd 9984 1723471681 1868423509 2101555699 1236020776 CirclePower9984 (by norm_num) (by norm_num)
theorem CirclePower19970 : (g^(19970:Nat)).val = (1863097084,262968279) := by
  exact circle_power_even 9985 2101555699 1236020776 1863097084 262968279 CirclePower9985 (by norm_num) (by norm_num)
theorem CirclePower39940 : (g^(39940:Nat)).val = (462949430,1727799809) := by
  exact circle_power_even 19970 1863097084 262968279 462949430 1727799809 CirclePower19970 (by norm_num) (by norm_num)
theorem CirclePower79880 : (g^(79880:Nat)).val = (1431300686,1495628091) := by
  exact circle_power_even 39940 462949430 1727799809 1431300686 1495628091 CirclePower39940 (by norm_num) (by norm_num)
theorem CirclePower159760 : (g^(159760:Nat)).val = (1860569520,1270141334) := by
  exact circle_power_even 79880 1431300686 1495628091 1860569520 1270141334 CirclePower79880 (by norm_num) (by norm_num)
theorem CirclePower319520 : (g^(319520:Nat)).val = (291876387,1410572225) := by
  exact circle_power_even 159760 1860569520 1270141334 291876387 1410572225 CirclePower159760 (by norm_num) (by norm_num)
theorem CirclePower639040 : (g^(639040:Nat)).val = (215865247,1907152112) := by
  exact circle_power_even 319520 291876387 1410572225 215865247 1907152112 CirclePower319520 (by norm_num) (by norm_num)
theorem CirclePower1278080 : (g^(1278080:Nat)).val = (1322982228,1066799575) := by
  exact circle_power_even 639040 215865247 1907152112 1322982228 1066799575 CirclePower639040 (by norm_num) (by norm_num)
theorem CirclePower2556160 : (g^(2556160:Nat)).val = (1248765915,980526466) := by
  exact circle_power_even 1278080 1322982228 1066799575 1248765915 980526466 CirclePower1278080 (by norm_num) (by norm_num)
theorem CirclePower5112320 : (g^(5112320:Nat)).val = (1796705838,1813068903) := by
  exact circle_power_even 2556160 1248765915 980526466 1796705838 1813068903 CirclePower2556160 (by norm_num) (by norm_num)
theorem CirclePower10224640 : (g^(10224640:Nat)).val = (1370025117,512397383) := by
  exact circle_power_even 5112320 1796705838 1813068903 1370025117 512397383 CirclePower5112320 (by norm_num) (by norm_num)
theorem CirclePower20449280 : (g^(20449280:Nat)).val = (1840579932,1646254676) := by
  exact circle_power_even 10224640 1370025117 512397383 1840579932 1646254676 CirclePower10224640 (by norm_num) (by norm_num)
theorem CirclePower32 : (g^(32:Nat)).val = (334835419,1444967316) := by
  exact circle_power_even 16 708158977 683185920 334835419 1444967316 CirclePower16 (by norm_num) (by norm_num)
theorem CirclePower33 : (g^(33:Nat)).val = (1913739346,534400073) := by
  exact circle_power_odd 32 334835419 1444967316 1913739346 534400073 CirclePower32 (by norm_num) (by norm_num)
theorem CirclePower66 : (g^(66:Nat)).val = (235324384,1522698391) := by
  exact circle_power_even 33 1913739346 534400073 235324384 1522698391 CirclePower33 (by norm_num) (by norm_num)
theorem CirclePower132 : (g^(132:Nat)).val = (198245992,796735524) := by
  exact circle_power_even 66 235324384 1522698391 198245992 796735524 CirclePower66 (by norm_num) (by norm_num)
theorem CirclePower264 : (g^(264:Nat)).val = (768841324,1818863266) := by
  exact circle_power_even 132 198245992 796735524 768841324 1818863266 CirclePower132 (by norm_num) (by norm_num)
theorem CirclePower265 : (g^(265:Nat)).val = (663717594,300942251) := by
  exact circle_power_odd 264 768841324 1818863266 663717594 300942251 CirclePower264 (by norm_num) (by norm_num)
theorem CirclePower530 : (g^(530:Nat)).val = (1302204800,247316364) := by
  exact circle_power_even 265 663717594 300942251 1302204800 247316364 CirclePower265 (by norm_num) (by norm_num)
theorem CirclePower531 : (g^(531:Nat)).val = (396841239,1761723662) := by
  exact circle_power_odd 530 1302204800 247316364 396841239 1761723662 CirclePower530 (by norm_num) (by norm_num)
theorem CirclePower1062 : (g^(1062:Nat)).val = (404821973,1075277055) := by
  exact circle_power_even 531 396841239 1761723662 404821973 1075277055 CirclePower531 (by norm_num) (by norm_num)
theorem CirclePower1063 : (g^(1063:Nat)).val = (1968865598,1700766466) := by
  exact circle_power_odd 1062 404821973 1075277055 1968865598 1700766466 CirclePower1062 (by norm_num) (by norm_num)
theorem CirclePower2126 : (g^(2126:Nat)).val = (1893629583,669329965) := by
  exact circle_power_even 1063 1968865598 1700766466 1893629583 669329965 CirclePower1063 (by norm_num) (by norm_num)
theorem CirclePower4252 : (g^(4252:Nat)).val = (70772790,1945183715) := by
  exact circle_power_even 2126 1893629583 669329965 70772790 1945183715 CirclePower2126 (by norm_num) (by norm_num)
theorem CirclePower8504 : (g^(8504:Nat)).val = (334693540,1704314378) := by
  exact circle_power_even 4252 70772790 1945183715 334693540 1704314378 CirclePower4252 (by norm_num) (by norm_num)
theorem CirclePower17008 : (g^(17008:Nat)).val = (1427306407,1757167524) := by
  exact circle_power_even 8504 334693540 1704314378 1427306407 1757167524 CirclePower8504 (by norm_num) (by norm_num)
theorem CirclePower34016 : (g^(34016:Nat)).val = (1127597396,1320324792) := by
  exact circle_power_even 17008 1427306407 1757167524 1127597396 1320324792 CirclePower17008 (by norm_num) (by norm_num)
theorem CirclePower68032 : (g^(68032:Nat)).val = (1348045172,799663276) := by
  exact circle_power_even 34016 1127597396 1320324792 1348045172 799663276 CirclePower34016 (by norm_num) (by norm_num)
theorem CirclePower136064 : (g^(136064:Nat)).val = (499846661,1143365719) := by
  exact circle_power_even 68032 1348045172 799663276 499846661 1143365719 CirclePower68032 (by norm_num) (by norm_num)
theorem CirclePower272128 : (g^(272128:Nat)).val = (1262723362,2075976628) := by
  exact circle_power_even 136064 499846661 1143365719 1262723362 2075976628 CirclePower136064 (by norm_num) (by norm_num)
theorem CirclePower272129 : (g^(272129:Nat)).val = (2011564027,3881518) := by
  exact circle_power_odd 272128 1262723362 2075976628 2011564027 3881518 CirclePower272128 (by norm_num) (by norm_num)
theorem CirclePower544258 : (g^(544258:Nat)).val = (1126566057,6917954) := by
  exact circle_power_even 272129 2011564027 3881518 1126566057 6917954 CirclePower272129 (by norm_num) (by norm_num)
theorem CirclePower1088516 : (g^(1088516:Nat)).val = (1466021853,945423832) := by
  exact circle_power_even 544258 1126566057 6917954 1466021853 945423832 CirclePower544258 (by norm_num) (by norm_num)
theorem CirclePower2177032 : (g^(2177032:Nat)).val = (375237286,174674231) := by
  exact circle_power_even 1088516 1466021853 945423832 375237286 174674231 CirclePower1088516 (by norm_num) (by norm_num)
theorem CirclePower4354064 : (g^(4354064:Nat)).val = (1955247534,1510723595) := by
  exact circle_power_even 2177032 375237286 174674231 1955247534 1510723595 CirclePower2177032 (by norm_num) (by norm_num)
theorem CirclePower8708128 : (g^(8708128:Nat)).val = (1967588288,68349728) := by
  exact circle_power_even 4354064 1955247534 1510723595 1967588288 68349728 CirclePower4354064 (by norm_num) (by norm_num)
theorem CirclePower17416256 : (g^(17416256:Nat)).val = (267395,2033750628) := by
  exact circle_power_even 8708128 1967588288 68349728 267395 2033750628 CirclePower8708128 (by norm_num) (by norm_num)
theorem CirclePower34832512 : (g^(34832512:Nat)).val = (1266251347,2045586618) := by
  exact circle_power_even 17416256 267395 2033750628 1266251347 2045586618 CirclePower17416256 (by norm_num) (by norm_num)
theorem CirclePower69665024 : (g^(69665024:Nat)).val = (1062130088,144953051) := by
  exact circle_power_even 34832512 1266251347 2045586618 1062130088 144953051 CirclePower34832512 (by norm_num) (by norm_num)
theorem CirclePower139330048 : (g^(139330048:Nat)).val = (2059864659,784398593) := by
  exact circle_power_even 69665024 1062130088 144953051 2059864659 784398593 CirclePower69665024 (by norm_num) (by norm_num)
theorem CirclePower278660096 : (g^(278660096:Nat)).val = (1047687219,1372900577) := by
  exact circle_power_even 139330048 2059864659 784398593 1047687219 1372900577 CirclePower139330048 (by norm_num) (by norm_num)
theorem CirclePower557320192 : (g^(557320192:Nat)).val = (1646254676,306903715) := by
  exact circle_power_even 278660096 1047687219 1372900577 1646254676 306903715 CirclePower278660096 (by norm_num) (by norm_num)
theorem CirclePower40898560 : (g^(40898560:Nat)).val = (343411812,812121733) := by
  exact circle_power_even 20449280 1840579932 1646254676 343411812 812121733 CirclePower20449280 (by norm_num) (by norm_num)
theorem SecondGeometry10X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨3648,by omega⟩ = (1840579932 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(20449280:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower20449280
#print axioms SecondGeometry10X0
theorem SecondGeometry10X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨3650,by omega⟩ = (1646254676 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(557320192:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower557320192
#print axioms SecondGeometry10X1
theorem SecondGeometry10X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨1824,by omega⟩ = (343411812 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(40898560:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower40898560
#print axioms SecondGeometry10X2
end AspisRefine.PinnedArithmetic
