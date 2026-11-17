import AspisPinnedSecondGeometry01
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower20 : (g^(20:Nat)).val = (2087721376,798589519) := by
  exact circle_power_even 10 262087 1403084206 2087721376 798589519 CirclePower10 (by norm_num) (by norm_num)
theorem CirclePower40 : (g^(40:Nat)).val = (1326739366,1694702828) := by
  exact circle_power_even 20 2087721376 798589519 1326739366 1694702828 CirclePower20 (by norm_num) (by norm_num)
theorem CirclePower80 : (g^(80:Nat)).val = (251214192,1557021428) := by
  exact circle_power_even 40 1326739366 1694702828 251214192 1557021428 CirclePower40 (by norm_num) (by norm_num)
theorem CirclePower81 : (g^(81:Nat)).val = (1283630603,1419035398) := by
  exact circle_power_odd 80 251214192 1557021428 1283630603 1419035398 CirclePower80 (by norm_num) (by norm_num)
theorem CirclePower162 : (g^(162:Nat)).val = (154394112,954850232) := by
  exact circle_power_even 81 1283630603 1419035398 154394112 954850232 CirclePower81 (by norm_num) (by norm_num)
theorem CirclePower324 : (g^(324:Nat)).val = (1784332407,479339180) := by
  exact circle_power_even 162 154394112 954850232 1784332407 479339180 CirclePower162 (by norm_num) (by norm_num)
theorem CirclePower325 : (g^(325:Nat)).val = (877962113,214735620) := by
  exact circle_power_odd 324 1784332407 479339180 877962113 214735620 CirclePower324 (by norm_num) (by norm_num)
theorem CirclePower650 : (g^(650:Nat)).val = (1693779873,1488092473) := by
  exact circle_power_even 325 877962113 214735620 1693779873 1488092473 CirclePower325 (by norm_num) (by norm_num)
theorem CirclePower1300 : (g^(1300:Nat)).val = (1678362743,375331126) := by
  exact circle_power_even 650 1693779873 1488092473 1678362743 375331126 CirclePower650 (by norm_num) (by norm_num)
theorem CirclePower2600 : (g^(2600:Nat)).val = (1997464212,2089931530) := by
  exact circle_power_even 1300 1678362743 375331126 1997464212 2089931530 CirclePower1300 (by norm_num) (by norm_num)
theorem CirclePower2601 : (g^(2601:Nat)).val = (244710683,1211230874) := by
  exact circle_power_odd 2600 1997464212 2089931530 244710683 1211230874 CirclePower2600 (by norm_num) (by norm_num)
theorem CirclePower5202 : (g^(5202:Nat)).val = (581681135,1676934535) := by
  exact circle_power_even 2601 244710683 1211230874 581681135 1676934535 CirclePower2601 (by norm_num) (by norm_num)
theorem CirclePower10404 : (g^(10404:Nat)).val = (2099858198,2053287532) := by
  exact circle_power_even 5202 581681135 1676934535 2099858198 2053287532 CirclePower5202 (by norm_num) (by norm_num)
theorem CirclePower20808 : (g^(20808:Nat)).val = (854143931,555283978) := by
  exact circle_power_even 10404 2099858198 2053287532 854143931 555283978 CirclePower10404 (by norm_num) (by norm_num)
theorem CirclePower41616 : (g^(41616:Nat)).val = (708036546,755468404) := by
  exact circle_power_even 20808 854143931 555283978 708036546 755468404 CirclePower20808 (by norm_num) (by norm_num)
theorem CirclePower83232 : (g^(83232:Nat)).val = (1378516506,24676329) := by
  exact circle_power_even 41616 708036546 755468404 1378516506 24676329 CirclePower41616 (by norm_num) (by norm_num)
theorem CirclePower83233 : (g^(83233:Nat)).val = (1955670393,355254531) := by
  exact circle_power_odd 83232 1378516506 24676329 1955670393 355254531 CirclePower83232 (by norm_num) (by norm_num)
theorem CirclePower166466 : (g^(166466:Nat)).val = (669218297,1578667977) := by
  exact circle_power_even 83233 1955670393 355254531 669218297 1578667977 CirclePower83233 (by norm_num) (by norm_num)
theorem CirclePower332932 : (g^(332932:Nat)).val = (818116754,1985008433) := by
  exact circle_power_even 166466 669218297 1578667977 818116754 1985008433 CirclePower166466 (by norm_num) (by norm_num)
theorem CirclePower665864 : (g^(665864:Nat)).val = (1938944101,821743474) := by
  exact circle_power_even 332932 818116754 1985008433 1938944101 821743474 CirclePower332932 (by norm_num) (by norm_num)
theorem CirclePower1331728 : (g^(1331728:Nat)).val = (889246822,779341037) := by
  exact circle_power_even 665864 1938944101 821743474 889246822 779341037 CirclePower665864 (by norm_num) (by norm_num)
theorem CirclePower2663456 : (g^(2663456:Nat)).val = (72847635,405296314) := by
  exact circle_power_even 1331728 889246822 779341037 72847635 405296314 CirclePower1331728 (by norm_num) (by norm_num)
theorem CirclePower5326912 : (g^(5326912:Nat)).val = (176978115,772201085) := by
  exact circle_power_even 2663456 72847635 405296314 176978115 772201085 CirclePower2663456 (by norm_num) (by norm_num)
theorem CirclePower10653824 : (g^(10653824:Nat)).val = (373023519,1335108200) := by
  exact circle_power_even 5326912 176978115 772201085 373023519 1335108200 CirclePower5326912 (by norm_num) (by norm_num)
theorem CirclePower21307648 : (g^(21307648:Nat)).val = (592273328,1383737339) := by
  exact circle_power_even 10653824 373023519 1335108200 592273328 1383737339 CirclePower10653824 (by norm_num) (by norm_num)
theorem CirclePower42615296 : (g^(42615296:Nat)).val = (985739314,1847576389) := by
  exact circle_power_even 21307648 592273328 1383737339 985739314 1847576389 CirclePower21307648 (by norm_num) (by norm_num)
theorem CirclePower85230592 : (g^(85230592:Nat)).val = (1860043272,239529550) := by
  exact circle_power_even 42615296 985739314 1847576389 1860043272 239529550 CirclePower42615296 (by norm_num) (by norm_num)
theorem CirclePower170461184 : (g^(170461184:Nat)).val = (198601114,1881902324) := by
  exact circle_power_even 85230592 1860043272 239529550 198601114 1881902324 CirclePower85230592 (by norm_num) (by norm_num)
theorem CirclePower21 : (g^(21:Nat)).val = (1605013240,168852095) := by
  exact circle_power_odd 20 2087721376 798589519 1605013240 168852095 CirclePower20 (by norm_num) (by norm_num)
theorem CirclePower42 : (g^(42:Nat)).val = (292568953,1233748517) := by
  exact circle_power_even 21 1605013240 168852095 292568953 1233748517 CirclePower21 (by norm_num) (by norm_num)
theorem CirclePower84 : (g^(84:Nat)).val = (1543107831,276086046) := by
  exact circle_power_even 42 292568953 1233748517 1543107831 276086046 CirclePower42 (by norm_num) (by norm_num)
theorem CirclePower168 : (g^(168:Nat)).val = (502934906,432562679) := by
  exact circle_power_even 84 1543107831 276086046 502934906 432562679 CirclePower84 (by norm_num) (by norm_num)
theorem CirclePower336 : (g^(336:Nat)).val = (180537201,1575865056) := by
  exact circle_power_even 168 502934906 432562679 180537201 1575865056 CirclePower168 (by norm_num) (by norm_num)
theorem CirclePower337 : (g^(337:Nat)).val = (488669925,1257664401) := by
  exact circle_power_odd 336 180537201 1575865056 488669925 1257664401 CirclePower336 (by norm_num) (by norm_num)
theorem CirclePower674 : (g^(674:Nat)).val = (1234979028,1183882368) := by
  exact circle_power_even 337 488669925 1257664401 1234979028 1183882368 CirclePower337 (by norm_num) (by norm_num)
theorem CirclePower1348 : (g^(1348:Nat)).val = (1390011110,1152677708) := by
  exact circle_power_even 674 1234979028 1183882368 1390011110 1152677708 CirclePower674 (by norm_num) (by norm_num)
theorem CirclePower1349 : (g^(1349:Nat)).val = (560127906,601740684) := by
  exact circle_power_odd 1348 1390011110 1152677708 560127906 601740684 CirclePower1348 (by norm_num) (by norm_num)
theorem CirclePower2698 : (g^(2698:Nat)).val = (271701094,145881167) := by
  exact circle_power_even 1349 560127906 601740684 271701094 145881167 CirclePower1349 (by norm_num) (by norm_num)
theorem CirclePower5396 : (g^(5396:Nat)).val = (44253766,562428453) := by
  exact circle_power_even 2698 271701094 145881167 44253766 562428453 CirclePower2698 (by norm_num) (by norm_num)
theorem CirclePower10792 : (g^(10792:Nat)).val = (481569505,180327421) := by
  exact circle_power_even 5396 44253766 562428453 481569505 180327421 CirclePower5396 (by norm_num) (by norm_num)
theorem CirclePower10793 : (g^(10793:Nat)).val = (1873047065,176213602) := by
  exact circle_power_odd 10792 481569505 180327421 1873047065 176213602 CirclePower10792 (by norm_num) (by norm_num)
theorem CirclePower21586 : (g^(21586:Nat)).val = (495124798,979822904) := by
  exact circle_power_even 10793 1873047065 176213602 495124798 979822904 CirclePower10793 (by norm_num) (by norm_num)
theorem CirclePower43172 : (g^(43172:Nat)).val = (814144336,300520597) := by
  exact circle_power_even 21586 495124798 979822904 814144336 300520597 CirclePower21586 (by norm_num) (by norm_num)
theorem CirclePower86344 : (g^(86344:Nat)).val = (1276073760,1338292480) := by
  exact circle_power_even 43172 814144336 300520597 1276073760 1338292480 CirclePower43172 (by norm_num) (by norm_num)
theorem CirclePower172688 : (g^(172688:Nat)).val = (20052633,867760739) := by
  exact circle_power_even 86344 1276073760 1338292480 20052633 867760739 CirclePower86344 (by norm_num) (by norm_num)
theorem CirclePower345376 : (g^(345376:Nat)).val = (734533053,1023536741) := by
  exact circle_power_even 172688 20052633 867760739 734533053 1023536741 CirclePower172688 (by norm_num) (by norm_num)
theorem CirclePower345377 : (g^(345377:Nat)).val = (1988154462,1827281415) := by
  exact circle_power_odd 345376 734533053 1023536741 1988154462 1827281415 CirclePower345376 (by norm_num) (by norm_num)
theorem CirclePower690754 : (g^(690754:Nat)).val = (1204008823,2075235005) := by
  exact circle_power_even 345377 1988154462 1827281415 1204008823 2075235005 CirclePower345377 (by norm_num) (by norm_num)
theorem CirclePower1381508 : (g^(1381508:Nat)).val = (1510164533,1266803745) := by
  exact circle_power_even 690754 1204008823 2075235005 1510164533 1266803745 CirclePower690754 (by norm_num) (by norm_num)
theorem CirclePower2763016 : (g^(2763016:Nat)).val = (298905906,1259572672) := by
  exact circle_power_even 1381508 1510164533 1266803745 298905906 1259572672 CirclePower1381508 (by norm_num) (by norm_num)
theorem CirclePower5526032 : (g^(5526032:Nat)).val = (1978926540,292367140) := by
  exact circle_power_even 2763016 298905906 1259572672 1978926540 292367140 CirclePower2763016 (by norm_num) (by norm_num)
theorem CirclePower11052064 : (g^(11052064:Nat)).val = (1667697854,1315581446) := by
  exact circle_power_even 5526032 1978926540 292367140 1667697854 1315581446 CirclePower5526032 (by norm_num) (by norm_num)
theorem CirclePower22104128 : (g^(22104128:Nat)).val = (91238241,9134745) := by
  exact circle_power_even 11052064 1667697854 1315581446 91238241 9134745 CirclePower11052064 (by norm_num) (by norm_num)
theorem CirclePower44208256 : (g^(44208256:Nat)).val = (264229262,1472249337) := by
  exact circle_power_even 22104128 91238241 9134745 264229262 1472249337 CirclePower22104128 (by norm_num) (by norm_num)
theorem CirclePower88416512 : (g^(88416512:Nat)).val = (112885419,1294565709) := by
  exact circle_power_even 44208256 264229262 1472249337 112885419 1294565709 CirclePower44208256 (by norm_num) (by norm_num)
theorem CirclePower176833024 : (g^(176833024:Nat)).val = (654746530,2025539156) := by
  exact circle_power_even 88416512 112885419 1294565709 654746530 2025539156 CirclePower88416512 (by norm_num) (by norm_num)
theorem CirclePower353666048 : (g^(353666048:Nat)).val = (2016116004,1981980520) := by
  exact circle_power_even 176833024 654746530 2025539156 2016116004 1981980520 CirclePower176833024 (by norm_num) (by norm_num)
theorem CirclePower707332096 : (g^(707332096:Nat)).val = (1881902324,1948882533) := by
  exact circle_power_even 353666048 2016116004 1981980520 1881902324 1948882533 CirclePower353666048 (by norm_num) (by norm_num)
theorem CirclePower340922368 : (g^(340922368:Nat)).val = (1816126438,1656030334) := by
  exact circle_power_even 170461184 198601114 1881902324 1816126438 1656030334 CirclePower170461184 (by norm_num) (by norm_num)
theorem SecondGeometry02X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨18984,by omega⟩ = (198601114 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(170461184:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower170461184
#print axioms SecondGeometry02X0
theorem SecondGeometry02X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨18986,by omega⟩ = (1881902324 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(707332096:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower707332096
#print axioms SecondGeometry02X1
theorem SecondGeometry02X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨9492,by omega⟩ = (1816126438 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(340922368:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower340922368
#print axioms SecondGeometry02X2
end AspisRefine.PinnedArithmetic
