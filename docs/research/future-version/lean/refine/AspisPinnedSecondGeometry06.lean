import AspisPinnedSecondGeometry05
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower164 : (g^(164:Nat)).val = (1808739933,169886250) := by
  exact circle_power_even 82 588340926 1971636517 1808739933 169886250 CirclePower82 (by norm_num) (by norm_num)
theorem CirclePower328 : (g^(328:Nat)).val = (926055753,540139726) := by
  exact circle_power_even 164 1808739933 169886250 926055753 540139726 CirclePower164 (by norm_num) (by norm_num)
theorem CirclePower329 : (g^(329:Nat)).val = (1967088239,856881324) := by
  exact circle_power_odd 328 926055753 540139726 1967088239 856881324 CirclePower328 (by norm_num) (by norm_num)
theorem CirclePower658 : (g^(658:Nat)).val = (1942116078,1259378941) := by
  exact circle_power_even 329 1967088239 856881324 1942116078 1259378941 CirclePower329 (by norm_num) (by norm_num)
theorem CirclePower1316 : (g^(1316:Nat)).val = (903495951,1860187544) := by
  exact circle_power_even 658 1942116078 1259378941 903495951 1860187544 CirclePower658 (by norm_num) (by norm_num)
theorem CirclePower1317 : (g^(1317:Nat)).val = (433227907,627213164) := by
  exact circle_power_odd 1316 903495951 1860187544 433227907 627213164 CirclePower1316 (by norm_num) (by norm_num)
theorem CirclePower2634 : (g^(2634:Nat)).val = (903484744,851097307) := by
  exact circle_power_even 1317 433227907 627213164 903484744 851097307 CirclePower1317 (by norm_num) (by norm_num)
theorem CirclePower2635 : (g^(2635:Nat)).val = (345204572,47308175) := by
  exact circle_power_odd 2634 903484744 851097307 345204572 47308175 CirclePower2634 (by norm_num) (by norm_num)
theorem CirclePower5270 : (g^(5270:Nat)).val = (23316024,843211931) := by
  exact circle_power_even 2635 345204572 47308175 23316024 843211931 CirclePower2635 (by norm_num) (by norm_num)
theorem CirclePower5271 : (g^(5271:Nat)).val = (296726170,5007336) := by
  exact circle_power_odd 5270 23316024 843211931 296726170 5007336 CirclePower5270 (by norm_num) (by norm_num)
theorem CirclePower10542 : (g^(10542:Nat)).val = (1210490953,410091638) := by
  exact circle_power_even 5271 296726170 5007336 1210490953 410091638 CirclePower5271 (by norm_num) (by norm_num)
theorem CirclePower21084 : (g^(21084:Nat)).val = (1701161365,1877292140) := by
  exact circle_power_even 10542 1210490953 410091638 1701161365 1877292140 CirclePower10542 (by norm_num) (by norm_num)
theorem CirclePower21085 : (g^(21085:Nat)).val = (993376483,1618144003) := by
  exact circle_power_odd 21084 1701161365 1877292140 993376483 1618144003 CirclePower21084 (by norm_num) (by norm_num)
theorem CirclePower42170 : (g^(42170:Nat)).val = (567372940,1209662916) := by
  exact circle_power_even 21085 993376483 1618144003 567372940 1209662916 CirclePower21085 (by norm_num) (by norm_num)
theorem CirclePower84340 : (g^(84340:Nat)).val = (387677785,1387021411) := by
  exact circle_power_even 42170 567372940 1209662916 387677785 1387021411 CirclePower42170 (by norm_num) (by norm_num)
theorem CirclePower84341 : (g^(84341:Nat)).val = (1801296009,2037676276) := by
  exact circle_power_odd 84340 387677785 1387021411 1801296009 2037676276 CirclePower84340 (by norm_num) (by norm_num)
theorem CirclePower168682 : (g^(168682:Nat)).val = (485978509,1934855705) := by
  exact circle_power_even 84341 1801296009 2037676276 485978509 1934855705 CirclePower84341 (by norm_num) (by norm_num)
theorem CirclePower337364 : (g^(337364:Nat)).val = (1577307997,770509515) := by
  exact circle_power_even 168682 485978509 1934855705 1577307997 770509515 CirclePower168682 (by norm_num) (by norm_num)
theorem CirclePower674728 : (g^(674728:Nat)).val = (711344365,1306985794) := by
  exact circle_power_even 337364 1577307997 770509515 711344365 1306985794 CirclePower337364 (by norm_num) (by norm_num)
theorem CirclePower1349456 : (g^(1349456:Nat)).val = (1052610407,1284820703) := by
  exact circle_power_even 674728 711344365 1306985794 1052610407 1284820703 CirclePower674728 (by norm_num) (by norm_num)
theorem CirclePower2698912 : (g^(2698912:Nat)).val = (576056877,590648549) := by
  exact circle_power_even 1349456 1052610407 1284820703 576056877 590648549 CirclePower1349456 (by norm_num) (by norm_num)
theorem CirclePower5397824 : (g^(5397824:Nat)).val = (157231169,1816877173) := by
  exact circle_power_even 2698912 576056877 590648549 157231169 1816877173 CirclePower2698912 (by norm_num) (by norm_num)
theorem CirclePower10795648 : (g^(10795648:Nat)).val = (1921257934,2056853454) := by
  exact circle_power_even 5397824 157231169 1816877173 1921257934 2056853454 CirclePower5397824 (by norm_num) (by norm_num)
theorem CirclePower21591296 : (g^(21591296:Nat)).val = (2017563519,56187853) := by
  exact circle_power_even 10795648 1921257934 2056853454 2017563519 56187853 CirclePower10795648 (by norm_num) (by norm_num)
theorem CirclePower43182592 : (g^(43182592:Nat)).val = (2028494415,1182498303) := by
  exact circle_power_even 21591296 2017563519 56187853 2028494415 1182498303 CirclePower21591296 (by norm_num) (by norm_num)
theorem CirclePower86365184 : (g^(86365184:Nat)).val = (675735063,605453094) := by
  exact circle_power_even 43182592 2028494415 1182498303 675735063 605453094 CirclePower43182592 (by norm_num) (by norm_num)
theorem CirclePower172730368 : (g^(172730368:Nat)).val = (1075550792,818966560) := by
  exact circle_power_even 86365184 675735063 605453094 1075550792 818966560 CirclePower86365184 (by norm_num) (by norm_num)
theorem CirclePower676 : (g^(676:Nat)).val = (393415872,860368912) := by
  exact circle_power_even 338 1774142499 1307308901 393415872 860368912 CirclePower338 (by norm_num) (by norm_num)
theorem CirclePower1352 : (g^(1352:Nat)).val = (1927061498,1374927155) := by
  exact circle_power_even 676 393415872 860368912 1927061498 1374927155 CirclePower676 (by norm_num) (by norm_num)
theorem CirclePower1353 : (g^(1353:Nat)).val = (571404548,1084309192) := by
  exact circle_power_odd 1352 1927061498 1374927155 571404548 1084309192 CirclePower1352 (by norm_num) (by norm_num)
theorem CirclePower2706 : (g^(2706:Nat)).val = (819000240,1032013379) := by
  exact circle_power_even 1353 571404548 1084309192 819000240 1032013379 CirclePower1353 (by norm_num) (by norm_num)
theorem CirclePower5412 : (g^(5412:Nat)).val = (1898662330,1202657198) := by
  exact circle_power_even 2706 819000240 1032013379 1898662330 1202657198 CirclePower2706 (by norm_num) (by norm_num)
theorem CirclePower5413 : (g^(5413:Nat)).val = (530065306,1066567503) := by
  exact circle_power_odd 5412 1898662330 1202657198 530065306 1066567503 CirclePower5412 (by norm_num) (by norm_num)
theorem CirclePower10826 : (g^(10826:Nat)).val = (1100570976,280426990) := by
  exact circle_power_even 5413 530065306 1066567503 1100570976 280426990 CirclePower5413 (by norm_num) (by norm_num)
theorem CirclePower10827 : (g^(10827:Nat)).val = (1562124591,2036651908) := by
  exact circle_power_odd 10826 1100570976 280426990 1562124591 2036651908 CirclePower10826 (by norm_num) (by norm_num)
theorem CirclePower21654 : (g^(21654:Nat)).val = (1621105167,1343426228) := by
  exact circle_power_even 10827 1562124591 2036651908 1621105167 1343426228 CirclePower10827 (by norm_num) (by norm_num)
theorem CirclePower21655 : (g^(21655:Nat)).val = (1956917346,1958185560) := by
  exact circle_power_odd 21654 1621105167 1343426228 1956917346 1958185560 CirclePower21654 (by norm_num) (by norm_num)
theorem CirclePower43310 : (g^(43310:Nat)).val = (33464228,98501808) := by
  exact circle_power_even 21655 1956917346 1958185560 33464228 98501808 CirclePower21655 (by norm_num) (by norm_num)
theorem CirclePower86620 : (g^(86620:Nat)).val = (1779051552,989821266) := by
  exact circle_power_even 43310 33464228 98501808 1779051552 989821266 CirclePower43310 (by norm_num) (by norm_num)
theorem CirclePower86621 : (g^(86621:Nat)).val = (1587113313,1531462412) := by
  exact circle_power_odd 86620 1779051552 989821266 1587113313 1531462412 CirclePower86620 (by norm_num) (by norm_num)
theorem CirclePower173242 : (g^(173242:Nat)).val = (1563401886,824180308) := by
  exact circle_power_even 86621 1587113313 1531462412 1563401886 824180308 CirclePower86621 (by norm_num) (by norm_num)
theorem CirclePower346484 : (g^(346484:Nat)).val = (1615158129,1405921921) := by
  exact circle_power_even 173242 1563401886 824180308 1615158129 1405921921 CirclePower173242 (by norm_num) (by norm_num)
theorem CirclePower346485 : (g^(346485:Nat)).val = (1939902257,36107289) := by
  exact circle_power_odd 346484 1615158129 1405921921 1939902257 36107289 CirclePower346484 (by norm_num) (by norm_num)
theorem CirclePower692970 : (g^(692970:Nat)).val = (2006328359,1891681377) := by
  exact circle_power_even 346485 1939902257 36107289 2006328359 1891681377 CirclePower346485 (by norm_num) (by norm_num)
theorem CirclePower1385940 : (g^(1385940:Nat)).val = (689025677,877792817) := by
  exact circle_power_even 692970 2006328359 1891681377 689025677 877792817 CirclePower692970 (by norm_num) (by norm_num)
theorem CirclePower2771880 : (g^(2771880:Nat)).val = (1423930618,1949617876) := by
  exact circle_power_even 1385940 689025677 877792817 1423930618 1949617876 CirclePower1385940 (by norm_num) (by norm_num)
theorem CirclePower5543760 : (g^(5543760:Nat)).val = (311207820,1644634605) := by
  exact circle_power_even 2771880 1423930618 1949617876 311207820 1644634605 CirclePower2771880 (by norm_num) (by norm_num)
theorem CirclePower11087520 : (g^(11087520:Nat)).val = (1123040380,296862462) := by
  exact circle_power_even 5543760 311207820 1644634605 1123040380 296862462 CirclePower5543760 (by norm_num) (by norm_num)
theorem CirclePower22175040 : (g^(22175040:Nat)).val = (328710821,509457018) := by
  exact circle_power_even 11087520 1123040380 296862462 328710821 509457018 CirclePower11087520 (by norm_num) (by norm_num)
theorem CirclePower44350080 : (g^(44350080:Nat)).val = (1869863737,2102994911) := by
  exact circle_power_even 22175040 328710821 509457018 1869863737 2102994911 CirclePower22175040 (by norm_num) (by norm_num)
theorem CirclePower88700160 : (g^(88700160:Nat)).val = (2146949002,1787745798) := by
  exact circle_power_even 44350080 1869863737 2102994911 2146949002 1787745798 CirclePower44350080 (by norm_num) (by norm_num)
theorem CirclePower177400320 : (g^(177400320:Nat)).val = (459901947,371255629) := by
  exact circle_power_even 88700160 2146949002 1787745798 459901947 371255629 CirclePower88700160 (by norm_num) (by norm_num)
theorem CirclePower354800640 : (g^(354800640:Nat)).val = (815713373,1250393039) := by
  exact circle_power_even 177400320 459901947 371255629 815713373 1250393039 CirclePower177400320 (by norm_num) (by norm_num)
theorem CirclePower709601280 : (g^(709601280:Nat)).val = (818966560,1071932855) := by
  exact circle_power_even 354800640 815713373 1250393039 818966560 1071932855 CirclePower354800640 (by norm_num) (by norm_num)
theorem CirclePower345460736 : (g^(345460736:Nat)).val = (277653751,332074940) := by
  exact circle_power_even 172730368 1075550792 818966560 277653751 332074940 CirclePower172730368 (by norm_num) (by norm_num)
theorem SecondGeometry06X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨190760,by omega⟩ = (1075550792 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(172730368:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower172730368
#print axioms SecondGeometry06X0
theorem SecondGeometry06X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨190762,by omega⟩ = (818966560 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(709601280:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower709601280
#print axioms SecondGeometry06X1
theorem SecondGeometry06X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨95380,by omega⟩ = (277653751 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(345460736:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower345460736
#print axioms SecondGeometry06X2
end AspisRefine.PinnedArithmetic
