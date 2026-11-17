import AspisPinnedSecondGeometry19
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower89 : (g^(89:Nat)).val = (797347039,1803718760) := by
  exact circle_power_odd 88 611478089 464063968 797347039 1803718760 CirclePower88 (by norm_num) (by norm_num)
theorem CirclePower178 : (g^(178:Nat)).val = (1966870087,1210006847) := by
  exact circle_power_even 89 797347039 1803718760 1966870087 1210006847 CirclePower89 (by norm_num) (by norm_num)
theorem CirclePower179 : (g^(179:Nat)).val = (64917534,1646995590) := by
  exact circle_power_odd 178 1966870087 1210006847 64917534 1646995590 CirclePower178 (by norm_num) (by norm_num)
theorem CirclePower358 : (g^(358:Nat)).val = (1922001538,34318354) := by
  exact circle_power_even 179 64917534 1646995590 1922001538 34318354 CirclePower179 (by norm_num) (by norm_num)
theorem CirclePower359 : (g^(359:Nat)).val = (1272967278,2025901232) := by
  exact circle_power_odd 358 1922001538 34318354 1272967278 2025901232 CirclePower358 (by norm_num) (by norm_num)
theorem CirclePower718 : (g^(718:Nat)).val = (1155058076,256007307) := by
  exact circle_power_even 359 1272967278 2025901232 1155058076 256007307 CirclePower359 (by norm_num) (by norm_num)
theorem CirclePower1436 : (g^(1436:Nat)).val = (907819230,1630355909) := by
  exact circle_power_even 718 1155058076 256007307 907819230 1630355909 CirclePower718 (by norm_num) (by norm_num)
theorem CirclePower1437 : (g^(1437:Nat)).val = (1917935500,1648634731) := by
  exact circle_power_odd 1436 907819230 1630355909 1917935500 1648634731 CirclePower1436 (by norm_num) (by norm_num)
theorem CirclePower2874 : (g^(2874:Nat)).val = (1622455545,134563163) := by
  exact circle_power_even 1437 1917935500 1648634731 1622455545 134563163 CirclePower1437 (by norm_num) (by norm_num)
theorem CirclePower5748 : (g^(5748:Nat)).val = (240013705,1474261135) := by
  exact circle_power_even 2874 1622455545 134563163 240013705 1474261135 CirclePower2874 (by norm_num) (by norm_num)
theorem CirclePower11496 : (g^(11496:Nat)).val = (236624420,1093230577) := by
  exact circle_power_even 5748 240013705 1474261135 236624420 1093230577 CirclePower5748 (by norm_num) (by norm_num)
theorem CirclePower22992 : (g^(22992:Nat)).val = (995776669,39916164) := by
  exact circle_power_even 11496 236624420 1093230577 995776669 39916164 CirclePower11496 (by norm_num) (by norm_num)
theorem CirclePower22993 : (g^(22993:Nat)).val = (740940892,300091344) := by
  exact circle_power_odd 22992 995776669 39916164 740940892 300091344 CirclePower22992 (by norm_num) (by norm_num)
theorem CirclePower45986 : (g^(45986:Nat)).val = (80096383,496166374) := by
  exact circle_power_even 22993 740940892 300091344 80096383 496166374 CirclePower22993 (by norm_num) (by norm_num)
theorem CirclePower91972 : (g^(91972:Nat)).val = (683342132,683928473) := by
  exact circle_power_even 45986 80096383 496166374 683342132 683928473 CirclePower45986 (by norm_num) (by norm_num)
theorem CirclePower183944 : (g^(183944:Nat)).val = (1043873500,1949098887) := by
  exact circle_power_even 91972 683342132 683928473 1043873500 1949098887 CirclePower91972 (by norm_num) (by norm_num)
theorem CirclePower183945 : (g^(183945:Nat)).val = (1053361719,16495553) := by
  exact circle_power_odd 183944 1043873500 1949098887 1053361719 16495553 CirclePower183944 (by norm_num) (by norm_num)
theorem CirclePower367890 : (g^(367890:Nat)).val = (178336535,2057123241) := by
  exact circle_power_even 183945 1053361719 16495553 178336535 2057123241 CirclePower183945 (by norm_num) (by norm_num)
theorem CirclePower735780 : (g^(735780:Nat)).val = (872697373,1922064412) := by
  exact circle_power_even 367890 178336535 2057123241 872697373 1922064412 CirclePower367890 (by norm_num) (by norm_num)
theorem CirclePower1471560 : (g^(1471560:Nat)).val = (1271029194,759421257) := by
  exact circle_power_even 735780 872697373 1922064412 1271029194 759421257 CirclePower735780 (by norm_num) (by norm_num)
theorem CirclePower2943120 : (g^(2943120:Nat)).val = (582394082,153807830) := by
  exact circle_power_even 1471560 1271029194 759421257 582394082 153807830 CirclePower1471560 (by norm_num) (by norm_num)
theorem CirclePower5886240 : (g^(5886240:Nat)).val = (1874502427,131390524) := by
  exact circle_power_even 2943120 582394082 153807830 1874502427 131390524 CirclePower2943120 (by norm_num) (by norm_num)
theorem CirclePower11772480 : (g^(11772480:Nat)).val = (1834766269,1412882741) := by
  exact circle_power_even 5886240 1874502427 131390524 1834766269 1412882741 CirclePower5886240 (by norm_num) (by norm_num)
theorem CirclePower23544960 : (g^(23544960:Nat)).val = (1882937299,1208364449) := by
  exact circle_power_even 11772480 1834766269 1412882741 1882937299 1208364449 CirclePower11772480 (by norm_num) (by norm_num)
theorem CirclePower47089920 : (g^(47089920:Nat)).val = (932583995,1404452296) := by
  exact circle_power_even 23544960 1882937299 1208364449 932583995 1404452296 CirclePower23544960 (by norm_num) (by norm_num)
theorem CirclePower94179840 : (g^(94179840:Nat)).val = (1676636241,966921400) := by
  exact circle_power_even 47089920 932583995 1404452296 1676636241 966921400 CirclePower47089920 (by norm_num) (by norm_num)
theorem CirclePower188359680 : (g^(188359680:Nat)).val = (957757064,758863465) := by
  exact circle_power_even 94179840 1676636241 966921400 957757064 758863465 CirclePower94179840 (by norm_num) (by norm_num)
theorem CirclePower376719360 : (g^(376719360:Nat)).val = (686221655,1541711733) := by
  exact circle_power_even 188359680 957757064 758863465 686221655 1541711733 CirclePower188359680 (by norm_num) (by norm_num)
theorem CirclePower217 : (g^(217:Nat)).val = (2139901027,71265922) := by
  exact circle_power_odd 216 1396449152 728546296 2139901027 71265922 CirclePower216 (by norm_num) (by norm_num)
theorem CirclePower434 : (g^(434:Nat)).val = (945282890,1431558057) := by
  exact circle_power_even 217 2139901027 71265922 945282890 1431558057 CirclePower217 (by norm_num) (by norm_num)
theorem CirclePower435 : (g^(435:Nat)).val = (877222603,1715172086) := by
  exact circle_power_odd 434 945282890 1431558057 877222603 1715172086 CirclePower434 (by norm_num) (by norm_num)
theorem CirclePower870 : (g^(870:Nat)).val = (1789542798,1122944099) := by
  exact circle_power_even 435 877222603 1715172086 1789542798 1122944099 CirclePower435 (by norm_num) (by norm_num)
theorem CirclePower871 : (g^(871:Nat)).val = (1880155467,225704048) := by
  exact circle_power_odd 870 1789542798 1122944099 1880155467 225704048 CirclePower870 (by norm_num) (by norm_num)
theorem CirclePower1742 : (g^(1742:Nat)).val = (1907994350,33190293) := by
  exact circle_power_even 871 1880155467 225704048 1907994350 33190293 CirclePower871 (by norm_num) (by norm_num)
theorem CirclePower3484 : (g^(3484:Nat)).val = (421435130,1458547439) := by
  exact circle_power_even 1742 1907994350 33190293 421435130 1458547439 CirclePower1742 (by norm_num) (by norm_num)
theorem CirclePower3485 : (g^(3485:Nat)).val = (2102403917,1254958061) := by
  exact circle_power_odd 3484 421435130 1458547439 2102403917 1254958061 CirclePower3484 (by norm_num) (by norm_num)
theorem CirclePower6970 : (g^(6970:Nat)).val = (56211600,265338477) := by
  exact circle_power_even 3485 2102403917 1254958061 56211600 265338477 CirclePower3485 (by norm_num) (by norm_num)
theorem CirclePower13940 : (g^(13940:Nat)).val = (1921747219,1395711857) := by
  exact circle_power_even 6970 56211600 265338477 1921747219 1395711857 CirclePower6970 (by norm_num) (by norm_num)
theorem CirclePower27880 : (g^(27880:Nat)).val = (1829828446,100829979) := by
  exact circle_power_even 13940 1921747219 1395711857 1829828446 100829979 CirclePower13940 (by norm_num) (by norm_num)
theorem CirclePower55760 : (g^(55760:Nat)).val = (124443680,1038757531) := by
  exact circle_power_even 27880 1829828446 100829979 124443680 1038757531 CirclePower27880 (by norm_num) (by norm_num)
theorem CirclePower55761 : (g^(55761:Nat)).val = (1150284409,615668850) := by
  exact circle_power_odd 55760 124443680 1038757531 1150284409 615668850 CirclePower55760 (by norm_num) (by norm_num)
theorem CirclePower111522 : (g^(111522:Nat)).val = (1797333349,1712256907) := by
  exact circle_power_even 55761 1150284409 615668850 1797333349 1712256907 CirclePower55761 (by norm_num) (by norm_num)
theorem CirclePower223044 : (g^(223044:Nat)).val = (1344093314,307037316) := by
  exact circle_power_even 111522 1797333349 1712256907 1344093314 307037316 CirclePower111522 (by norm_num) (by norm_num)
theorem CirclePower446088 : (g^(446088:Nat)).val = (1808500903,1294407656) := by
  exact circle_power_even 223044 1344093314 307037316 1808500903 1294407656 CirclePower223044 (by norm_num) (by norm_num)
theorem CirclePower446089 : (g^(446089:Nat)).val = (150677086,254580464) := by
  exact circle_power_odd 446088 1808500903 1294407656 150677086 254580464 CirclePower446088 (by norm_num) (by norm_num)
theorem CirclePower892178 : (g^(892178:Nat)).val = (1164621871,1582249750) := by
  exact circle_power_even 446089 150677086 254580464 1164621871 1582249750 CirclePower446089 (by norm_num) (by norm_num)
theorem CirclePower1784356 : (g^(1784356:Nat)).val = (237633627,1623753748) := by
  exact circle_power_even 892178 1164621871 1582249750 237633627 1623753748 CirclePower892178 (by norm_num) (by norm_num)
theorem CirclePower3568712 : (g^(3568712:Nat)).val = (651869289,1787381564) := by
  exact circle_power_even 1784356 237633627 1623753748 651869289 1787381564 CirclePower1784356 (by norm_num) (by norm_num)
theorem CirclePower7137424 : (g^(7137424:Nat)).val = (1251176819,1746546368) := by
  exact circle_power_even 3568712 651869289 1787381564 1251176819 1746546368 CirclePower3568712 (by norm_num) (by norm_num)
theorem CirclePower14274848 : (g^(14274848:Nat)).val = (1201126745,1318689595) := by
  exact circle_power_even 7137424 1251176819 1746546368 1201126745 1318689595 CirclePower7137424 (by norm_num) (by norm_num)
theorem CirclePower28549696 : (g^(28549696:Nat)).val = (1646994882,663343153) := by
  exact circle_power_even 14274848 1201126745 1318689595 1646994882 663343153 CirclePower14274848 (by norm_num) (by norm_num)
theorem CirclePower57099392 : (g^(57099392:Nat)).val = (269455041,1948869370) := by
  exact circle_power_even 28549696 1646994882 663343153 269455041 1948869370 CirclePower28549696 (by norm_num) (by norm_num)
theorem CirclePower114198784 : (g^(114198784:Nat)).val = (1484334633,111618688) := by
  exact circle_power_even 57099392 269455041 1948869370 1484334633 111618688 CirclePower57099392 (by norm_num) (by norm_num)
theorem CirclePower228397568 : (g^(228397568:Nat)).val = (187855719,2019299187) := by
  exact circle_power_even 114198784 1484334633 111618688 187855719 2019299187 CirclePower114198784 (by norm_num) (by norm_num)
theorem CirclePower456795136 : (g^(456795136:Nat)).val = (1182328401,267416613) := by
  exact circle_power_even 228397568 187855719 2019299187 1182328401 267416613 CirclePower228397568 (by norm_num) (by norm_num)
theorem CirclePower913590272 : (g^(913590272:Nat)).val = (1541711733,1461261992) := by
  exact circle_power_even 456795136 1182328401 267416613 1541711733 1461261992 CirclePower456795136 (by norm_num) (by norm_num)
theorem CirclePower753438720 : (g^(753438720:Nat)).val = (875224046,1597194482) := by
  exact circle_power_even 376719360 686221655 1541711733 875224046 1597194482 CirclePower376719360 (by norm_num) (by norm_num)
theorem SecondGeometry20X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨71476,by omega⟩ = (686221655 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(376719360:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower376719360
#print axioms SecondGeometry20X0
theorem SecondGeometry20X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨71478,by omega⟩ = (1541711733 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(913590272:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower913590272
#print axioms SecondGeometry20X1
theorem SecondGeometry20X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨35738,by omega⟩ = (875224046 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(753438720:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower753438720
#print axioms SecondGeometry20X2
end AspisRefine.PinnedArithmetic
