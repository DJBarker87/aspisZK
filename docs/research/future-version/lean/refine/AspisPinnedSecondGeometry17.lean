import AspisPinnedSecondGeometry16
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower59 : (g^(59:Nat)).val = (329531323,1831382818) := by
  exact circle_power_odd 58 1487208781 1372260843 329531323 1831382818 CirclePower58 (by norm_num) (by norm_num)
theorem CirclePower118 : (g^(118:Nat)).val = (2029146254,280154270) := by
  exact circle_power_even 59 329531323 1831382818 2029146254 280154270 CirclePower59 (by norm_num) (by norm_num)
theorem CirclePower236 : (g^(236:Nat)).val = (1882349838,1929949081) := by
  exact circle_power_even 118 2029146254 280154270 1882349838 1929949081 CirclePower118 (by norm_num) (by norm_num)
theorem CirclePower472 : (g^(472:Nat)).val = (1631040737,1802692420) := by
  exact circle_power_even 236 1882349838 1929949081 1631040737 1802692420 CirclePower236 (by norm_num) (by norm_num)
theorem CirclePower473 : (g^(473:Nat)).val = (1754927637,1983922795) := by
  exact circle_power_odd 472 1631040737 1802692420 1754927637 1983922795 CirclePower472 (by norm_num) (by norm_num)
theorem CirclePower946 : (g^(946:Nat)).val = (1342970141,165874054) := by
  exact circle_power_even 473 1754927637 1983922795 1342970141 165874054 CirclePower473 (by norm_num) (by norm_num)
theorem CirclePower1892 : (g^(1892:Nat)).val = (1585159075,1178205878) := by
  exact circle_power_even 946 1342970141 165874054 1585159075 1178205878 CirclePower946 (by norm_num) (by norm_num)
theorem CirclePower3784 : (g^(3784:Nat)).val = (1308466044,2061209628) := by
  exact circle_power_even 1892 1585159075 1178205878 1308466044 2061209628 CirclePower1892 (by norm_num) (by norm_num)
theorem CirclePower3785 : (g^(3785:Nat)).val = (288860590,1718409475) := by
  exact circle_power_odd 3784 1308466044 2061209628 288860590 1718409475 CirclePower3784 (by norm_num) (by norm_num)
theorem CirclePower7570 : (g^(7570:Nat)).val = (1863853844,861205713) := by
  exact circle_power_even 3785 288860590 1718409475 1863853844 861205713 CirclePower3785 (by norm_num) (by norm_num)
theorem CirclePower7571 : (g^(7571:Nat)).val = (68441537,1441625428) := by
  exact circle_power_odd 7570 1863853844 861205713 68441537 1441625428 CirclePower7570 (by norm_num) (by norm_num)
theorem CirclePower15142 : (g^(15142:Nat)).val = (369494063,982439252) := by
  exact circle_power_even 7571 68441537 1441625428 369494063 982439252 CirclePower7571 (by norm_num) (by norm_num)
theorem CirclePower15143 : (g^(15143:Nat)).val = (159718846,34436703) := by
  exact circle_power_odd 15142 369494063 982439252 159718846 34436703 CirclePower15142 (by norm_num) (by norm_num)
theorem CirclePower30286 : (g^(30286:Nat)).val = (254523204,1171350679) := by
  exact circle_power_even 15143 159718846 34436703 254523204 1171350679 CirclePower15143 (by norm_num) (by norm_num)
theorem CirclePower60572 : (g^(60572:Nat)).val = (464334819,39065192) := by
  exact circle_power_even 30286 254523204 1171350679 464334819 39065192 CirclePower30286 (by norm_num) (by norm_num)
theorem CirclePower121144 : (g^(121144:Nat)).val = (1400781727,988525294) := by
  exact circle_power_even 60572 464334819 39065192 1400781727 988525294 CirclePower60572 (by norm_num) (by norm_num)
theorem CirclePower242288 : (g^(242288:Nat)).val = (498711841,409459357) := by
  exact circle_power_even 121144 1400781727 988525294 498711841 409459357 CirclePower121144 (by norm_num) (by norm_num)
theorem CirclePower242289 : (g^(242289:Nat)).val = (609504870,1910269998) := by
  exact circle_power_odd 242288 498711841 409459357 609504870 1910269998 CirclePower242288 (by norm_num) (by norm_num)
theorem CirclePower484578 : (g^(484578:Nat)).val = (176416904,435225605) := by
  exact circle_power_even 242289 609504870 1910269998 176416904 435225605 CirclePower242289 (by norm_num) (by norm_num)
theorem CirclePower969156 : (g^(969156:Nat)).val = (1585961224,1824421253) := by
  exact circle_power_even 484578 176416904 435225605 1585961224 1824421253 CirclePower484578 (by norm_num) (by norm_num)
theorem CirclePower1938312 : (g^(1938312:Nat)).val = (142429794,1845977455) := by
  exact circle_power_even 969156 1585961224 1824421253 142429794 1845977455 CirclePower969156 (by norm_num) (by norm_num)
theorem CirclePower3876624 : (g^(3876624:Nat)).val = (143131638,1644467797) := by
  exact circle_power_even 1938312 142429794 1845977455 143131638 1644467797 CirclePower1938312 (by norm_num) (by norm_num)
theorem CirclePower7753248 : (g^(7753248:Nat)).val = (738362069,330812407) := by
  exact circle_power_even 3876624 143131638 1644467797 738362069 330812407 CirclePower3876624 (by norm_num) (by norm_num)
theorem CirclePower15506496 : (g^(15506496:Nat)).val = (715488879,543909709) := by
  exact circle_power_even 7753248 738362069 330812407 715488879 543909709 CirclePower7753248 (by norm_num) (by norm_num)
theorem CirclePower31012992 : (g^(31012992:Nat)).val = (1736034851,1504686466) := by
  exact circle_power_even 15506496 715488879 543909709 1736034851 1504686466 CirclePower15506496 (by norm_num) (by norm_num)
theorem CirclePower62025984 : (g^(62025984:Nat)).val = (1689218037,1141972649) := by
  exact circle_power_even 31012992 1736034851 1504686466 1689218037 1141972649 CirclePower31012992 (by norm_num) (by norm_num)
theorem CirclePower124051968 : (g^(124051968:Nat)).val = (2069857058,1988708099) := by
  exact circle_power_even 62025984 1689218037 1141972649 2069857058 1988708099 CirclePower62025984 (by norm_num) (by norm_num)
theorem CirclePower248103936 : (g^(248103936:Nat)).val = (1923305373,1977526764) := by
  exact circle_power_even 124051968 2069857058 1988708099 1923305373 1977526764 CirclePower124051968 (by norm_num) (by norm_num)
theorem CirclePower496207872 : (g^(496207872:Nat)).val = (1790441707,1705342942) := by
  exact circle_power_even 248103936 1923305373 1977526764 1790441707 1705342942 CirclePower248103936 (by norm_num) (by norm_num)
theorem CirclePower61 : (g^(61:Nat)).val = (1141618368,506862428) := by
  exact circle_power_odd 60 1978400158 1658303135 1141618368 506862428 CirclePower60 (by norm_num) (by norm_num)
theorem CirclePower122 : (g^(122:Nat)).val = (910427772,437706403) := by
  exact circle_power_even 61 1141618368 506862428 910427772 437706403 CirclePower61 (by norm_num) (by norm_num)
theorem CirclePower123 : (g^(123:Nat)).val = (830648882,1820319682) := by
  exact circle_power_odd 122 910427772 437706403 830648882 1820319682 CirclePower122 (by norm_num) (by norm_num)
theorem CirclePower246 : (g^(246:Nat)).val = (1542475593,236234992) := by
  exact circle_power_even 123 830648882 1820319682 1542475593 236234992 CirclePower123 (by norm_num) (by norm_num)
theorem CirclePower492 : (g^(492:Nat)).val = (1391406444,1044822016) := by
  exact circle_power_even 246 1542475593 236234992 1391406444 1044822016 CirclePower246 (by norm_num) (by norm_num)
theorem CirclePower984 : (g^(984:Nat)).val = (2061938011,1225693194) := by
  exact circle_power_even 492 1391406444 1044822016 2061938011 1225693194 CirclePower492 (by norm_num) (by norm_num)
theorem CirclePower985 : (g^(985:Nat)).val = (1374223729,383326453) := by
  exact circle_power_odd 984 2061938011 1225693194 1374223729 383326453 CirclePower984 (by norm_num) (by norm_num)
theorem CirclePower1970 : (g^(1970:Nat)).val = (474360185,709507925) := by
  exact circle_power_even 985 1374223729 383326453 474360185 709507925 CirclePower985 (by norm_num) (by norm_num)
theorem CirclePower3940 : (g^(3940:Nat)).val = (1715840917,1582835431) := by
  exact circle_power_even 1970 474360185 709507925 1715840917 1582835431 CirclePower1970 (by norm_num) (by norm_num)
theorem CirclePower7880 : (g^(7880:Nat)).val = (595184492,2024265466) := by
  exact circle_power_even 3940 1715840917 1582835431 595184492 2024265466 CirclePower3940 (by norm_num) (by norm_num)
theorem CirclePower7881 : (g^(7881:Nat)).val = (1739188353,1157792732) := by
  exact circle_power_odd 7880 595184492 2024265466 1739188353 1157792732 CirclePower7880 (by norm_num) (by norm_num)
theorem CirclePower15762 : (g^(15762:Nat)).val = (1591789940,734455111) := by
  exact circle_power_even 7881 1739188353 1157792732 1591789940 734455111 CirclePower7881 (by norm_num) (by norm_num)
theorem CirclePower15763 : (g^(15763:Nat)).val = (1140994332,1329138294) := by
  exact circle_power_odd 15762 1591789940 734455111 1140994332 1329138294 CirclePower15762 (by norm_num) (by norm_num)
theorem CirclePower31526 : (g^(31526:Nat)).val = (603725454,1484965760) := by
  exact circle_power_even 15763 1140994332 1329138294 603725454 1484965760 CirclePower15763 (by norm_num) (by norm_num)
theorem CirclePower31527 : (g^(31527:Nat)).val = (386132731,1670291936) := by
  exact circle_power_odd 31526 603725454 1484965760 386132731 1670291936 CirclePower31526 (by norm_num) (by norm_num)
theorem CirclePower63054 : (g^(63054:Nat)).val = (1869247826,682379172) := by
  exact circle_power_even 31527 386132731 1670291936 1869247826 682379172 CirclePower31527 (by norm_num) (by norm_num)
theorem CirclePower126108 : (g^(126108:Nat)).val = (894309522,1517830454) := by
  exact circle_power_even 63054 1869247826 682379172 894309522 1517830454 CirclePower63054 (by norm_num) (by norm_num)
theorem CirclePower252216 : (g^(252216:Nat)).val = (698611675,1604110140) := by
  exact circle_power_even 126108 894309522 1517830454 698611675 1604110140 CirclePower126108 (by norm_num) (by norm_num)
theorem CirclePower504432 : (g^(504432:Nat)).val = (147612760,1263537630) := by
  exact circle_power_even 252216 698611675 1604110140 147612760 1263537630 CirclePower252216 (by norm_num) (by norm_num)
theorem CirclePower504433 : (g^(504433:Nat)).val = (244782412,1220609212) := by
  exact circle_power_odd 504432 147612760 1263537630 244782412 1220609212 CirclePower504432 (by norm_num) (by norm_num)
theorem CirclePower1008866 : (g^(1008866:Nat)).val = (1714330392,331325510) := by
  exact circle_power_even 504433 244782412 1220609212 1714330392 331325510 CirclePower504433 (by norm_num) (by norm_num)
theorem CirclePower2017732 : (g^(2017732:Nat)).val = (407950541,1085446694) := by
  exact circle_power_even 1008866 1714330392 331325510 407950541 1085446694 CirclePower1008866 (by norm_num) (by norm_num)
theorem CirclePower4035464 : (g^(4035464:Nat)).val = (1262837249,2108588297) := by
  exact circle_power_even 2017732 407950541 1085446694 1262837249 2108588297 CirclePower2017732 (by norm_num) (by norm_num)
theorem CirclePower8070928 : (g^(8070928:Nat)).val = (581195651,181032455) := by
  exact circle_power_even 4035464 1262837249 2108588297 581195651 181032455 CirclePower4035464 (by norm_num) (by norm_num)
theorem CirclePower16141856 : (g^(16141856:Nat)).val = (642047245,744226843) := by
  exact circle_power_even 8070928 581195651 181032455 642047245 744226843 CirclePower8070928 (by norm_num) (by norm_num)
theorem CirclePower32283712 : (g^(32283712:Nat)).val = (712046057,107281349) := by
  exact circle_power_even 16141856 642047245 744226843 712046057 107281349 CirclePower16141856 (by norm_num) (by norm_num)
theorem CirclePower64567424 : (g^(64567424:Nat)).val = (877962819,1649863965) := by
  exact circle_power_even 32283712 712046057 107281349 877962819 1649863965 CirclePower32283712 (by norm_num) (by norm_num)
theorem CirclePower129134848 : (g^(129134848:Nat)).val = (716171572,1752329061) := by
  exact circle_power_even 64567424 877962819 1649863965 716171572 1752329061 CirclePower64567424 (by norm_num) (by norm_num)
theorem CirclePower258269696 : (g^(258269696:Nat)).val = (260582070,1941546741) := by
  exact circle_power_even 129134848 716171572 1752329061 260582070 1941546741 CirclePower129134848 (by norm_num) (by norm_num)
theorem CirclePower516539392 : (g^(516539392:Nat)).val = (2093312129,757564219) := by
  exact circle_power_even 258269696 260582070 1941546741 2093312129 757564219 CirclePower258269696 (by norm_num) (by norm_num)
theorem CirclePower1033078784 : (g^(1033078784:Nat)).val = (1705342942,357041940) := by
  exact circle_power_even 516539392 2093312129 757564219 1705342942 357041940 CirclePower516539392 (by norm_num) (by norm_num)
theorem CirclePower992415744 : (g^(992415744:Nat)).val = (234342612,384462998) := by
  exact circle_power_even 496207872 1790441707 1705342942 234342612 384462998 CirclePower496207872 (by norm_num) (by norm_num)
theorem SecondGeometry17X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨58588,by omega⟩ = (1790441707 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(496207872:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower496207872
#print axioms SecondGeometry17X0
theorem SecondGeometry17X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨58590,by omega⟩ = (1705342942 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(1033078784:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower1033078784
#print axioms SecondGeometry17X1
theorem SecondGeometry17X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨29294,by omega⟩ = (234342612 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(992415744:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower992415744
#print axioms SecondGeometry17X2
end AspisRefine.PinnedArithmetic
