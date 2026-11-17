import AspisPinnedSecondGeometry18
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower53 : (g^(53:Nat)).val = (229109997,409681538) := by
  exact circle_power_odd 52 601334839 2077241415 229109997 409681538 CirclePower52 (by norm_num) (by norm_num)
theorem CirclePower106 : (g^(106:Nat)).val = (382757218,311908650) := by
  exact circle_power_even 53 229109997 409681538 382757218 311908650 CirclePower53 (by norm_num) (by norm_num)
theorem CirclePower212 : (g^(212:Nat)).val = (224723496,98912589) := by
  exact circle_power_even 106 382757218 311908650 224723496 98912589 CirclePower106 (by norm_num) (by norm_num)
theorem CirclePower424 : (g^(424:Nat)).val = (167179466,382336254) := by
  exact circle_power_even 212 224723496 98912589 167179466 382336254 CirclePower212 (by norm_num) (by norm_num)
theorem CirclePower425 : (g^(425:Nat)).val = (763714137,1274194053) := by
  exact circle_power_odd 424 167179466 382336254 763714137 1274194053 CirclePower424 (by norm_num) (by norm_num)
theorem CirclePower850 : (g^(850:Nat)).val = (890897098,2137886324) := by
  exact circle_power_even 425 763714137 1274194053 890897098 2137886324 CirclePower425 (by norm_num) (by norm_num)
theorem CirclePower1700 : (g^(1700:Nat)).val = (372157944,812196632) := by
  exact circle_power_even 850 890897098 2137886324 372157944 812196632 CirclePower850 (by norm_num) (by norm_num)
theorem CirclePower3400 : (g^(3400:Nat)).val = (1046641189,847897017) := by
  exact circle_power_even 1700 372157944 812196632 1046641189 847897017 CirclePower1700 (by norm_num) (by norm_num)
theorem CirclePower6800 : (g^(6800:Nat)).val = (302380768,635890107) := by
  exact circle_power_even 3400 1046641189 847897017 302380768 635890107 CirclePower3400 (by norm_num) (by norm_num)
theorem CirclePower13600 : (g^(13600:Nat)).val = (716825451,356967739) := by
  exact circle_power_even 6800 302380768 635890107 716825451 356967739 CirclePower6800 (by norm_num) (by norm_num)
theorem CirclePower13601 : (g^(13601:Nat)).val = (359751140,864070159) := by
  exact circle_power_odd 13600 716825451 356967739 359751140 864070159 CirclePower13600 (by norm_num) (by norm_num)
theorem CirclePower27202 : (g^(27202:Nat)).val = (1654527116,1631404863) := by
  exact circle_power_even 13601 359751140 864070159 1654527116 1631404863 CirclePower13601 (by norm_num) (by norm_num)
theorem CirclePower54404 : (g^(54404:Nat)).val = (887225986,1092444759) := by
  exact circle_power_even 27202 1654527116 1631404863 887225986 1092444759 CirclePower27202 (by norm_num) (by norm_num)
theorem CirclePower54405 : (g^(54405:Nat)).val = (1891503649,1436440409) := by
  exact circle_power_odd 54404 887225986 1092444759 1891503649 1436440409 CirclePower54404 (by norm_num) (by norm_num)
theorem CirclePower108810 : (g^(108810:Nat)).val = (2049091161,55548617) := by
  exact circle_power_even 54405 1891503649 1436440409 2049091161 55548617 CirclePower54405 (by norm_num) (by norm_num)
theorem CirclePower217620 : (g^(217620:Nat)).val = (1217086168,1103877558) := by
  exact circle_power_even 108810 2049091161 55548617 1217086168 1103877558 CirclePower108810 (by norm_num) (by norm_num)
theorem CirclePower217621 : (g^(217621:Nat)).val = (1615763868,327852650) := by
  exact circle_power_odd 217620 1217086168 1103877558 1615763868 327852650 CirclePower217620 (by norm_num) (by norm_num)
theorem CirclePower435242 : (g^(435242:Nat)).val = (2137250683,488151212) := by
  exact circle_power_even 217621 1615763868 327852650 2137250683 488151212 CirclePower217621 (by norm_num) (by norm_num)
theorem CirclePower870484 : (g^(870484:Nat)).val = (204227857,30093842) := by
  exact circle_power_even 435242 2137250683 488151212 204227857 30093842 CirclePower435242 (by norm_num) (by norm_num)
theorem CirclePower1740968 : (g^(1740968:Nat)).val = (1397034694,746697065) := by
  exact circle_power_even 870484 204227857 30093842 1397034694 746697065 CirclePower870484 (by norm_num) (by norm_num)
theorem CirclePower3481936 : (g^(3481936:Nat)).val = (595847965,2055742105) := by
  exact circle_power_even 1740968 1397034694 746697065 595847965 2055742105 CirclePower1740968 (by norm_num) (by norm_num)
theorem CirclePower6963872 : (g^(6963872:Nat)).val = (1592646562,888258656) := by
  exact circle_power_even 3481936 595847965 2055742105 1592646562 888258656 CirclePower3481936 (by norm_num) (by norm_num)
theorem CirclePower13927744 : (g^(13927744:Nat)).val = (1234390581,560173307) := by
  exact circle_power_even 6963872 1592646562 888258656 1234390581 560173307 CirclePower6963872 (by norm_num) (by norm_num)
theorem CirclePower27855488 : (g^(27855488:Nat)).val = (437914470,1278699210) := by
  exact circle_power_even 13927744 1234390581 560173307 437914470 1278699210 CirclePower13927744 (by norm_num) (by norm_num)
theorem CirclePower55710976 : (g^(55710976:Nat)).val = (488181027,119065295) := by
  exact circle_power_even 27855488 437914470 1278699210 488181027 119065295 CirclePower27855488 (by norm_num) (by norm_num)
theorem CirclePower111421952 : (g^(111421952:Nat)).val = (205513543,2064154019) := by
  exact circle_power_even 55710976 488181027 119065295 205513543 2064154019 CirclePower55710976 (by norm_num) (by norm_num)
theorem CirclePower222843904 : (g^(222843904:Nat)).val = (533344354,55257919) := by
  exact circle_power_even 111421952 205513543 2064154019 533344354 55257919 CirclePower111421952 (by norm_num) (by norm_num)
theorem CirclePower445687808 : (g^(445687808:Nat)).val = (1331964071,953388268) := by
  exact circle_power_even 222843904 533344354 55257919 1331964071 953388268 CirclePower222843904 (by norm_num) (by norm_num)
theorem CirclePower468 : (g^(468:Nat)).val = (2093397897,1522550679) := by
  exact circle_power_even 234 1023252104 151076554 2093397897 1522550679 CirclePower234 (by norm_num) (by norm_num)
theorem CirclePower936 : (g^(936:Nat)).val = (977714903,1051251569) := by
  exact circle_power_even 468 2093397897 1522550679 977714903 1051251569 CirclePower468 (by norm_num) (by norm_num)
theorem CirclePower937 : (g^(937:Nat)).val = (967672094,333668570) := by
  exact circle_power_odd 936 977714903 1051251569 967672094 333668570 CirclePower936 (by norm_num) (by norm_num)
theorem CirclePower1874 : (g^(1874:Nat)).val = (1934713699,1568068635) := by
  exact circle_power_even 937 967672094 333668570 1934713699 1568068635 CirclePower937 (by norm_num) (by norm_num)
theorem CirclePower3748 : (g^(3748:Nat)).val = (1245730110,1433620364) := by
  exact circle_power_even 1874 1934713699 1568068635 1245730110 1433620364 CirclePower1874 (by norm_num) (by norm_num)
theorem CirclePower7496 : (g^(7496:Nat)).val = (2095676369,265337066) := by
  exact circle_power_even 3748 1245730110 1433620364 2095676369 265337066 CirclePower3748 (by norm_num) (by norm_num)
theorem CirclePower14992 : (g^(14992:Nat)).val = (544543959,1297146579) := by
  exact circle_power_even 7496 2095676369 265337066 544543959 1297146579 CirclePower7496 (by norm_num) (by norm_num)
theorem CirclePower29984 : (g^(29984:Nat)).val = (753304616,1029822687) := by
  exact circle_power_even 14992 544543959 1297146579 753304616 1029822687 CirclePower14992 (by norm_num) (by norm_num)
theorem CirclePower29985 : (g^(29985:Nat)).val = (22770758,798099005) := by
  exact circle_power_odd 29984 753304616 1029822687 22770758 798099005 CirclePower29984 (by norm_num) (by norm_num)
theorem CirclePower59970 : (g^(59970:Nat)).val = (1429103768,1138946946) := by
  exact circle_power_even 29985 22770758 798099005 1429103768 1138946946 CirclePower29985 (by norm_num) (by norm_num)
theorem CirclePower119940 : (g^(119940:Nat)).val = (1840091476,483482524) := by
  exact circle_power_even 59970 1429103768 1138946946 1840091476 483482524 CirclePower59970 (by norm_num) (by norm_num)
theorem CirclePower119941 : (g^(119941:Nat)).val = (1963175051,66153667) := by
  exact circle_power_odd 119940 1840091476 483482524 1963175051 66153667 CirclePower119940 (by norm_num) (by norm_num)
theorem CirclePower239882 : (g^(239882:Nat)).val = (1896584708,68794505) := by
  exact circle_power_even 119941 1963175051 66153667 1896584708 68794505 CirclePower119941 (by norm_num) (by norm_num)
theorem CirclePower479764 : (g^(479764:Nat)).val = (1345211383,437418018) := by
  exact circle_power_even 239882 1896584708 68794505 1345211383 437418018 CirclePower239882 (by norm_num) (by norm_num)
theorem CirclePower479765 : (g^(479765:Nat)).val = (1626897152,1718223299) := by
  exact circle_power_odd 479764 1345211383 437418018 1626897152 1718223299 CirclePower479764 (by norm_num) (by norm_num)
theorem CirclePower959530 : (g^(959530:Nat)).val = (689911226,581829696) := by
  exact circle_power_even 479765 1626897152 1718223299 689911226 581829696 CirclePower479765 (by norm_num) (by norm_num)
theorem CirclePower1919060 : (g^(1919060:Nat)).val = (1594958421,275321120) := by
  exact circle_power_even 959530 689911226 581829696 1594958421 275321120 CirclePower959530 (by norm_num) (by norm_num)
theorem CirclePower3838120 : (g^(3838120:Nat)).val = (1627407092,1827813729) := by
  exact circle_power_even 1919060 1594958421 275321120 1627407092 1827813729 CirclePower1919060 (by norm_num) (by norm_num)
theorem CirclePower7676240 : (g^(7676240:Nat)).val = (101334036,980612569) := by
  exact circle_power_even 3838120 1627407092 1827813729 101334036 980612569 CirclePower3838120 (by norm_num) (by norm_num)
theorem CirclePower15352480 : (g^(15352480:Nat)).val = (1608822789,1806451144) := by
  exact circle_power_even 7676240 101334036 980612569 1608822789 1806451144 CirclePower7676240 (by norm_num) (by norm_num)
theorem CirclePower30704960 : (g^(30704960:Nat)).val = (2139872232,1287782722) := by
  exact circle_power_even 15352480 1608822789 1806451144 2139872232 1287782722 CirclePower15352480 (by norm_num) (by norm_num)
theorem CirclePower61409920 : (g^(61409920:Nat)).val = (1943914211,7203641) := by
  exact circle_power_even 30704960 2139872232 1287782722 1943914211 7203641 CirclePower30704960 (by norm_num) (by norm_num)
theorem CirclePower122819840 : (g^(122819840:Nat)).val = (849862102,570184358) := by
  exact circle_power_even 61409920 1943914211 7203641 849862102 570184358 CirclePower61409920 (by norm_num) (by norm_num)
theorem CirclePower245639680 : (g^(245639680:Nat)).val = (855007410,1074204238) := by
  exact circle_power_even 122819840 849862102 570184358 855007410 1074204238 CirclePower122819840 (by norm_num) (by norm_num)
theorem CirclePower491279360 : (g^(491279360:Nat)).val = (768647957,2104386432) := by
  exact circle_power_even 245639680 855007410 1074204238 768647957 2104386432 CirclePower245639680 (by norm_num) (by norm_num)
theorem CirclePower982558720 : (g^(982558720:Nat)).val = (953388268,815519576) := by
  exact circle_power_even 491279360 768647957 2104386432 953388268 815519576 CirclePower491279360 (by norm_num) (by norm_num)
theorem CirclePower891375616 : (g^(891375616:Nat)).val = (408230653,1189719168) := by
  exact circle_power_even 445687808 1331964071 953388268 408230653 1189719168 CirclePower445687808 (by norm_num) (by norm_num)
theorem SecondGeometry19X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨165036,by omega⟩ = (1331964071 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(445687808:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower445687808
#print axioms SecondGeometry19X0
theorem SecondGeometry19X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨165038,by omega⟩ = (953388268 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(982558720:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower982558720
#print axioms SecondGeometry19X1
theorem SecondGeometry19X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨82518,by omega⟩ = (408230653 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(891375616:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower891375616
#print axioms SecondGeometry19X2
end AspisRefine.PinnedArithmetic
