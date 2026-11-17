import AspisPinnedSecondGeometry18
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower53 : (g^(53:Nat)).val = (229109997,409681538) := by
  exact circle_power_odd 52 601334839 2077241415 229109997 409681538 CirclePower52 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2633966672242579867) 229109997 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (762499689588284327) 409681538 2147483647).mpr (by norm_num))
theorem CirclePower106 : (g^(106:Nat)).val = (382757218,311908650) := by
  exact circle_power_even 53 229109997 409681538 382757218 311908650 CirclePower53 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-115347571852705435) 382757218 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187724271884270772) 311908650 2147483647).mpr (by norm_num))
theorem CirclePower212 : (g^(212:Nat)).val = (224723496,98912589) := by
  exact circle_power_even 106 382757218 311908650 224723496 98912589 CirclePower106 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (49216081986277024) 224723496 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238770574288271400) 98912589 2147483647).mpr (by norm_num))
theorem CirclePower424 : (g^(424:Nat)).val = (167179466,382336254) := by
  exact circle_power_even 212 224723496 98912589 167179466 382336254 CirclePower212 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40716949391779095) 167179466 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44455965596982288) 382336254 2147483647).mpr (by norm_num))
theorem CirclePower425 : (g^(425:Nat)).val = (763714137,1274194053) := by
  exact circle_power_odd 424 167179466 382336254 763714137 1274194053 CirclePower424 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-484806890099172110) 763714137 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211985540215499026) 1274194053 2147483647).mpr (by norm_num))
theorem CirclePower850 : (g^(850:Nat)).val = (890897098,2137886324) := by
  exact circle_power_even 425 763714137 1274194053 890897098 2137886324 CirclePower425 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1040311201646912040) 890897098 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1946240023114854522) 2137886324 2147483647).mpr (by norm_num))
theorem CirclePower1700 : (g^(1700:Nat)).val = (372157944,812196632) := by
  exact circle_power_even 850 890897098 2137886324 372157944 812196632 CirclePower850 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3776860295121411372) 372157944 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3809273443810975504) 812196632 2147483647).mpr (by norm_num))
theorem CirclePower3400 : (g^(3400:Nat)).val = (1046641189,847897017) := by
  exact circle_power_even 1700 372157944 812196632 1046641189 847897017 CirclePower1700 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-521161833749836288) 1046641189 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (604530857377689216) 847897017 2147483647).mpr (by norm_num))
theorem CirclePower6800 : (g^(6800:Nat)).val = (302380768,635890107) := by
  exact circle_power_even 3400 1046641189 847897017 302380768 635890107 CirclePower3400 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376528427073835432) 302380768 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1774887884044866426) 635890107 2147483647).mpr (by norm_num))
theorem CirclePower13600 : (g^(13600:Nat)).val = (716825451,356967739) := by
  exact circle_power_even 6800 302380768 635890107 716825451 356967739 CirclePower6800 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-312922099324201625) 716825451 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (384561877836524352) 356967739 2147483647).mpr (by norm_num))
theorem CirclePower13601 : (g^(13601:Nat)).val = (359751140,864070159) := by
  exact circle_power_odd 13600 716825451 356967739 359751140 864070159 CirclePower13600 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-452639312047927295) 359751140 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (908943147609242651) 864070159 2147483647).mpr (by norm_num))
theorem CirclePower27202 : (g^(27202:Nat)).val = (1654527116,1631404863) := by
  exact circle_power_even 13601 359751140 864070159 1654527116 1631404863 CirclePower13601 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-617196356942985681) 1654527116 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (621700449480462520) 1631404863 2147483647).mpr (by norm_num))
theorem CirclePower54404 : (g^(54404:Nat)).val = (887225986,1092444759) := by
  exact circle_power_even 27202 1654527116 1631404863 887225986 1092444759 CirclePower27202 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75978150559228687) 887225986 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5398407166015530216) 1092444759 2147483647).mpr (by norm_num))
theorem CirclePower54405 : (g^(54405:Nat)).val = (1891503649,1436440409) := by
  exact circle_power_odd 54404 887225986 1092444759 1891503649 1436440409 CirclePower54404 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1385232868611933685) 1891503649 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1125013042105721996) 1436440409 2147483647).mpr (by norm_num))
theorem CirclePower108810 : (g^(108810:Nat)).val = (2049091161,55548617) := by
  exact circle_power_even 54405 1891503649 1436440409 2049091161 55548617 CirclePower54405 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1514425005572227920) 2049091161 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5434064550389104882) 55548617 2147483647).mpr (by norm_num))
theorem CirclePower217620 : (g^(217620:Nat)).val = (1217086168,1103877558) := by
  exact circle_power_even 108810 2049091161 55548617 1217086168 1103877558 CirclePower108810 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4195688937237715232) 1217086168 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (227648360200948674) 1103877558 2147483647).mpr (by norm_num))
theorem CirclePower217621 : (g^(217621:Nat)).val = (1615763868,327852650) := by
  exact circle_power_odd 217620 1217086168 1103877558 1615763868 327852650 CirclePower217620 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1399729792254195898) 1615763868 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1543279652841519380) 327852650 2147483647).mpr (by norm_num))
theorem CirclePower435242 : (g^(435242:Nat)).val = (2137250683,488151212) := by
  exact circle_power_even 217621 1615763868 327852650 2137250683 488151212 CirclePower217621 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2503205517022298924) 2137250683 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1059464931796100400) 488151212 2147483647).mpr (by norm_num))
theorem CirclePower870484 : (g^(870484:Nat)).val = (204227857,30093842) := by
  exact circle_power_even 435242 2137250683 488151212 204227857 30093842 CirclePower435242 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4329548876206897545) 204227857 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2086603022508555592) 30093842 2147483647).mpr (by norm_num))
theorem CirclePower1740968 : (g^(1740968:Nat)).val = (1397034694,746697065) := by
  exact circle_power_even 870484 204227857 30093842 1397034694 746697065 CirclePower870484 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40803378248491485) 1397034694 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (12292001721113188) 746697065 2147483647).mpr (by norm_num))
theorem CirclePower3481936 : (g^(3481936:Nat)).val = (595847965,2055742105) := by
  exact circle_power_even 1740968 1397034694 746697065 595847965 2055742105 CirclePower1740968 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1394149429360059411) 595847965 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2086323411425946220) 2055742105 2147483647).mpr (by norm_num))
theorem CirclePower6963872 : (g^(6963872:Nat)).val = (1592646562,888258656) := by
  exact circle_power_even 3481936 595847965 2055742105 1592646562 888258656 CirclePower3481936 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3871040804875189800) 1592646562 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2449819499658132650) 888258656 2147483647).mpr (by norm_num))
theorem CirclePower13927744 : (g^(13927744:Nat)).val = (1234390581,560173307) := by
  exact circle_power_even 6963872 1592646562 888258656 1234390581 560173307 CirclePower6963872 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1747519631491493508) 1234390581 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2829364189290281344) 560173307 2147483647).mpr (by norm_num))
theorem CirclePower27855488 : (g^(27855488:Nat)).val = (437914470,1278699210) := by
  exact circle_power_even 13927744 1234390581 560173307 437914470 1278699210 CirclePower13927744 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1209925972586201312) 437914470 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1382945307776842734) 1278699210 2147483647).mpr (by norm_num))
theorem CirclePower55710976 : (g^(55710976:Nat)).val = (488181027,119065295) := by
  exact circle_power_even 27855488 437914470 1278699210 488181027 119065295 CirclePower27855488 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1443302586619243200) 488181027 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1119921773673137400) 119065295 2147483647).mpr (by norm_num))
theorem CirclePower111421952 : (g^(111421952:Nat)).val = (205513543,2064154019) := by
  exact circle_power_even 55710976 488181027 119065295 205513543 2064154019 CirclePower55710976 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (224144170649337704) 205513543 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (116250835986315930) 2064154019 2147483647).mpr (by norm_num))
theorem CirclePower222843904 : (g^(222843904:Nat)).val = (533344354,55257919) := by
  exact circle_power_even 111421952 205513543 2064154019 533344354 55257919 CirclePower111421952 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4218495997797439512) 533344354 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (848423211484758634) 55257919 2147483647).mpr (by norm_num))
theorem CirclePower445687808 : (g^(445687808:Nat)).val = (1331964071,953388268) := by
  exact circle_power_even 222843904 533344354 55257919 1331964071 953388268 CirclePower222843904 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281402762331466755) 1331964071 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58942998224878652) 953388268 2147483647).mpr (by norm_num))
theorem CirclePower468 : (g^(468:Nat)).val = (2093397897,1522550679) := by
  exact circle_power_even 234 1023252104 151076554 2093397897 1522550679 CirclePower234 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1024220743171911900) 2093397897 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309178803491139232) 1522550679 2147483647).mpr (by norm_num))
theorem CirclePower936 : (g^(936:Nat)).val = (977714903,1051251569) := by
  exact circle_power_even 468 2093397897 1522550679 977714903 1051251569 CirclePower468 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2064154185040661568) 977714903 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6374608778989044126) 1051251569 2147483647).mpr (by norm_num))
theorem CirclePower937 : (g^(937:Nat)).val = (967672094,333668570) := by
  exact circle_power_odd 936 977714903 1051251569 967672094 333668570 CirclePower936 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1332999416483870481) 967672094 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1239754058629801307) 333668570 2147483647).mpr (by norm_num))
theorem CirclePower1874 : (g^(1874:Nat)).val = (1934713699,1568068635) := by
  exact circle_power_even 937 967672094 333668570 1934713699 1568068635 CirclePower937 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (825054566900499936) 1934713699 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (645763527667771160) 1568068635 2147483647).mpr (by norm_num))
theorem CirclePower3748 : (g^(3748:Nat)).val = (1245730110,1433620364) := by
  exact circle_power_even 1874 1934713699 1568068635 1245730110 1433620364 CirclePower1874 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1284277853027499376) 1245730110 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6067527738213461730) 1433620364 2147483647).mpr (by norm_num))
theorem CirclePower7496 : (g^(7496:Nat)).val = (2095676369,265337066) := by
  exact circle_power_even 3748 1245730110 1433620364 2095676369 265337066 CirclePower3748 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-503423841114880396) 2095676369 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3571808107487920080) 265337066 2147483647).mpr (by norm_num))
theorem CirclePower14992 : (g^(14992:Nat)).val = (544543959,1297146579) := by
  exact circle_power_even 7496 2095676369 265337066 544543959 1297146579 CirclePower7496 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4321455684991535805) 544543959 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1112121238071986708) 1297146579 2147483647).mpr (by norm_num))
theorem CirclePower29984 : (g^(29984:Nat)).val = (753304616,1029822687) := by
  exact circle_power_even 14992 544543959 1297146579 753304616 1029822687 CirclePower14992 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1386061124128009560) 753304616 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1412706667063932522) 1029822687 2147483647).mpr (by norm_num))
theorem CirclePower29985 : (g^(29985:Nat)).val = (22770758,798099005) := by
  exact circle_power_odd 29984 753304616 1029822687 22770758 798099005 CirclePower29984 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1305827341203019169) 22770758 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (955199161468120342) 798099005 2147483647).mpr (by norm_num))
theorem CirclePower59970 : (g^(59970:Nat)).val = (1429103768,1138946946) := by
  exact circle_power_even 29985 22770758 798099005 1429103768 1138946946 CirclePower29985 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-636443514362095461) 1429103768 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36346638605791580) 1138946946 2147483647).mpr (by norm_num))
theorem CirclePower119940 : (g^(119940:Nat)).val = (1840091476,483482524) := by
  exact circle_power_even 59970 1429103768 1138946946 1840091476 483482524 CirclePower59970 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (745137433909070908) 1840091476 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3255346744161385056) 483482524 2147483647).mpr (by norm_num))
theorem CirclePower119941 : (g^(119941:Nat)).val = (1963175051,66153667) := by
  exact circle_power_odd 119940 1840091476 483482524 1963175051 66153667 CirclePower119940 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-613061552965698300) 1963175051 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2333257747936485796) 66153667 2147483647).mpr (by norm_num))
theorem CirclePower239882 : (g^(239882:Nat)).val = (1896584708,68794505) := by
  exact circle_power_even 119941 1963175051 66153667 1896584708 68794505 CirclePower119941 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3849679973211305712) 1896584708 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (259742457173124034) 68794505 2147483647).mpr (by norm_num))
theorem CirclePower479764 : (g^(479764:Nat)).val = (1345211383,437418018) := by
  exact circle_power_even 239882 1896584708 68794505 1345211383 437418018 CirclePower239882 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3592300870701250239) 1345211383 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260949212354859080) 437418018 2147483647).mpr (by norm_num))
theorem CirclePower479765 : (g^(479765:Nat)).val = (1626897152,1718223299) := by
  exact circle_power_odd 479764 1345211383 437418018 1626897152 1718223299 CirclePower479764 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-554651215726804048) 1626897152 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1705743938953017245) 1718223299 2147483647).mpr (by norm_num))
theorem CirclePower959530 : (g^(959530:Nat)).val = (689911226,581829696) := by
  exact circle_power_even 479765 1626897152 1718223299 689911226 581829696 CirclePower479765 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-305496962040732297) 689911226 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5590745183286288896) 581829696 2147483647).mpr (by norm_num))
theorem CirclePower1919060 : (g^(1919060:Nat)).val = (1594958421,275321120) := by
  exact circle_power_even 959530 689911226 581829696 1594958421 275321120 CirclePower959530 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137451704613370660) 1594958421 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (802821677781134592) 275321120 2147483647).mpr (by norm_num))
theorem CirclePower3838120 : (g^(3838120:Nat)).val = (1627407092,1827813729) := by
  exact circle_power_even 1919060 1594958421 275321120 1627407092 1827813729 CirclePower1919060 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2468090645600758841) 1627407092 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (878251477646303040) 1827813729 2147483647).mpr (by norm_num))
theorem CirclePower7676240 : (g^(7676240:Nat)).val = (101334036,980612569) := by
  exact circle_power_even 3838120 1627407092 1827813729 101334036 980612569 CirclePower3838120 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-692449184828988977) 101334036 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5949194050859132136) 980612569 2147483647).mpr (by norm_num))
theorem CirclePower15352480 : (g^(15352480:Nat)).val = (1608822789,1806451144) := by
  exact circle_power_even 7676240 101334036 980612569 1608822789 1806451144 CirclePower7676240 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-951332423628730465) 1608822789 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198738858738196968) 1806451144 2147483647).mpr (by norm_num))
theorem CirclePower30704960 : (g^(30704960:Nat)).val = (2139872232,1287782722) := by
  exact circle_power_even 15352480 1608822789 1806451144 2139872232 1287782722 CirclePower15352480 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-674954969253170215) 2139872232 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5812519535364641232) 1287782722 2147483647).mpr (by norm_num))
theorem CirclePower61409920 : (g^(61409920:Nat)).val = (1943914211,7203641) := by
  exact circle_power_even 30704960 2139872232 1287782722 1943914211 7203641 CirclePower30704960 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2920668830202932540) 1943914211 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5511380975314351008) 7203641 2147483647).mpr (by norm_num))
theorem CirclePower122819840 : (g^(122819840:Nat)).val = (849862102,570184358) := by
  exact circle_power_even 61409920 1943914211 7203641 849862102 570184358 CirclePower61409920 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3778750567284095640) 849862102 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28006520221684502) 570184358 2147483647).mpr (by norm_num))
theorem CirclePower245639680 : (g^(245639680:Nat)).val = (855007410,1074204238) := by
  exact circle_power_even 122819840 849862102 570184358 855007410 1074204238 CirclePower122819840 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (397155390307986240) 855007410 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (969156154034801032) 1074204238 2147483647).mpr (by norm_num))
theorem CirclePower491279360 : (g^(491279360:Nat)).val = (768647957,2104386432) := by
  exact circle_power_even 245639680 855007410 1074204238 768647957 2104386432 CirclePower245639680 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-422877073782252544) 768647957 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1836905166686807160) 2104386432 2147483647).mpr (by norm_num))
theorem CirclePower982558720 : (g^(982558720:Nat)).val = (953388268,815519576) := by
  exact circle_power_even 491279360 768647957 2104386432 953388268 815519576 CirclePower491279360 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3837622573385416775) 953388268 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3235064663390638848) 815519576 2147483647).mpr (by norm_num))
theorem CirclePower891375616 : (g^(891375616:Nat)).val = (408230653,1189719168) := by
  exact circle_power_even 445687808 1331964071 953388268 408230653 1189719168 CirclePower445687808 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (865179096874853217) 408230653 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2539757837377838056) 1189719168 2147483647).mpr (by norm_num))
theorem SecondGeometry19X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨165036,by omega⟩ = (1331964071 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(445687808:Int)) = _
  exact circle_nat_coordinate 445687808 _ _ CirclePower445687808
#print axioms SecondGeometry19X0
theorem SecondGeometry19X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨165038,by omega⟩ = (953388268 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(982558720:Int)) = _
  exact circle_nat_coordinate 982558720 _ _ CirclePower982558720
#print axioms SecondGeometry19X1
theorem SecondGeometry19X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨82518,by omega⟩ = (408230653 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(891375616:Int)) = _
  exact circle_nat_coordinate 891375616 _ _ CirclePower891375616
#print axioms SecondGeometry19X2
end AspisRefine.PinnedArithmetic
