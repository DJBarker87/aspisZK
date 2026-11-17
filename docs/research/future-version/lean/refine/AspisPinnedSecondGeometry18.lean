import AspisPinnedSecondGeometry17
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower56 : (g^(56:Nat)).val = (1662653600,373479491) := by
  exact circle_power_even 28 1465904841 1488825434 1662653600 373479491 CirclePower28 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-67724170058053075) 1662653600 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4364952822209051988) 373479491 2147483647).mpr (by norm_num))
theorem CirclePower112 : (g^(112:Nat)).val = (2110227055,661472412) := by
  exact circle_power_even 56 1662653600 373479491 2110227055 661472412 CirclePower56 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2624930063395340919) 2110227055 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1241934040474635200) 661472412 2147483647).mpr (by norm_num))
theorem CirclePower113 : (g^(113:Nat)).val = (1539908113,1295392627) := by
  exact circle_power_odd 112 2110227055 661472412 1539908113 1295392627 CirclePower112 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-838754834783872966) 1539908113 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2675792856277416089) 1295392627 2147483647).mpr (by norm_num))
theorem CirclePower226 : (g^(226:Nat)).val = (907508540,886854930) := by
  exact circle_power_even 113 1539908113 1295392627 907508540 886854930 CirclePower113 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (693274938397259640) 907508540 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3989571231675365702) 886854930 2147483647).mpr (by norm_num))
theorem CirclePower452 : (g^(452:Nat)).val = (233641138,250640687) := by
  exact circle_power_even 226 907508540 886854930 233641138 250640687 CirclePower226 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (37060083307626700) 233641138 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1609656845432204400) 250640687 2147483647).mpr (by norm_num))
theorem CirclePower453 : (g^(453:Nat)).val = (158037504,792625753) := by
  exact circle_power_odd 452 233641138 250640687 158037504 792625753 CirclePower452 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-317815353973560125) 158037504 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296259725824455948) 792625753 2147483647).mpr (by norm_num))
theorem CirclePower906 : (g^(906:Nat)).val = (908783006,1602497009) := by
  exact circle_power_even 453 158037504 792625753 908783006 1602497009 CirclePower453 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-603279731648266993) 908783006 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (250529191220481024) 1602497009 2147483647).mpr (by norm_num))
theorem CirclePower907 : (g^(907:Nat)).val = (1992222086,1699224054) := by
  exact circle_power_odd 906 908783006 1602497009 1992222086 1699224054 CirclePower906 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2031985151916571395) 1992222086 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1152347599354473956) 1699224054 2147483647).mpr (by norm_num))
theorem CirclePower1814 : (g^(1814:Nat)).val = (1840524300,318788270) := by
  exact circle_power_even 907 1992222086 1699224054 1840524300 318788270 CirclePower907 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1081586454253996480) 1840524300 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6770463378882513288) 318788270 2147483647).mpr (by norm_num))
theorem CirclePower3628 : (g^(3628:Nat)).val = (485749345,1974835996) := by
  exact circle_power_even 1814 1840524300 318788270 485749345 1974835996 CirclePower1814 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3285903737800897100) 485749345 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1173475114979922000) 1974835996 2147483647).mpr (by norm_num))
theorem CirclePower3629 : (g^(3629:Nat)).val = (378898241,1878435310) := by
  exact circle_power_odd 3628 485749345 1974835996 378898241 1878435310 CirclePower3628 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2504115390442482018) 378898241 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (615935916424177927) 1878435310 2147483647).mpr (by norm_num))
theorem CirclePower7258 : (g^(7258:Nat)).val = (1379362648,886023870) := by
  exact circle_power_even 3629 378898241 1878435310 1379362648 886023870 CirclePower3629 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3384955336821902019) 1379362648 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1423471669582579420) 886023870 2147483647).mpr (by norm_num))
theorem CirclePower7259 : (g^(7259:Nat)).val = (1882765744,800623280) := by
  exact circle_power_odd 7258 1379362648 886023870 1882765744 800623280 CirclePower7258 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1123488739861489714) 1882765744 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1749048147640635044) 800623280 2147483647).mpr (by norm_num))
theorem CirclePower14518 : (g^(14518:Nat)).val = (1277586991,1457410210) := by
  exact circle_power_even 7259 1882765744 800623280 1277586991 1457410210 CirclePower7259 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2903809210301915136) 1277586991 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3014772170865840640) 1457410210 2147483647).mpr (by norm_num))
theorem CirclePower14519 : (g^(14519:Nat)).val = (1248107488,1135008610) := by
  exact circle_power_odd 14518 1277586991 1457410210 1248107488 1135008610 CirclePower14518 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1848013374685738848) 1248107488 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1619995412413815013) 1135008610 2147483647).mpr (by norm_num))
theorem CirclePower29038 : (g^(29038:Nat)).val = (575360670,1289477797) := by
  exact circle_power_even 14519 1248107488 1135008610 575360670 1289477797 CirclePower14519 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (269527756827538044) 575360670 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2833225490170943360) 1289477797 2147483647).mpr (by norm_num))
theorem CirclePower58076 : (g^(58076:Nat)).val = (1406250795,1290837510) := by
  exact circle_power_even 29038 575360670 1289477797 1406250795 1290837510 CirclePower29038 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1331713088373124309) 1406250795 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1483829618464087980) 1290837510 2147483647).mpr (by norm_num))
theorem CirclePower116152 : (g^(116152:Nat)).val = (703213511,527526734) := by
  exact circle_power_even 58076 1406250795 1290837510 703213511 527526734 CirclePower58076 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311279821215131925) 703213511 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3630482549306640900) 527526734 2147483647).mpr (by norm_num))
theorem CirclePower116153 : (g^(116153:Nat)).val = (1385070025,1663757096) := by
  exact circle_power_odd 116152 703213511 527526734 1385070025 1663757096 CirclePower116152 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-668910134254149060) 1385070025 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (891683047096394021) 1663757096 2147483647).mpr (by norm_num))
theorem CirclePower232306 : (g^(232306:Nat)).val = (68300596,592845885) := by
  exact circle_power_even 116153 1385070025 1663757096 68300596 592845885 CirclePower116153 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-849668700336852591) 68300596 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4608840165101294800) 592845885 2147483647).mpr (by norm_num))
theorem CirclePower464612 : (g^(464612:Nat)).val = (407539760,1546472147) := by
  exact circle_power_even 232306 68300596 592845885 407539760 1546472147 CirclePower232306 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-346801271947478009) 407539760 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80983454563294920) 1546472147 2147483647).mpr (by norm_num))
theorem CirclePower929224 : (g^(929224:Nat)).val = (1663325441,2049036088) := by
  exact circle_power_even 464612 407539760 1546472147 1663325441 2049036088 CirclePower464612 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2225487445465932009) 1663325441 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1260497775270129440) 2049036088 2147483647).mpr (by norm_num))
theorem CirclePower1858448 : (g^(1858448:Nat)).val = (781701021,1020293175) := by
  exact circle_power_even 929224 1663325441 2049036088 781701021 1020293175 CirclePower929224 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1431897367248499263) 781701021 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6816427709395029616) 1020293175 2147483647).mpr (by norm_num))
theorem CirclePower3716896 : (g^(3716896:Nat)).val = (555101981,2118821677) := by
  exact circle_power_even 1858448 781701021 1020293175 555101981 2118821677 CirclePower1858448 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-429941676719138184) 555101981 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1595128433233663350) 2118821677 2147483647).mpr (by norm_num))
theorem CirclePower7433792 : (g^(7433792:Nat)).val = (1214921431,491956999) := by
  exact circle_power_even 3716896 555101981 2118821677 1214921431 491956999 CirclePower3716896 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4181267089614967968) 1214921431 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2352324220576884274) 491956999 2147483647).mpr (by norm_num))
theorem CirclePower14867584 : (g^(14867584:Nat)).val = (1091827160,1767120394) := by
  exact circle_power_even 7433792 1214921431 491956999 1091827160 1767120394 CirclePower7433792 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1234012394638001760) 1091827160 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1195378202431091138) 1767120394 2147483647).mpr (by norm_num))
theorem CirclePower29735168 : (g^(29735168:Nat)).val = (1987763735,872946933) := by
  exact circle_power_even 14867584 1091827160 1767120394 1987763735 872946933 CirclePower14867584 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1930627939577049636) 1987763735 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3858780082318202080) 872946933 2147483647).mpr (by norm_num))
theorem CirclePower59470336 : (g^(59470336:Nat)).val = (545639161,1099233648) := by
  exact circle_power_even 29735168 1987763735 872946933 545639161 1099233648 CirclePower29735168 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3189168318347043736) 545639161 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3470424511993749510) 1099233648 2147483647).mpr (by norm_num))
theorem CirclePower118940672 : (g^(118940672:Nat)).val = (534163212,503148729) := by
  exact circle_power_even 59470336 545639161 1099233648 534163212 503148729 CirclePower59470336 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-910592518878603983) 534163212 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1199569850875378656) 503148729 2147483647).mpr (by norm_num))
theorem CirclePower237881344 : (g^(237881344:Nat)).val = (525966039,571923305) := by
  exact circle_power_even 118940672 534163212 503148729 525966039 571923305 CirclePower118940672 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (32171693559841503) 525966039 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (537527082392715096) 571923305 2147483647).mpr (by norm_num))
theorem CirclePower92 : (g^(92:Nat)).val = (1119524497,1705494219) := by
  exact circle_power_even 46 1969372712 2106756523 1119524497 1705494219 CirclePower46 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-559994168432814585) 1119524497 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8297977614448400752) 1705494219 2147483647).mpr (by norm_num))
theorem CirclePower184 : (g^(184:Nat)).val = (337081033,972978617) := by
  exact circle_power_even 92 1119524497 1705494219 337081033 972978617 CirclePower92 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1655375431659316952) 337081033 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3818685115324765686) 972978617 2147483647).mpr (by norm_num))
theorem CirclePower368 : (g^(368:Nat)).val = (2105144309,259436035) := by
  exact circle_power_even 184 337081033 972978617 2105144309 259436035 CirclePower184 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-833063766330885600) 2105144309 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (655945274610542722) 259436035 2147483647).mpr (by norm_num))
theorem CirclePower369 : (g^(369:Nat)).val = (635537187,1294233728) := by
  exact circle_power_odd 368 2105144309 259436035 635537187 1294233728 CirclePower368 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-328967955481953187) 635537187 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2669347873452037377) 1294233728 2147483647).mpr (by norm_num))
theorem CirclePower738 : (g^(738:Nat)).val = (2015607948,1967565576) := by
  exact circle_power_even 369 635537187 1294233728 2015607948 1967565576 CirclePower369 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1271133426632905015) 2015607948 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1645067325627286272) 1967565576 2147483647).mpr (by norm_num))
theorem CirclePower1476 : (g^(1476:Nat)).val = (332525602,819252630) := by
  exact circle_power_even 738 2015607948 1967565576 332525602 819252630 CirclePower738 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191361104180558928) 332525602 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7931681626393596096) 819252630 2147483647).mpr (by norm_num))
theorem CirclePower1477 : (g^(1477:Nat)).val = (1214069114,1802219965) := by
  exact circle_power_odd 1476 332525602 819252630 1214069114 1802219965 CirclePower1476 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1038822020198793286) 1214069114 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (421646396424697706) 1802219965 2147483647).mpr (by norm_num))
theorem CirclePower2954 : (g^(2954:Nat)).val = (820602213,1150497552) := by
  exact circle_power_even 1477 1214069114 1802219965 820602213 1150497552 CirclePower1477 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1774032988675856229) 820602213 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4376039192281322020) 1150497552 2147483647).mpr (by norm_num))
theorem CirclePower2955 : (g^(2955:Nat)).val = (864060459,35991996) := by
  exact circle_power_odd 2954 820602213 1150497552 864060459 35991996 CirclePower2954 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1458844496627352870) 864060459 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1040533310364959403) 35991996 2147483647).mpr (by norm_num))
theorem CirclePower5910 : (g^(5910:Nat)).val = (1273664295,964855707) := by
  exact circle_power_even 2955 864060459 35991996 1273664295 964855707 CirclePower2955 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (745305053031226665) 1273664295 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (62198521168172328) 964855707 2147483647).mpr (by norm_num))
theorem CirclePower11820 : (g^(11820:Nat)).val = (1037091978,1796543390) := by
  exact circle_power_even 5910 1273664295 964855707 1037091978 1796543390 CirclePower5910 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (691274201027377176) 1037091978 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2457804527665763130) 1796543390 2147483647).mpr (by norm_num))
theorem CirclePower11821 : (g^(11821:Nat)).val = (483673502,293531468) := by
  exact circle_power_odd 11820 1037091978 1796543390 483673502 293531468 CirclePower11820 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2278038256978316014) 483673502 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1315044893235542674) 293531468 2147483647).mpr (by norm_num))
theorem CirclePower23642 : (g^(23642:Nat)).val = (1849268222,57666050) := by
  exact circle_power_even 11821 483673502 293531468 1849268222 57666050 CirclePower11821 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (147779333830708980) 1849268222 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283946786149521872) 57666050 2147483647).mpr (by norm_num))
theorem CirclePower23643 : (g^(23643:Nat)).val = (282658016,2041024238) := by
  exact circle_power_odd 23642 1849268222 57666050 282658016 2041024238 CirclePower23642 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-73121229487172706) 282658016 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2344893969509520806) 2041024238 2147483647).mpr (by norm_num))
theorem CirclePower47286 : (g^(47286:Nat)).val = (203352660,1362360736) := by
  exact circle_power_even 23643 282658016 2041024238 203352660 1362360736 CirclePower23643 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4085884386094424388) 203352660 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1153823723441983616) 1362360736 2147483647).mpr (by norm_num))
theorem CirclePower47287 : (g^(47287:Nat)).val = (1968280357,2110152089) := by
  exact circle_power_odd 47286 203352660 1362360736 1968280357 2110152089 CirclePower47286 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1727489520032276408) 1968280357 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (257853579843220652) 2110152089 2147483647).mpr (by norm_num))
theorem CirclePower94574 : (g^(94574:Nat)).val = (1594470571,641054610) := by
  exact circle_power_even 47287 1968280357 2110152089 1594470571 641054610 CirclePower47287 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-578614274959016472) 1594470571 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8306741814122431546) 641054610 2147483647).mpr (by norm_num))
theorem CirclePower189148 : (g^(189148:Nat)).val = (755231333,1697481360) := by
  exact circle_power_even 94574 1594470571 641054610 755231333 1697481360 CirclePower94574 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2131385388782813941) 755231333 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2044285420097764620) 1697481360 2147483647).mpr (by norm_num))
theorem CirclePower378296 : (g^(378296:Nat)).val = (1302272396,2132964893) := by
  exact circle_power_even 189148 755231333 1697481360 1302272396 2132964893 CirclePower189148 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2311068601202492711) 1302272396 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2563982220510905760) 2132964893 2147483647).mpr (by norm_num))
theorem CirclePower378297 : (g^(378297:Nat)).val = (80320793,1250438223) := by
  exact circle_power_odd 378296 1302272396 2132964893 80320793 1250438223 CirclePower378296 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2704624699763385147) 80320793 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1651296799160467694) 1250438223 2147483647).mpr (by norm_num))
theorem CirclePower756594 : (g^(756594:Nat)).val = (436041483,1697668648) := by
  exact circle_power_even 378297 80320793 1250438223 436041483 1697668648 CirclePower378297 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1557144319751248880) 436041483 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (200872379337741678) 1697668648 2147483647).mpr (by norm_num))
theorem CirclePower1513188 : (g^(1513188:Nat)).val = (1556112835,1037626275) := by
  exact circle_power_even 756594 436041483 1697668648 1556112835 1037626275 CirclePower756594 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2691946663505308615) 1556112835 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1480507909833049968) 1037626275 2147483647).mpr (by norm_num))
theorem CirclePower3026376 : (g^(3026376:Nat)).val = (1884441605,1485264934) := by
  exact circle_power_even 1513188 1556112835 1037626275 1884441605 1485264934 CirclePower1513188 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1344818868681361600) 1884441605 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3229327128921479250) 1485264934 2147483647).mpr (by norm_num))
theorem CirclePower6052752 : (g^(6052752:Nat)).val = (414082071,626438736) := by
  exact circle_power_even 3026376 1884441605 1485264934 414082071 626438736 CirclePower3026376 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1345108238484951669) 414082071 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5597790072154358140) 626438736 2147483647).mpr (by norm_num))
theorem CirclePower12105504 : (g^(12105504:Nat)).val = (374381155,1678297943) := by
  exact circle_power_even 6052752 414082071 626438736 374381155 1678297943 CirclePower6052752 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-220961528437628655) 374381155 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (518794098315004512) 1678297943 2147483647).mpr (by norm_num))
theorem CirclePower24211008 : (g^(24211008:Nat)).val = (1170101304,548598654) := by
  exact circle_power_even 12105504 374381155 1678297943 1170101304 548598654 CirclePower12105504 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2676522736258897224) 1170101304 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1256646244668928330) 548598654 2147483647).mpr (by norm_num))
theorem CirclePower48422016 : (g^(48422016:Nat)).val = (1772762140,1019175918) := by
  exact circle_power_even 24211008 1170101304 548598654 1772762140 1019175918 CirclePower24211008 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1068176578451888700) 1772762140 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1283832000836089632) 1019175918 2147483647).mpr (by norm_num))
theorem CirclePower96844032 : (g^(96844032:Nat)).val = (504038849,1658460634) := by
  exact circle_power_even 48422016 1772762140 1019175918 504038849 1658460634 CirclePower48422016 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2103966053186236876) 504038849 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3613512962860289040) 1658460634 2147483647).mpr (by norm_num))
theorem CirclePower193688064 : (g^(193688064:Nat)).val = (59280972,285262130) := by
  exact circle_power_even 96844032 504038849 1658460634 59280972 285262130 CirclePower96844032 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2496436513226437155) 59280972 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1671857178146340532) 285262130 2147483647).mpr (by norm_num))
theorem CirclePower387376128 : (g^(387376128:Nat)).val = (266517972,1624669734) := by
  exact circle_power_even 193688064 59280972 285262130 266517972 1624669734 CirclePower193688064 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-77860249170872116) 266517972 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33821232682380720) 1624669734 2147483647).mpr (by norm_num))
theorem CirclePower774752256 : (g^(774752256:Nat)).val = (571923305,1621517608) := by
  exact circle_power_even 387376128 266517972 1624669734 571923305 1621517608 CirclePower387376128 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2568519915176637972) 571923305 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (866007365350918896) 1621517608 2147483647).mpr (by norm_num))
theorem CirclePower475762688 : (g^(475762688:Nat)).val = (1101401237,1343466215) := by
  exact circle_power_even 237881344 525966039 571923305 1101401237 1343466215 CirclePower237881344 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-50455992620773504) 1101401237 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (601624470685277790) 1343466215 2147483647).mpr (by norm_num))
theorem SecondGeometry18X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨121400,by omega⟩ = (525966039 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(237881344:Int)) = _
  exact circle_nat_coordinate 237881344 _ _ CirclePower237881344
#print axioms SecondGeometry18X0
theorem SecondGeometry18X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨121402,by omega⟩ = (571923305 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(774752256:Int)) = _
  exact circle_nat_coordinate 774752256 _ _ CirclePower774752256
#print axioms SecondGeometry18X1
theorem SecondGeometry18X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨60700,by omega⟩ = (1101401237 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(475762688:Int)) = _
  exact circle_nat_coordinate 475762688 _ _ CirclePower475762688
#print axioms SecondGeometry18X2
end AspisRefine.PinnedArithmetic
