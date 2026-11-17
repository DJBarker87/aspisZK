import AspisPinnedSecondGeometry09
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower19 : (g^(19:Nat)).val = (303421323,878022334) := by
  exact circle_power_odd 18 1273447563 566016170 303421323 878022334 CirclePower18 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-717715193022282784) 303421323 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1614746566986569689) 878022334 2147483647).mpr (by norm_num))
theorem CirclePower38 : (g^(38:Nat)).val = (1101912995,1017254605) := by
  exact circle_power_even 19 303421323 878022334 1101912995 1017254605 CirclePower19 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-678858719751737227) 1101912995 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (532821396411655764) 1017254605 2147483647).mpr (by norm_num))
theorem CirclePower39 : (g^(39:Nat)).val = (1144034002,1214860270) := by
  exact circle_power_odd 38 1101912995 1017254605 1144034002 1214860270 CirclePower38 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1289890863937368925) 1144034002 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1397238707611849095) 1214860270 2147483647).mpr (by norm_num))
theorem CirclePower78 : (g^(78:Nat)).val = (781174115,499310652) := by
  exact circle_power_even 39 1144034002 1214860270 781174115 499310652 CirclePower39 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-167071677892336896) 781174115 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2779682913117801080) 499310652 2147483647).mpr (by norm_num))
theorem CirclePower156 : (g^(156:Nat)).val = (58128200,444904138) := by
  exact circle_power_even 78 781174115 499310652 58128200 444904138 CirclePower78 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (360921870745368121) 58128200 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (780097113372345960) 444904138 2147483647).mpr (by norm_num))
theorem CirclePower312 : (g^(312:Nat)).val = (715656401,189653281) := by
  exact circle_power_even 156 58128200 444904138 715656401 189653281 CirclePower156 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-194560804374283044) 715656401 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51722953428983200) 189653281 2147483647).mpr (by norm_num))
theorem CirclePower624 : (g^(624:Nat)).val = (1784074070,421362258) := by
  exact circle_power_even 312 715656401 189653281 1784074070 421362258 CirclePower312 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (476195717298207840) 1784074070 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (271453169036603362) 421362258 2147483647).mpr (by norm_num))
theorem CirclePower1248 : (g^(1248:Nat)).val = (202925653,1282518697) := by
  exact circle_power_even 624 1784074070 421362258 202925653 1282518697 CirclePower624 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3005374134779506336) 202925653 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1503482957148900120) 1282518697 2147483647).mpr (by norm_num))
theorem CirclePower2496 : (g^(2496:Nat)).val = (603512862,13573590) := by
  exact circle_power_even 1248 202925653 1282518697 603512862 13573590 CirclePower1248 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1603675387509101400) 603512862 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (520511888146868282) 13573590 2147483647).mpr (by norm_num))
theorem CirclePower4992 : (g^(4992:Nat)).val = (2028012531,2010507233) := by
  exact circle_power_even 2496 603512862 13573590 2028012531 2010507233 CirclePower2496 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364043532253942944) 2028012531 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16383672297029160) 2010507233 2147483647).mpr (by norm_num))
theorem CirclePower9984 : (g^(9984:Nat)).val = (1723471681,1868423509) := by
  exact circle_power_even 4992 2028012531 2010507233 1723471681 1868423509 CirclePower4992 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (70695491947709672) 1723471681 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8154667724380273446) 1868423509 2147483647).mpr (by norm_num))
theorem CirclePower9985 : (g^(9985:Nat)).val = (2101555699,1236020776) := by
  exact circle_power_odd 9984 1723471681 1868423509 2101555699 1236020776 CirclePower9984 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2369183096336203545) 2101555699 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2185382471850531481) 1236020776 2147483647).mpr (by norm_num))
theorem CirclePower19970 : (g^(19970:Nat)).val = (1863097084,262968279) := by
  exact circle_power_even 9985 2101555699 1236020776 1863097084 262968279 CirclePower9985 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2888788997295736425) 1863097084 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5195133011770404848) 262968279 2147483647).mpr (by norm_num))
theorem CirclePower39940 : (g^(39940:Nat)).val = (462949430,1727799809) := by
  exact circle_power_even 19970 1863097084 262968279 462949430 1727799809 CirclePower19970 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3401978428649081215) 462949430 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (979870867578796872) 1727799809 2147483647).mpr (by norm_num))
theorem CirclePower79880 : (g^(79880:Nat)).val = (1431300686,1495628091) := by
  exact circle_power_even 39940 462949430 1727799809 1431300686 1495628091 CirclePower39940 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2770970005243111581) 1431300686 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1599767873461317740) 1495628091 2147483647).mpr (by norm_num))
theorem CirclePower159760 : (g^(159760:Nat)).val = (1860569520,1270141334) := by
  exact circle_power_even 79880 1431300686 1495628091 1860569520 1270141334 CirclePower79880 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-188281732844233685) 1860569520 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4281387025298340852) 1270141334 2147483647).mpr (by norm_num))
theorem CirclePower319520 : (g^(319520:Nat)).val = (291876387,1410572225) := by
  exact circle_power_even 159760 1860569520 1270141334 291876387 1410572225 CirclePower159760 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1848459930417730844) 291876387 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4726372504265079360) 1410572225 2147483647).mpr (by norm_num))
theorem CirclePower639040 : (g^(639040:Nat)).val = (215865247,1907152112) := by
  exact circle_power_even 319520 291876387 1410572225 215865247 1907152112 CirclePower319520 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1904522176653276856) 215865247 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (823425449271102150) 1907152112 2147483647).mpr (by norm_num))
theorem CirclePower1278080 : (g^(1278080:Nat)).val = (1322982228,1066799575) := by
  exact circle_power_even 639040 215865247 1907152112 1322982228 1066799575 CirclePower639040 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3590631373443689535) 1322982228 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (823375723446903328) 1066799575 2147483647).mpr (by norm_num))
theorem CirclePower2556160 : (g^(2556160:Nat)).val = (1248765915,980526466) := by
  exact circle_power_even 1278080 1322982228 1066799575 1248765915 980526466 CirclePower1278080 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (612220642383663359) 1248765915 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2822713757125906200) 980526466 2147483647).mpr (by norm_num))
theorem CirclePower5112320 : (g^(5112320:Nat)).val = (1796705838,1813068903) := by
  exact circle_power_even 2556160 1248765915 980526466 1796705838 1813068903 CirclePower2556160 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (597984159939338069) 1796705838 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2448896058992412780) 1813068903 2147483647).mpr (by norm_num))
theorem CirclePower10224640 : (g^(10224640:Nat)).val = (1370025117,512397383) := by
  exact circle_power_even 5112320 1796705838 1813068903 1370025117 512397383 CirclePower5112320 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-59066978722341165) 1370025117 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6515102965432711428) 512397383 2147483647).mpr (by norm_num))
theorem CirclePower20449280 : (g^(20449280:Nat)).val = (1840579932,1646254676) := by
  exact circle_power_even 10224640 1370025117 512397383 1840579932 1646254676 CirclePower10224640 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1614417743105615000) 1840579932 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1403994569190137622) 1646254676 2147483647).mpr (by norm_num))
theorem CirclePower32 : (g^(32:Nat)).val = (334835419,1444967316) := by
  exact circle_power_even 16 708158977 683185920 334835419 1444967316 CirclePower16 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (34746135419440129) 334835419 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (967608484416007680) 1444967316 2147483647).mpr (by norm_num))
theorem CirclePower33 : (g^(33:Nat)).val = (1913739346,534400073) := by
  exact circle_power_odd 32 334835419 1444967316 1913739346 534400073 CirclePower32 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1832235639866906230) 1913739346 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424575272941093469) 534400073 2147483647).mpr (by norm_num))
theorem CirclePower66 : (g^(66:Nat)).val = (235324384,1522698391) := by
  exact circle_power_even 33 1913739346 534400073 235324384 1522698391 CirclePower33 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3376814846406102387) 235324384 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2045404892410744516) 1522698391 2147483647).mpr (by norm_num))
theorem CirclePower132 : (g^(132:Nat)).val = (198245992,796735524) := by
  exact circle_power_even 66 235324384 1522698391 198245992 796735524 CirclePower66 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2263232824249009425) 198245992 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (716656121759732288) 796735524 2147483647).mpr (by norm_num))
theorem CirclePower264 : (g^(264:Nat)).val = (768841324,1818863266) := by
  exact circle_power_even 132 198245992 796735524 768841324 1818863266 CirclePower132 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-595486021859490512) 768841324 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315899248634039616) 1818863266 2147483647).mpr (by norm_num))
theorem CirclePower265 : (g^(265:Nat)).val = (663717594,300942251) := by
  exact circle_power_odd 264 768841324 1818863266 663717594 300942251 CirclePower264 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2306340124170711270) 663717594 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (974899892480700184) 300942251 2147483647).mpr (by norm_num))
theorem CirclePower530 : (g^(530:Nat)).val = (1302204800,247316364) := by
  exact circle_power_even 265 663717594 300942251 1302204800 247316364 CirclePower265 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (349954806148201835) 1302204800 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399481333533328188) 247316364 2147483647).mpr (by norm_num))
theorem CirclePower531 : (g^(531:Nat)).val = (396841239,1761723662) := by
  exact circle_power_odd 530 1302204800 247316364 396841239 1761723662 CirclePower530 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-313600070968961972) 396841239 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1651211082861983128) 1761723662 2147483647).mpr (by norm_num))
theorem CirclePower1062 : (g^(1062:Nat)).val = (404821973,1075277055) := by
  exact circle_power_even 531 396841239 1761723662 404821973 1075277055 CirclePower531 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2946187292279635123) 404821973 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1398249201607394436) 1075277055 2147483647).mpr (by norm_num))
theorem CirclePower1063 : (g^(1063:Nat)).val = (1968865598,1700766466) := by
  exact circle_power_odd 1062 404821973 1075277055 1968865598 1700766466 CirclePower1062 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1363464017930977319) 1968865598 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (513319050124740889) 1700766466 2147483647).mpr (by norm_num))
theorem CirclePower2126 : (g^(2126:Nat)).val = (1893629583,669329965) := by
  exact circle_power_even 1063 1968865598 1700766466 1893629583 669329965 CirclePower1063 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (983825171117768448) 1893629583 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6697161170278873336) 669329965 2147483647).mpr (by norm_num))
theorem CirclePower4252 : (g^(4252:Nat)).val = (70772790,1945183715) := by
  exact circle_power_even 2126 1893629583 669329965 70772790 1945183715 CirclePower2126 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3137830395565852664) 70772790 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2534926045024709190) 1945183715 2147483647).mpr (by norm_num))
theorem CirclePower8504 : (g^(8504:Nat)).val = (334693540,1704314378) := by
  exact circle_power_even 4252 70772790 1945183715 334693540 1704314378 CirclePower4252 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3778730897296817125) 334693540 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (275332157146229700) 1704314378 2147483647).mpr (by norm_num))
theorem CirclePower17008 : (g^(17008:Nat)).val = (1427306407,1757167524) := by
  exact circle_power_even 8504 334693540 1704314378 1427306407 1757167524 CirclePower8504 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2792667733339795284) 1427306407 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1140846024891436240) 1757167524 2147483647).mpr (by norm_num))
theorem CirclePower34016 : (g^(34016:Nat)).val = (1127597396,1320324792) := by
  exact circle_power_even 17008 1427306407 1757167524 1127597396 1320324792 CirclePower17008 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1050434127937040927) 1127597396 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5016032930355052536) 1320324792 2147483647).mpr (by norm_num))
theorem CirclePower68032 : (g^(68032:Nat)).val = (1348045172,799663276) := by
  exact circle_power_even 34016 1127597396 1320324792 1348045172 799663276 CirclePower34016 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-471781668903862448) 1348045172 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2977589594666883264) 799663276 2147483647).mpr (by norm_num))
theorem CirclePower136064 : (g^(136064:Nat)).val = (499846661,1143365719) := by
  exact circle_power_even 68032 1348045172 799663276 499846661 1143365719 CirclePower68032 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1177764430769457408) 499846661 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2155964436875006944) 1143365719 2147483647).mpr (by norm_num))
theorem CirclePower272128 : (g^(272128:Nat)).val = (1262723362,2075976628) := by
  exact circle_power_even 136064 499846661 1143365719 1262723362 2075976628 CirclePower136064 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1057438482871538040) 1262723362 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1143015073888028518) 2075976628 2147483647).mpr (by norm_num))
theorem CirclePower272129 : (g^(272129:Nat)).val = (2011564027,3881518) := by
  exact circle_power_odd 272128 1262723362 2075976628 2011564027 3881518 CirclePower272128 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2632362906050226120) 2011564027 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1601148156346262182) 3881518 2147483647).mpr (by norm_num))
theorem CirclePower544258 : (g^(544258:Nat)).val = (1126566057,6917954) := by
  exact circle_power_even 272129 2011564027 3881518 1126566057 6917954 CirclePower272129 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4046374768538472405) 1126566057 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15615843957905972) 6917954 2147483647).mpr (by norm_num))
theorem CirclePower1088516 : (g^(1088516:Nat)).val = (1466021853,945423832) := by
  exact circle_power_even 544258 1126566057 6917954 1466021853 945423832 CirclePower544258 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1269103222696981133) 1466021853 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15587064320574756) 945423832 2147483647).mpr (by norm_num))
theorem CirclePower2177032 : (g^(2177032:Nat)).val = (375237286,174674231) := by
  exact circle_power_even 1088516 1466021853 945423832 375237286 174674231 CirclePower1088516 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1255393851359989385) 375237286 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2772023996118001392) 174674231 2147483647).mpr (by norm_num))
theorem CirclePower4354064 : (g^(4354064:Nat)).val = (1955247534,1510723595) := by
  exact circle_power_even 2177032 375237286 174674231 1955247534 1510723595 CirclePower2177032 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (110291933829204435) 1955247534 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131088568749154132) 1510723595 2147483647).mpr (by norm_num))
theorem CirclePower8708128 : (g^(8708128:Nat)).val = (1967588288,68349728) := by
  exact circle_power_even 4354064 1955247534 1510723595 1967588288 68349728 CirclePower4354064 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1540707138723357131) 1967588288 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5907677167358729460) 68349728 2147483647).mpr (by norm_num))
theorem CirclePower17416256 : (g^(17416256:Nat)).val = (267395,2033750628) := by
  exact circle_power_even 8708128 1967588288 68349728 267395 2033750628 CirclePower8708128 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3866731985757096960) 267395 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268968248601571328) 2033750628 2147483647).mpr (by norm_num))
theorem CirclePower34832512 : (g^(34832512:Nat)).val = (1266251347,2045586618) := by
  exact circle_power_even 17416256 267395 2033750628 1266251347 2045586618 CirclePower17416256 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4136141545390308359) 1266251347 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1087629498348120) 2045586618 2147483647).mpr (by norm_num))
theorem CirclePower69665024 : (g^(69665024:Nat)).val = (1062130088,144953051) := by
  exact circle_power_even 34832512 1266251347 2045586618 1062130088 144953051 CirclePower34832512 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2581032137961363515) 1062130088 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5180453620895348892) 144953051 2147483647).mpr (by norm_num))
theorem CirclePower139330048 : (g^(139330048:Nat)).val = (2059864659,784398593) := by
  exact circle_power_even 69665024 1062130088 144953051 2059864659 784398593 CirclePower69665024 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1107108936840679143) 2059864659 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (307917993628996976) 784398593 2147483647).mpr (by norm_num))
theorem CirclePower278660096 : (g^(278660096:Nat)).val = (1047687219,1372900577) := by
  exact circle_power_even 139330048 2059864659 784398593 1047687219 1372900577 CirclePower139330048 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3627761260696806632) 1047687219 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3231509880580049574) 1372900577 2147483647).mpr (by norm_num))
theorem CirclePower557320192 : (g^(557320192:Nat)).val = (1646254676,306903715) := by
  exact circle_power_even 278660096 1047687219 1372900577 1646254676 306903715 CirclePower278660096 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-787207485470978968) 1646254676 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2876740774961250726) 306903715 2147483647).mpr (by norm_num))
theorem CirclePower40898560 : (g^(40898560:Nat)).val = (343411812,812121733) := by
  exact circle_power_even 20449280 1840579932 1646254676 343411812 812121733 CirclePower20449280 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (677580027829259648) 343411812 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6060126639213524064) 812121733 2147483647).mpr (by norm_num))
theorem SecondGeometry10X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨3648,by omega⟩ = (1840579932 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(20449280:Int)) = _
  exact circle_nat_coordinate 20449280 _ _ CirclePower20449280
#print axioms SecondGeometry10X0
theorem SecondGeometry10X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨3650,by omega⟩ = (1646254676 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(557320192:Int)) = _
  exact circle_nat_coordinate 557320192 _ _ CirclePower557320192
#print axioms SecondGeometry10X1
theorem SecondGeometry10X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨1824,by omega⟩ = (343411812 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(40898560:Int)) = _
  exact circle_nat_coordinate 40898560 _ _ CirclePower40898560
#print axioms SecondGeometry10X2
end AspisRefine.PinnedArithmetic
