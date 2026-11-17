import AspisPinnedSecondGeometry10
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower124 : (g^(124:Nat)).val = (264684109,401121384) := by
  exact circle_power_even 62 440589667 369146577 264684109 401121384 CirclePower62 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57850059356353960) 264684109 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (325284334869239718) 401121384 2147483647).mpr (by norm_num))
theorem CirclePower248 : (g^(248:Nat)).val = (1426926249,1272112238) := by
  exact circle_power_even 124 264684109 401121384 1426926249 1272112238 CirclePower124 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-90840687144951575) 1426926249 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (212340912249773712) 1272112238 2147483647).mpr (by norm_num))
theorem CirclePower249 : (g^(249:Nat)).val = (1744129065,1490136674) := by
  exact circle_power_odd 248 1426926249 1272112238 1744129065 1490136674 CirclePower248 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1613053355113137376) 1744129065 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1809359356825266403) 1490136674 2147483647).mpr (by norm_num))
theorem CirclePower498 : (g^(498:Nat)).val = (1596061297,646835308) := by
  exact circle_power_even 249 1744129065 1490136674 1596061297 646835308 CirclePower249 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (821478888177991949) 1596061297 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5197981367891659620) 646835308 2147483647).mpr (by norm_num))
theorem CirclePower499 : (g^(499:Nat)).val = (1029352288,331275798) := by
  exact circle_power_odd 498 1596061297 646835308 1029352288 331275798 CirclePower498 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-820194814885723890) 1029352288 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2023824596122385047) 331275798 2147483647).mpr (by norm_num))
theorem CirclePower998 : (g^(998:Nat)).val = (524558114,37607797) := by
  exact circle_power_even 499 1029352288 331275798 524558114 37607797 CirclePower499 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (949822478470298140) 524558114 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (681999001260651648) 37607797 2147483647).mpr (by norm_num))
theorem CirclePower1996 : (g^(1996:Nat)).val = (586729394,1884844342) := by
  exact circle_power_even 998 524558114 37607797 586729394 1884844342 CirclePower998 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273746868568043787) 586729394 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39454950132029716) 1884844342 2147483647).mpr (by norm_num))
theorem CirclePower1997 : (g^(1997:Nat)).val = (1903313630,581602687) := by
  exact circle_power_odd 1996 586729394 1884844342 1903313630 581602687 CirclePower1996 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2390004908997196678) 1903313630 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (743979812263313946) 581602687 2147483647).mpr (by norm_num))
theorem CirclePower3994 : (g^(3994:Nat)).val = (2138487078,1901193756) := by
  exact circle_power_even 1997 1903313630 581602687 2138487078 1901193756 CirclePower1997 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3284341088618156931) 2138487078 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2213944642823447620) 1901193756 2147483647).mpr (by norm_num))
theorem CirclePower3995 : (g^(3995:Nat)).val = (1390613409,1051879628) := by
  exact circle_power_odd 3994 2138487078 1901193756 1390613409 1051879628 CirclePower3994 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2410736156144803032) 1390613409 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2711626902039110706) 1051879628 2147483647).mpr (by norm_num))
theorem CirclePower7990 : (g^(7990:Nat)).val = (1432854141,854663908) := by
  exact circle_power_even 3995 1390613409 1051879628 1432854141 854663908 CirclePower3995 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (827354901489182897) 1432854141 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2925515830701463704) 854663908 2147483647).mpr (by norm_num))
theorem CirclePower7991 : (g^(7991:Nat)).val = (206935746,503092201) := by
  exact circle_power_odd 7990 1432854141 854663908 206935746 503092201 CirclePower7990 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1083723937169676002) 206935746 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1816875993131836859) 503092201 2147483647).mpr (by norm_num))
theorem CirclePower15982 : (g^(15982:Nat)).val = (1301831941,111587063) := by
  exact circle_power_even 7991 206935746 503092201 1301831941 111587063 CirclePower7991 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-210279359734447885) 1301831941 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (208215519841433892) 111587063 2147483647).mpr (by norm_num))
theorem CirclePower15983 : (g^(15983:Nat)).val = (1344482848,1869676623) := by
  exact circle_power_odd 15982 1301831941 111587063 1344482848 1869676623 CirclePower15982 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-141493712574181967) 1344482848 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1650738292970212569) 1869676623 2147483647).mpr (by norm_num))
theorem CirclePower31966 : (g^(31966:Nat)).val = (779554470,2038495808) := by
  exact circle_power_even 15983 1344482848 1869676623 779554470 2038495808 CirclePower15983 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1688056546026493025) 779554470 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5027496301860124608) 2038495808 2147483647).mpr (by norm_num))
theorem CirclePower63932 : (g^(63932:Nat)).val = (806431184,777668223) := by
  exact circle_power_even 31966 779554470 2038495808 806431184 777668223 CirclePower31966 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3547759987536591964) 806431184 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3178237038405323520) 777668223 2147483647).mpr (by norm_num))
theorem CirclePower127864 : (g^(127864:Nat)).val = (1291998545,1559584642) := by
  exact circle_power_even 63932 806431184 777668223 1291998545 1559584642 CirclePower63932 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45563389463664127) 1291998545 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1254271811666132064) 1559584642 2147483647).mpr (by norm_num))
theorem CirclePower127865 : (g^(127865:Nat)).val = (1995799982,1515079328) := by
  exact circle_power_odd 127864 1291998545 1559584642 1995799982 1515079328 CirclePower127864 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1977571762441225276) 1995799982 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1638269433477966819) 1515079328 2147483647).mpr (by norm_num))
theorem CirclePower255730 : (g^(255730:Nat)).val = (1184608673,159054005) := by
  exact circle_power_even 127865 1995799982 1515079328 1184608673 159054005 CirclePower127865 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1687752198018268740) 1184608673 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6047590591101944192) 159054005 2147483647).mpr (by norm_num))
theorem CirclePower511460 : (g^(511460:Nat)).val = (240262612,708488658) := by
  exact circle_power_even 255730 1184608673 159054005 240262612 708488658 CirclePower255730 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1377999531640280904) 240262612 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376833507596770730) 708488658 2147483647).mpr (by norm_num))
theorem CirclePower1022920 : (g^(1022920:Nat)).val = (566740360,411860147) := by
  exact circle_power_even 511460 240262612 708488658 566740360 411860147 CirclePower511460 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-444230055789578420) 566740360 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (340446671086909392) 411860147 2147483647).mpr (by norm_num))
theorem CirclePower2045840 : (g^(2045840:Nat)).val = (361341894,1584336148) := by
  exact circle_power_even 1022920 566740360 411860147 361341894 1584336148 CirclePower1022920 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (151565854966067991) 361341894 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (466835535960865840) 1584336148 2147483647).mpr (by norm_num))
theorem CirclePower4091680 : (g^(4091680:Nat)).val = (1688401347,1704934041) := by
  exact circle_power_even 2045840 361341894 1584336148 1688401347 1704934041 CirclePower2045840 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2379553065499970668) 1688401347 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1144974048901968624) 1704934041 2147483647).mpr (by norm_num))
theorem CirclePower8183360 : (g^(8183360:Nat)).val = (1001686019,1747692525) := by
  exact circle_power_even 4091680 1688401347 1704934041 1001686019 1747692525 CirclePower4091680 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-56100975609175272) 1001686019 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5757225862741106454) 1747692525 2147483647).mpr (by norm_num))
theorem CirclePower16366720 : (g^(16366720:Nat)).val = (1279852702,1590199231) := by
  exact circle_power_even 8183360 1001686019 1747692525 1279852702 1590199231 CirclePower8183360 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2051054281280807264) 1279852702 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3501278335606615950) 1590199231 2147483647).mpr (by norm_num))
theorem CirclePower32733440 : (g^(32733440:Nat)).val = (791050180,2070600151) := by
  exact circle_power_even 16366720 1279852702 1590199231 791050180 2070600151 CirclePower16366720 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-890710655456290557) 791050180 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4070441565027344324) 2070600151 2147483647).mpr (by norm_num))
theorem CirclePower65466880 : (g^(65466880:Nat)).val = (522990374,1256462744) := by
  exact circle_power_even 32733440 791050180 2070600151 522990374 1256462744 CirclePower32733440 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3661624598043190401) 522990374 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3275897244313154360) 1256462744 2147483647).mpr (by norm_num))
theorem CirclePower130933760 : (g^(130933760:Nat)).val = (901727066,1587830321) := by
  exact circle_power_even 65466880 522990374 1256462744 901727066 1587830321 CirclePower65466880 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1305179695763349660) 901727066 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1314235840803252512) 1587830321 2147483647).mpr (by norm_num))
theorem CirclePower261867520 : (g^(261867520:Nat)).val = (1496021610,997774487) := by
  exact circle_power_even 130933760 901727066 1587830321 1496021610 997774487 CirclePower130933760 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1708093426729994685) 1496021610 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2863579153322336372) 997774487 2147483647).mpr (by norm_num))
theorem CirclePower23 : (g^(23:Nat)).val = (691927567,1485906996) := by
  exact circle_power_odd 22 37364290 2024302508 691927567 1485906996 CirclePower22 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2566839513397823504) 691927567 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (47378365526605686) 1485906996 2147483647).mpr (by norm_num))
theorem CirclePower46 : (g^(46:Nat)).val = (1969372712,2106756523) := by
  exact circle_power_even 23 691927567 1485906996 1969372712 2106756523 CirclePower23 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1729155842787204527) 1969372712 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2056280025061117464) 2106756523 2147483647).mpr (by norm_num))
theorem CirclePower47 : (g^(47:Nat)).val = (250390235,1321538300) := by
  exact circle_power_odd 46 1969372712 2106756523 250390235 1321538300 CirclePower46 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2671392175407626005) 250390235 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2497187886923087022) 1321538300 2147483647).mpr (by norm_num))
theorem CirclePower94 : (g^(94:Nat)).val = (210531009,2093722465) := by
  exact circle_power_even 47 250390235 1321538300 210531009 2093722465 CirclePower47 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1683768208583534775) 210531009 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (661800570997001000) 2093722465 2147483647).mpr (by norm_num))
theorem CirclePower95 : (g^(95:Nat)).val = (1583351983,982634748) := by
  exact circle_power_odd 94 210531009 2093722465 1583351983 982634748 CirclePower94 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2654864839279641677) 1583351983 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266955812707564337) 982634748 2147483647).mpr (by norm_num))
theorem CirclePower190 : (g^(190:Nat)).val = (440498398,1405716006) := by
  exact circle_power_even 95 1583351983 982634748 440498398 1405716006 CirclePower95 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1541432454093008785) 440498398 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3111713353621010568) 1405716006 2147483647).mpr (by norm_num))
theorem CirclePower380 : (g^(380:Nat)).val = (1851733557,955506512) := by
  exact circle_power_even 190 440498398 1405716006 1851733557 955506512 CirclePower190 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1781998650884025632) 1851733557 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1238431297371916776) 955506512 2147483647).mpr (by norm_num))
theorem CirclePower760 : (g^(760:Nat)).val = (1677239789,1455954222) := by
  exact circle_power_even 380 1851733557 955506512 1677239789 1455954222 CirclePower380 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2515924471645466105) 1677239789 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3538686944404846368) 1455954222 2147483647).mpr (by norm_num))
theorem CirclePower761 : (g^(761:Nat)).val = (1026880485,1024330129) := by
  exact circle_power_odd 760 1677239789 1455954222 1026880485 1024330129 CirclePower760 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1846167163888287128) 1026880485 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2126759885369933791) 1024330129 2147483647).mpr (by norm_num))
theorem CirclePower1522 : (g^(1522:Nat)).val = (2035429997,412240028) := by
  exact circle_power_even 761 1026880485 1024330129 2035429997 412240028 CirclePower761 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5231317296678584) 2035429997 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2103729239335265130) 412240028 2147483647).mpr (by norm_num))
theorem CirclePower1523 : (g^(1523:Nat)).val = (1166822544,2067524009) := by
  exact circle_power_odd 1522 2035429997 412240028 1166822544 2067524009 CirclePower1522 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-522725225346991050) 1166822544 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2580949301909334587) 2067524009 2147483647).mpr (by norm_num))
theorem CirclePower3046 : (g^(3046:Nat)).val = (878664357,1726346374) := by
  exact circle_power_even 1523 1166822544 2067524009 878664357 1726346374 CirclePower1523 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2913180678604800145) 878664357 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4824867247924917792) 1726346374 2147483647).mpr (by norm_num))
theorem CirclePower6092 : (g^(6092:Nat)).val = (133717519,335778429) := by
  exact circle_power_even 3046 878664357 1726346374 133717519 335778429 CirclePower3046 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2208220750760724427) 133717519 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3033758053339983036) 335778429 2147483647).mpr (by norm_num))
theorem CirclePower6093 : (g^(6093:Nat)).val = (1605699378,1870662194) := by
  exact circle_power_odd 6092 133717519 335778429 1605699378 1870662194 CirclePower6092 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-425771017612931029) 1605699378 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (169555395705783995) 1870662194 2147483647).mpr (by norm_num))
theorem CirclePower12186 : (g^(12186:Nat)).val = (552532209,1006905681) := by
  exact circle_power_even 6093 1605699378 1870662194 552532209 1006905681 CirclePower6093 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-921106551551306752) 552532209 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6007442242707830664) 1006905681 2147483647).mpr (by norm_num))
theorem CirclePower12187 : (g^(12187:Nat)).val = (577838333,409229686) := by
  exact circle_power_odd 12186 552532209 1006905681 577838333 409229686 CirclePower12186 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1276768307048802045) 577838333 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (700617375614118369) 409229686 2147483647).mpr (by norm_num))
theorem CirclePower24374 : (g^(24374:Nat)).val = (802003656,154603261) := by
  exact circle_power_even 12187 577838333 409229686 802003656 154603261 CirclePower12187 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166428203180560293) 802003656 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (472937199144706876) 154603261 2147483647).mpr (by norm_num))
theorem CirclePower24375 : (g^(24375:Nat)).val = (99515823,842415663) := by
  exact circle_power_odd 24374 802003656 154603261 99515823 842415663 CirclePower24374 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-196038761218347491) 99515823 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1016950118206431410) 842415663 2147483647).mpr (by norm_num))
theorem CirclePower48750 : (g^(48750:Nat)).val = (180189084,418268016) := by
  exact circle_power_even 24375 99515823 842415663 180189084 418268016 CirclePower24375 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-699760750240362240) 180189084 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (167667376023071298) 418268016 2147483647).mpr (by norm_num))
theorem CirclePower48751 : (g^(48751:Nat)).val = (1718009458,2029291174) := by
  exact circle_power_odd 48750 180189084 418268016 1718009458 2029291174 CirclePower48750 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-530368789110375000) 1718009458 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (228481889724076164) 2029291174 2147483647).mpr (by norm_num))
theorem CirclePower97502 : (g^(97502:Nat)).val = (1961032068,125188118) := by
  exact circle_power_even 48751 1718009458 2029291174 1961032068 125188118 CirclePower48751 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1166466171096844512) 1961032068 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6972682859935847384) 125188118 2147483647).mpr (by norm_num))
theorem CirclePower195004 : (g^(195004:Nat)).val = (368969109,796745445) := by
  exact circle_power_even 97502 1961032068 125188118 368969109 796745445 CirclePower97502 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3829974706835974700) 368969109 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (490995827861136048) 796745445 2147483647).mpr (by norm_num))
theorem CirclePower390008 : (g^(390008:Nat)).val = (321189207,509806954) := by
  exact circle_power_even 195004 368969109 796745445 321189207 509806954 CirclePower195004 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-498665100731994144) 321189207 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (587948913882917010) 509806954 2147483647).mpr (by norm_num))
theorem CirclePower390009 : (g^(390009:Nat)).val = (1691653233,448014779) := by
  exact circle_power_odd 390008 321189207 509806954 1691653233 448014779 CirclePower390008 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-646441244477238728) 1691653233 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407271712915608269) 448014779 2147483647).mpr (by norm_num))
theorem CirclePower780018 : (g^(780018:Nat)).val = (290506172,1125597956) := by
  exact circle_power_even 390009 1691653233 448014779 290506172 1125597956 CirclePower390009 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2660973418516933448) 290506172 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1515771298654261014) 1125597956 2147483647).mpr (by norm_num))
theorem CirclePower1560036 : (g^(1560036:Nat)).val = (1361384219,1408593929) := by
  exact circle_power_even 780018 290506172 1125597956 1361384219 1408593929 CirclePower780018 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1182576922581284352) 1361384219 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (653986306817168864) 1408593929 2147483647).mpr (by norm_num))
theorem CirclePower3120072 : (g^(3120072:Nat)).val = (559413128,594820263) := by
  exact circle_power_even 1560036 1361384219 1408593929 559413128 594820263 CirclePower1560036 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-130769865073417080) 559413128 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3835275091839612902) 594820263 2147483647).mpr (by norm_num))
theorem CirclePower6240144 : (g^(6240144:Nat)).val = (216965292,1384472024) := by
  exact circle_power_even 3120072 559413128 594820263 216965292 1384472024 CirclePower3120072 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-40868097496644785) 216965292 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (665500527845225328) 1384472024 2147483647).mpr (by norm_num))
theorem CirclePower12480288 : (g^(12480288:Nat)).val = (200006940,1724959480) := by
  exact circle_power_even 6240144 216965292 1384472024 200006940 1724959480 CirclePower6240144 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1869688847306011312) 200006940 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (600764753905982016) 1724959480 2147483647).mpr (by norm_num))
theorem CirclePower24960576 : (g^(24960576:Nat)).val = (855322463,43213570) := by
  exact circle_power_even 12480288 200006940 1724959480 855322463 43213570 CirclePower12480288 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2935482431593706800) 855322463 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (690007734437582400) 43213570 2147483647).mpr (by norm_num))
theorem CirclePower49921152 : (g^(49921152:Nat)).val = (985161309,2008512709) := by
  exact circle_power_even 24960576 855322463 43213570 985161309 2008512709 CirclePower24960576 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (729709103080241469) 985161309 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73923074254845820) 2008512709 2147483647).mpr (by norm_num))
theorem CirclePower99842304 : (g^(99842304:Nat)).val = (248584633,84250772) := by
  exact circle_power_even 49921152 985161309 2008512709 248584633 84250772 CirclePower49921152 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3063580497463925200) 248584633 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3957418019083152162) 84250772 2147483647).mpr (by norm_num))
theorem CirclePower199684608 : (g^(199684608:Nat)).val = (12416462,454655417) := by
  exact circle_power_even 99842304 248584633 84250772 12416462 454655417 CirclePower99842304 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54696127181148705) 12416462 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41886894475173352) 454655417 2147483647).mpr (by norm_num))
theorem CirclePower399369216 : (g^(399369216:Nat)).val = (1355158627,225159397) := by
  exact circle_power_even 199684608 12416462 454655417 1355158627 225159397 CirclePower199684608 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-206557379678846445) 1355158627 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11290423416549308) 225159397 2147483647).mpr (by norm_num))
theorem CirclePower798738432 : (g^(798738432:Nat)).val = (997774487,651462037) := by
  exact circle_power_even 399369216 1355158627 225159397 997774487 651462037 CirclePower399369216 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1785758150275121520) 997774487 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (610253398589335838) 651462037 2147483647).mpr (by norm_num))
theorem CirclePower523735040 : (g^(523735040:Nat)).val = (411529672,642148254) := by
  exact circle_power_even 261867520 1496021610 997774487 411529672 642148254 CirclePower261867520 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1242526730678878931) 411529672 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2985384388917328140) 642148254 2147483647).mpr (by norm_num))
theorem SecondGeometry11X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨126200,by omega⟩ = (1496021610 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(261867520:Int)) = _
  exact circle_nat_coordinate 261867520 _ _ CirclePower261867520
#print axioms SecondGeometry11X0
theorem SecondGeometry11X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨126202,by omega⟩ = (997774487 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(798738432:Int)) = _
  exact circle_nat_coordinate 798738432 _ _ CirclePower798738432
#print axioms SecondGeometry11X1
theorem SecondGeometry11X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨63100,by omega⟩ = (411529672 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(523735040:Int)) = _
  exact circle_nat_coordinate 523735040 _ _ CirclePower523735040
#print axioms SecondGeometry11X2
end AspisRefine.PinnedArithmetic
