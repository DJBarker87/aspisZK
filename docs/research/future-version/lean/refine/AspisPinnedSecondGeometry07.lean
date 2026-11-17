import AspisPinnedSecondGeometry06
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower352 : (g^(352:Nat)).val = (2122028404,1461483964) := by
  exact circle_power_even 176 1326093758 824702110 2122028404 1461483964 CirclePower176 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1078391084768110464) 2122028404 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2187264640560858760) 1461483964 2147483647).mpr (by norm_num))
theorem CirclePower704 : (g^(704:Nat)).val = (1130890301,1314091057) := by
  exact circle_power_even 352 2122028404 1461483964 1130890301 1314091057 CirclePower352 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2367069170353633920) 1130890301 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6202620967197026912) 1314091057 2147483647).mpr (by norm_num))
theorem CirclePower705 : (g^(705:Nat)).val = (847963486,808484133) := by
  exact circle_power_odd 704 1130890301 1314091057 847963486 808484133 CirclePower704 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1666282994512786309) 847963486 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1433982274812210837) 808484133 2147483647).mpr (by norm_num))
theorem CirclePower1410 : (g^(1410:Nat)).val = (1167904986,695373875) := by
  exact circle_power_even 705 847963486 808484133 1167904986 695373875 CirclePower705 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (65395480276510507) 1167904986 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1371130047588735276) 695373875 2147483647).mpr (by norm_num))
theorem CirclePower1411 : (g^(1411:Nat)).val = (1669035891,931705691) := by
  exact circle_power_odd 1410 1167904986 695373875 1669035891 931705691 CirclePower1410 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-881742292569514153) 1669035891 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1480917331779397228) 931705691 2147483647).mpr (by norm_num))
theorem CirclePower2822 : (g^(2822:Nat)).val = (2132747021,223630738) := by
  exact circle_power_even 1411 1669035891 931705691 2132747021 223630738 CirclePower1411 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1917605310804376400) 2132747021 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3110100476255911362) 223630738 2147483647).mpr (by norm_num))
theorem CirclePower5644 : (g^(5644:Nat)).val = (1281671060,432829128) := by
  exact circle_power_even 2822 2132747021 223630738 1281671060 432829128 CirclePower2822 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4498599148605949797) 1281671060 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (953895580547062996) 432829128 2147483647).mpr (by norm_num))
theorem CirclePower11288 : (g^(11288:Nat)).val = (288112824,1924566074) := by
  exact circle_power_even 5644 1281671060 432829128 288112824 1924566074 CirclePower5644 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1455339651996283216) 288112824 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1109489134565271360) 1924566074 2147483647).mpr (by norm_num))
theorem CirclePower22576 : (g^(22576:Nat)).val = (64268666,859726368) := by
  exact circle_power_even 11288 288112824 1924566074 64268666 859726368 CirclePower11288 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3620945573838518500) 64268666 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1108984333109465952) 859726368 2147483647).mpr (by norm_num))
theorem CirclePower22577 : (g^(22577:Nat)).val = (748879910,1212513109) := by
  exact circle_power_odd 22576 64268666 859726368 748879910 1212513109 CirclePower22576 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1090143199040311532) 748879910 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81493430055890854) 1212513109 2147483647).mpr (by norm_num))
theorem CirclePower45154 : (g^(45154:Nat)).val = (535415456,1833333543) := by
  exact circle_power_even 22577 748879910 1212513109 535415456 1833333543 CirclePower22577 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-909366919895237781) 535415456 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1816053415883480380) 1833333543 2147483647).mpr (by norm_num))
theorem CirclePower45155 : (g^(45155:Nat)).val = (410838053,444789113) := by
  exact circle_power_odd 45154 535415456 1833333543 410838053 444789113 CirclePower45154 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2324688606955647977) 410838053 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (678913132091603374) 444789113 2147483647).mpr (by norm_num))
theorem CirclePower90310 : (g^(90310:Nat)).val = (129137028,257305533) := by
  exact circle_power_even 45155 410838053 444789113 129137028 257305533 CirclePower45155 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-29049449250495960) 129137028 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (365472586361033978) 257305533 2147483647).mpr (by norm_num))
theorem CirclePower180620 : (g^(180620:Nat)).val = (1533613160,1893856888) := by
  exact circle_power_even 90310 129137028 257305533 1533613160 1893856888 CirclePower90310 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-49529765311741305) 1533613160 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66455343639151848) 1893856888 2147483647).mpr (by norm_num))
theorem CirclePower180621 : (g^(180621:Nat)).val = (1382403005,902161126) := by
  exact circle_power_odd 180620 1533613160 1893856888 1382403005 902161126 CirclePower180620 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2401432921986760504) 1382403005 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1944639622576104456) 902161126 2147483647).mpr (by norm_num))
theorem CirclePower361242 : (g^(361242:Nat)).val = (1554255631,1656806859) := by
  exact circle_power_even 180621 1382403005 902161126 1554255631 1656806859 CirclePower180621 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1097143370967442149) 1554255631 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2494300503153167260) 1656806859 2147483647).mpr (by norm_num))
theorem CirclePower722484 : (g^(722484:Nat)).val = (776918426,1336028179) := by
  exact circle_power_even 361242 1554255631 1656806859 776918426 1336028179 CirclePower361242 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-329298401534237720) 776918426 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5150202780160346058) 1336028179 2147483647).mpr (by norm_num))
theorem CirclePower1444968 : (g^(1444968:Nat)).val = (161805680,363285495) := by
  exact circle_power_even 722484 776918426 1336028179 161805680 363285495 CirclePower722484 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1181369054423738565) 161805680 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2075969819840652508) 363285495 2147483647).mpr (by norm_num))
theorem CirclePower2889936 : (g^(2889936:Nat)).val = (118698036,1602524299) := by
  exact circle_power_even 1444968 161805680 363285495 118698036 1602524299 CirclePower1444968 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-105795272797132625) 118698036 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117563313105223200) 1602524299 2147483647).mpr (by norm_num))
theorem CirclePower5779872 : (g^(5779872:Nat)).val = (308235627,918658052) := by
  exact circle_power_even 2889936 118698036 1602524299 308235627 918658052 CirclePower2889936 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2553994905135184105) 308235627 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380432973867153528) 918658052 2147483647).mpr (by norm_num))
theorem CirclePower11559744 : (g^(11559744:Nat)).val = (921517799,677564633) := by
  exact circle_power_even 5779872 308235627 918658052 921517799 677564633 CirclePower5779872 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-748923414752351575) 921517799 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (566326281313637208) 677564633 2147483647).mpr (by norm_num))
theorem CirclePower23119488 : (g^(23119488:Nat)).val = (628699773,535894388) := by
  exact circle_power_even 11559744 921517799 677564633 628699773 535894388 CirclePower11559744 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (390101221981379712) 628699773 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1248775738564805534) 535894388 2147483647).mpr (by norm_num))
theorem CirclePower46238976 : (g^(46238976:Nat)).val = (1647258100,163580678) := by
  exact circle_power_even 23119488 628699773 535894388 1647258100 163580678 CirclePower23119488 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108080609480356985) 1647258100 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (673833360175147848) 163580678 2147483647).mpr (by norm_num))
theorem CirclePower92477952 : (g^(92477952:Nat)).val = (328250461,1288056765) := by
  exact circle_power_even 46238976 1647258100 163580678 328250461 1288056765 CirclePower46238976 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2686700609800670316) 328250461 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (538919193677983600) 1288056765 2147483647).mpr (by norm_num))
theorem CirclePower184955904 : (g^(184955904:Nat)).val = (1902183893,1429791686) := by
  exact circle_power_even 92477952 328250461 1288056765 1902183893 1429791686 CirclePower92477952 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1551341864715552704) 1902183893 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (845610453810837330) 1429791686 2147483647).mpr (by norm_num))
theorem CirclePower369911808 : (g^(369911808:Nat)).val = (871577120,144074660) := by
  exact circle_power_even 184955904 1902183893 1429791686 871577120 144074660 CirclePower184955904 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1573999297433912853) 871577120 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5439453430909027196) 144074660 2147483647).mpr (by norm_num))
theorem CirclePower216 : (g^(216:Nat)).val = (1396449152,728546296) := by
  exact circle_power_even 108 467798412 1281237586 1396449152 728546296 CirclePower108 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1422734397509385652) 1396449152 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1198721816251026864) 728546296 2147483647).mpr (by norm_num))
theorem CirclePower432 : (g^(432:Nat)).val = (2080418350,1727780629) := by
  exact circle_power_even 216 1396449152 728546296 2080418350 1727780629 CirclePower216 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1419290528706199488) 2080418350 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2034755714483881984) 1727780629 2147483647).mpr (by norm_num))
theorem CirclePower864 : (g^(864:Nat)).val = (1921307644,464663069) := by
  exact circle_power_even 432 2080418350 1727780629 1921307644 464663069 CirclePower432 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1342914609069086859) 1921307644 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7189013050692284300) 464663069 2147483647).mpr (by norm_num))
theorem CirclePower1728 : (g^(1728:Nat)).val = (1136461567,2028297119) := by
  exact circle_power_even 864 1921307644 464663069 1136461567 2028297119 CirclePower864 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3475511295200331975) 1136461567 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1785521412708398872) 2028297119 2147483647).mpr (by norm_num))
theorem CirclePower1729 : (g^(1729:Nat)).val = (609956699,321842624) := by
  exact circle_power_odd 1728 1136461567 2028297119 609956699 321842624 CirclePower1728 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2571904725175914803) 609956699 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1441046707397700879) 321842624 2147483647).mpr (by norm_num))
theorem CirclePower3458 : (g^(3458:Nat)).val = (1587929197,1736262234) := by
  exact circle_power_even 1729 609956699 321842624 1587929197 1736262234 CirclePower1729 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268464500031771225) 1587929197 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (392620129065076352) 1736262234 2147483647).mpr (by norm_num))
theorem CirclePower3459 : (g^(3459:Nat)).val = (698749790,1561915014) := by
  exact circle_power_odd 3458 1587929197 1736262234 698749790 1561915014 CirclePower3458 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2201601037364534188) 698749790 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2013512999355420599) 1561915014 2147483647).mpr (by norm_num))
theorem CirclePower6918 : (g^(6918:Nat)).val = (299410636,269786125) := by
  exact circle_power_even 3459 698749790 1561915014 299410636 269786125 CirclePower3459 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1951327241933576096) 299410636 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2182775576060694120) 269786125 2147483647).mpr (by norm_num))
theorem CirclePower13836 : (g^(13836:Nat)).val = (967178757,490030370) := by
  exact circle_power_even 6918 299410636 269786125 967178757 490030370 CirclePower6918 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16862175707408871) 967178757 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161553670540451000) 490030370 2147483647).mpr (by norm_num))
theorem CirclePower27672 : (g^(27672:Nat)).val = (623696891,188632151) := by
  exact circle_power_even 13836 967178757 490030370 623696891 188632151 CirclePower13836 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (695304984469728149) 623696891 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (947893928297700180) 188632151 2147483647).mpr (by norm_num))
theorem CirclePower55344 : (g^(55344:Nat)).val = (1748422140,221671990) := by
  exact circle_power_even 27672 623696891 188632151 1748422140 221671990 CirclePower27672 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (353415723452179080) 1748422140 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235298572242685082) 221671990 2147483647).mpr (by norm_num))
theorem CirclePower55345 : (g^(55345:Nat)).val = (1533143961,679364986) := by
  exact circle_power_odd 55344 1748422140 221671990 1533143961 679364986 CirclePower55344 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-281082700651093490) 1533143961 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2217019945558305200) 679364986 2147483647).mpr (by norm_num))
theorem CirclePower110690 : (g^(110690:Nat)).val = (1409519278,1713329349) := by
  exact circle_power_even 55345 1533143961 679364986 1409519278 1713329349 CirclePower55345 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1888993620947989325) 1409519278 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2083128651201499092) 1713329349 2147483647).mpr (by norm_num))
theorem CirclePower110691 : (g^(110691:Nat)).val = (1251605486,140228046) := by
  exact circle_power_odd 110690 1409519278 1713329349 1251605486 140228046 CirclePower110690 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2172521868405854671) 1251605486 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1787287112677082492) 140228046 2147483647).mpr (by norm_num))
theorem CirclePower221382 : (g^(221382:Nat)).val = (1002875802,1392649571) := by
  exact circle_power_even 110691 1251605486 140228046 1002875802 1392649571 CirclePower110691 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1546852387700318080) 1002875802 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (351020383329320712) 1392649571 2147483647).mpr (by norm_num))
theorem CirclePower442764 : (g^(442764:Nat)).val = (2052253282,20112585) := by
  exact circle_power_even 221382 1002875802 1392649571 2052253282 20112585 CirclePower221382 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-933712953369340837) 2052253282 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2793309110843161884) 20112585 2147483647).mpr (by norm_num))
theorem CirclePower442765 : (g^(442765:Nat)).val = (339176241,120729063) := by
  exact circle_power_odd 442764 2052253282 20112585 339176241 120729063 CirclePower442764 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-25502991466585891) 339176241 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2602281425406778256) 120729063 2147483647).mpr (by norm_num))
theorem CirclePower885530 : (g^(885530:Nat)).val = (1313001916,119313907) := by
  exact circle_power_even 442765 339176241 120729063 1313001916 119313907 CirclePower442765 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (100465015806032112) 1313001916 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81896859535584366) 119313907 2147483647).mpr (by norm_num))
theorem CirclePower1771060 : (g^(1771060:Nat)).val = (557590813,215041649) := by
  exact circle_power_even 885530 1313001916 119313907 557590813 215041649 CirclePower885530 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1709738223016066407) 557590813 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313318776992891624) 215041649 2147483647).mpr (by norm_num))
theorem CirclePower3542120 : (g^(3542120:Nat)).val = (497474948,496639066) := by
  exact circle_power_even 1771060 557590813 215041649 497474948 496639066 CirclePower1771060 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (264664603937361768) 497474948 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239810495789541274) 496639066 2147483647).mpr (by norm_num))
theorem CirclePower7084240 : (g^(7084240:Nat)).val = (1802978286,1380950999) := by
  exact circle_power_even 3542120 497474948 496639066 1802978286 1380950999 CirclePower3542120 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830962010250348) 1802978286 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (494130987066237136) 1380950999 2147483647).mpr (by norm_num))
theorem CirclePower14168480 : (g^(14168480:Nat)).val = (252218349,1374664482) := by
  exact circle_power_even 7084240 1802978286 1380950999 252218349 1374664482 CirclePower7084240 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1343705038148399795) 252218349 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4979649330454015428) 1374664482 2147483647).mpr (by norm_num))
theorem CirclePower28336960 : (g^(28336960:Nat)).val = (639530380,135733499) := by
  exact circle_power_even 14168480 252218349 1374664482 639530380 135733499 CirclePower14168480 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1826088342500042523) 639530380 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (693431212157960436) 135733499 2147483647).mpr (by norm_num))
theorem CirclePower56673920 : (g^(56673920:Nat)).val = (1011270452,1092031952) := by
  exact circle_power_even 28336960 639530380 135733499 1011270452 1092031952 CirclePower28336960 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (390575524192161399) 1011270452 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173611392388399240) 1092031952 2147483647).mpr (by norm_num))
theorem CirclePower113347840 : (g^(113347840:Nat)).val = (592806238,1202280634) := by
  exact circle_power_even 56673920 1011270452 1092031952 592806238 1202280634 CirclePower56673920 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-169865857100646000) 592806238 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2208679291394964608) 1202280634 2147483647).mpr (by norm_num))
theorem CirclePower226695680 : (g^(226695680:Nat)).val = (1327084738,987559650) := by
  exact circle_power_even 113347840 592806238 1202280634 1327084738 987559650 CirclePower113347840 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1094059487079729312) 1327084738 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1425438919323589784) 987559650 2147483647).mpr (by norm_num))
theorem CirclePower453391360 : (g^(453391360:Nat)).val = (1959675545,1861772247) := by
  exact circle_power_even 226695680 1327084738 987559650 1959675545 1861772247 CirclePower226695680 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (785879839524406144) 1959675545 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2621150678759243400) 1861772247 2147483647).mpr (by norm_num))
theorem CirclePower906782720 : (g^(906782720:Nat)).val = (144074660,1275906527) := by
  exact circle_power_even 453391360 1959675545 1861772247 144074660 1275906527 CirclePower453391360 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (374132341971618016) 144074660 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7296939085611199230) 1275906527 2147483647).mpr (by norm_num))
theorem CirclePower739823616 : (g^(739823616:Nat)).val = (1116619393,967022059) := by
  exact circle_power_even 369911808 871577120 144074660 1116619393 967022059 CirclePower369911808 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (738889168453378800) 1116619393 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251144354455558400) 967022059 2147483647).mpr (by norm_num))
theorem SecondGeometry07X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨202804,by omega⟩ = (871577120 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(369911808:Int)) = _
  exact circle_nat_coordinate 369911808 _ _ CirclePower369911808
#print axioms SecondGeometry07X0
theorem SecondGeometry07X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨202806,by omega⟩ = (144074660 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(906782720:Int)) = _
  exact circle_nat_coordinate 906782720 _ _ CirclePower906782720
#print axioms SecondGeometry07X1
theorem SecondGeometry07X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨101402,by omega⟩ = (1116619393 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(739823616:Int)) = _
  exact circle_nat_coordinate 739823616 _ _ CirclePower739823616
#print axioms SecondGeometry07X2
end AspisRefine.PinnedArithmetic
