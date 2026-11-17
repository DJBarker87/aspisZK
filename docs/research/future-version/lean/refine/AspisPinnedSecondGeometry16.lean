import AspisPinnedSecondGeometry15
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower76 : (g^(76:Nat)).val = (2095288830,1138360406) := by
  exact circle_power_even 38 1101912995 1017254605 2095288830 1138360406 CirclePower38 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (179405317156164000) 2095288830 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2241852136946183950) 1138360406 2147483647).mpr (by norm_num))
theorem CirclePower152 : (g^(152:Nat)).val = (186674930,98941776) := by
  exact circle_power_even 76 2095288830 1138360406 186674930 98941776 CirclePower76 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3094370867174284064) 186674930 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4770387686412129960) 98941776 2147483647).mpr (by norm_num))
theorem CirclePower153 : (g^(153:Nat)).val = (1201477885,724709579) := by
  exact circle_power_odd 152 186674930 98941776 1201477885 724709579 CirclePower152 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-125459341383267788) 1201477885 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236706018495580942) 724709579 2147483647).mpr (by norm_num))
theorem CirclePower306 : (g^(306:Nat)).val = (1302783265,1840133980) := by
  exact circle_power_even 153 1201477885 724709579 1302783265 1840133980 CirclePower153 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (918345134249715984) 1302783265 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1741445064432320830) 1840133980 2147483647).mpr (by norm_num))
theorem CirclePower307 : (g^(307:Nat)).val = (1181458231,154663034) := by
  exact circle_power_odd 306 1302783265 1840133980 1181458231 154663034 CirclePower306 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2333311639938479010) 1181458231 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1651944586506810055) 154663034 2147483647).mpr (by norm_num))
theorem CirclePower614 : (g^(614:Nat)).val = (1803214051,1960118451) := by
  exact circle_power_even 307 1181458231 154663034 1803214051 1960118451 CirclePower307 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1371922897511564205) 1803214051 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (365455829101465708) 1960118451 2147483647).mpr (by norm_num))
theorem CirclePower1228 : (g^(1228:Nat)).val = (1181065478,160532818) := by
  exact circle_power_even 614 1803214051 1960118451 1181065478 160532818 CirclePower614 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-590483428226808800) 1181065478 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7069026264935110002) 160532818 2147483647).mpr (by norm_num))
theorem CirclePower1229 : (g^(1229:Nat)).val = (746526986,1980347481) := by
  exact circle_power_odd 1228 1181065478 160532818 746526986 1980347481 CirclePower1228 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-203557508841376258) 746526986 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1497604990162212030) 1980347481 2147483647).mpr (by norm_num))
theorem CirclePower2458 : (g^(2458:Nat)).val = (867018652,2019200609) := by
  exact circle_power_even 1229 746526986 1980347481 867018652 2019200609 CirclePower1229 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3364473604676801165) 867018652 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2956765672447244532) 2019200609 2147483647).mpr (by norm_num))
theorem CirclePower2459 : (g^(2459:Nat)).val = (1886204432,1940003068) := by
  exact circle_power_odd 2458 867018652 2019200609 1886204432 1940003068 CirclePower2458 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2560370243486762903) 1886204432 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1099389905535923814) 1940003068 2147483647).mpr (by norm_num))
theorem CirclePower4918 : (g^(4918:Nat)).val = (475229063,1472103872) := by
  exact circle_power_even 2459 1886204432 1940003068 475229063 1472103872 CirclePower2459 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-205844744552970000) 475229063 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7318484769910394752) 1472103872 2147483647).mpr (by norm_num))
theorem CirclePower4919 : (g^(4919:Nat)).val = (276805919,913326632) := by
  exact circle_power_odd 4918 475229063 1472103872 276805919 913326632 CirclePower4918 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1866645113429620530) 276805919 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (602596073461419593) 913326632 2147483647).mpr (by norm_num))
theorem CirclePower9838 : (g^(9838:Nat)).val = (696286965,545688180) := by
  exact circle_power_even 4919 276805919 913326632 696286965 545688180 CirclePower4919 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-757544019927028863) 696286965 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (505628435435869616) 545688180 2147483647).mpr (by norm_num))
theorem CirclePower9839 : (g^(9839:Nat)).val = (556101835,1307784402) := by
  exact circle_power_odd 9838 696286965 545688180 556101835 1307784402 CirclePower9838 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-691939062518778210) 556101835 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (882900104912163555) 1307784402 2147483647).mpr (by norm_num))
theorem CirclePower19678 : (g^(19678:Nat)).val = (1441477673,2130740803) := by
  exact circle_power_even 9839 556101835 1307784402 1441477673 2130740803 CirclePower9839 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1401050791224130379) 1441477673 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1454522611473155340) 2130740803 2147483647).mpr (by norm_num))
theorem CirclePower39356 : (g^(39356:Nat)).val = (52789266,204974391) := by
  exact circle_power_even 19678 1441477673 2130740803 52789266 204974391 CirclePower19678 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2462198487811589880) 52789266 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6142830588949182838) 204974391 2147483647).mpr (by norm_num))
theorem CirclePower39357 : (g^(39357:Nat)).val = (1144214680,656099886) := by
  exact circle_power_odd 39356 52789266 204974391 1144214680 656099886 CirclePower39356 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-259909951094646261) 1144214680 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66937413825440700) 656099886 2147483647).mpr (by norm_num))
theorem CirclePower78714 : (g^(78714:Nat)).val = (1773498733,18260705) := by
  exact circle_power_even 39357 1144214680 656099886 1773498733 18260705 CirclePower39357 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (878760173518289404) 1773498733 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1501438242215052960) 18260705 2147483647).mpr (by norm_num))
theorem CirclePower157428 : (g^(157428:Nat)).val = (794832742,1325895365) := by
  exact circle_power_even 78714 1773498733 18260705 794832742 1325895365 CirclePower78714 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3144964302605508264) 794832742 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64770674362373530) 1325895365 2147483647).mpr (by norm_num))
theorem CirclePower314856 : (g^(314856:Nat)).val = (899616627,1689415090) := by
  exact circle_power_even 157428 794832742 1325895365 899616627 1689415090 CirclePower157428 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1126239431173244661) 899616627 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2107730097136081660) 1689415090 2147483647).mpr (by norm_num))
theorem CirclePower629712 : (g^(629712:Nat)).val = (1283348536,748908635) := by
  exact circle_power_even 314856 899616627 1689415090 1283348536 748908635 CirclePower314856 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2044813270744850971) 1283348536 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3039651809737402860) 748908635 2147483647).mpr (by norm_num))
theorem CirclePower1259424 : (g^(1259424:Nat)).val = (1182409584,1001254025) := by
  exact circle_power_even 629712 1283348536 748908635 1182409584 1001254025 CirclePower629712 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1086119321275780071) 1182409584 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1922221600650016720) 1001254025 2147483647).mpr (by norm_num))
theorem CirclePower2518848 : (g^(2518848:Nat)).val = (1693169819,1730710828) := by
  exact circle_power_even 1259424 1182409584 1001254025 1693169819 1730710828 CirclePower1259424 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (395582801756352431) 1693169819 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2367784710357151200) 1730710828 2147483647).mpr (by norm_num))
theorem CirclePower5037696 : (g^(5037696:Nat)).val = (847667400,1736278610) := by
  exact circle_power_even 2518848 1693169819 1730710828 847667400 1736278610 CirclePower2518848 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-128535934183952823) 847667400 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5860774678772200264) 1736278610 2147483647).mpr (by norm_num))
theorem CirclePower10075392 : (g^(10075392:Nat)).val = (1406159325,493123897) := by
  exact circle_power_even 5037696 847667400 1736278610 1406159325 493123897 CirclePower5037696 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2296123390520772100) 1406159325 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2943573550028628000) 493123897 2147483647).mpr (by norm_num))
theorem CirclePower20150784 : (g^(20150784:Nat)).val = (1117943559,632931350) := by
  exact circle_power_even 10075392 1406159325 493123897 1117943559 632931350 CirclePower10075392 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1734112869491989016) 1117943559 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1386821532293779050) 632931350 2147483647).mpr (by norm_num))
theorem CirclePower40301568 : (g^(40301568:Nat)).val = (902280779,1872004044) := by
  exact circle_power_even 20150784 1117943559 632931350 902280779 1872004044 CirclePower20150784 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (849195707296763981) 902280779 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1415163052043349300) 1872004044 2147483647).mpr (by norm_num))
theorem CirclePower80603136 : (g^(80603136:Nat)).val = (503490833,1230403144) := by
  exact circle_power_even 40301568 902280779 1872004044 503490833 1230403144 CirclePower40301568 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2690288536599507095) 503490833 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3378146534222940552) 1230403144 2147483647).mpr (by norm_num))
theorem CirclePower147 : (g^(147:Nat)).val = (1871749785,872210914) := by
  exact circle_power_odd 146 1394961978 1918912426 1871749785 872210914 CirclePower146 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2433203640679688642) 1871749785 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1768828284577290746) 872210914 2147483647).mpr (by norm_num))
theorem CirclePower294 : (g^(294:Nat)).val = (1162279362,654843129) := by
  exact circle_power_even 147 1871749785 872210914 1162279362 654843129 CirclePower147 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2742695379146830829) 1162279362 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3265121181508306980) 654843129 2147483647).mpr (by norm_num))
theorem CirclePower588 : (g^(588:Nat)).val = (109266760,756306898) := by
  exact circle_power_even 294 1162279362 654843129 109266760 756306898 CirclePower294 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (922073791732616403) 109266760 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1522221308368407396) 756306898 2147483647).mpr (by norm_num))
theorem CirclePower1176 : (g^(1176:Nat)).val = (1337701156,1198522828) := by
  exact circle_power_even 588 109266760 756306898 1337701156 1198522828 CirclePower588 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-560060899121484804) 1337701156 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165278408620220960) 1198522828 2147483647).mpr (by norm_num))
theorem CirclePower1177 : (g^(1177:Nat)).val = (959677656,1498346244) := by
  exact circle_power_odd 1176 1337701156 1198522828 959677656 1498346244 CirclePower1176 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1519741113363993132) 959677656 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1696220883845813044) 1498346244 2147483647).mpr (by norm_num))
theorem CirclePower2354 : (g^(2354:Nat)).val = (2032065176,188771194) := by
  exact circle_power_even 1177 959677656 1498346244 2032065176 188771194 CirclePower1177 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1324060263483253200) 2032065176 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2875858822636648128) 188771194 2147483647).mpr (by norm_num))
theorem CirclePower2355 : (g^(2355:Nat)).val = (392471302,57585493) := by
  exact circle_power_odd 2354 2032065176 188771194 392471302 57585493 CirclePower2354 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-239364101769696310) 392471302 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2576682668652118236) 57585493 2147483647).mpr (by norm_num))
theorem CirclePower4710 : (g^(4710:Nat)).val = (965622706,1579131566) := by
  exact circle_power_even 2355 392471302 57585493 965622706 1579131566 CirclePower2355 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150717633889522155) 965622706 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45201306828043772) 1579131566 2147483647).mpr (by norm_num))
theorem CirclePower9420 : (g^(9420:Nat)).val = (1250534901,1118292183) := by
  exact circle_power_even 4710 965622706 1579131566 1250534901 1118292183 CirclePower4710 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1561229292394849920) 1250534901 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3049690591781875192) 1118292183 2147483647).mpr (by norm_num))
theorem CirclePower9421 : (g^(9421:Nat)).val = (830483058,973766528) := by
  exact circle_power_odd 9420 1250534901 1118292183 830483058 973766528 CirclePower9420 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1418007707111409807) 830483058 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1585693041778718889) 973766528 2147483647).mpr (by norm_num))
theorem CirclePower18842 : (g^(18842:Nat)).val = (1616672559,1343476507) := by
  exact circle_power_even 9421 830483058 973766528 1616672559 1343476507 CirclePower9421 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-258519141428143420) 1616672559 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1617393207902965248) 1343476507 2147483647).mpr (by norm_num))
theorem CirclePower18843 : (g^(18843:Nat)).val = (2076115649,819436599) := by
  exact circle_power_odd 18842 1616672559 1343476507 2076115649 819436599 CirclePower18842 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1703544091565397143) 2076115649 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2049959921418618071) 819436599 2147483647).mpr (by norm_num))
theorem CirclePower37686 : (g^(37686:Nat)).val = (323983277,1443663032) := by
  exact circle_power_even 18843 2076115649 819436599 323983277 1443663032 CirclePower18843 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3638779848242004400) 323983277 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3402490293094475502) 1443663032 2147483647).mpr (by norm_num))
theorem CirclePower37687 : (g^(37687:Nat)).val = (1401069743,1884163239) := by
  exact circle_power_odd 37686 323983277 1443663032 1401069743 1884163239 CirclePower37686 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1830581792356060782) 1401069743 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410814628577610035) 1884163239 2147483647).mpr (by norm_num))
theorem CirclePower75374 : (g^(75374:Nat)).val = (237390502,1353481531) := by
  exact circle_power_even 37687 1401069743 1884163239 237390502 1353481531 CirclePower37687 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1587074686448885072) 237390502 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5279688210071555154) 1353481531 2147483647).mpr (by norm_num))
theorem CirclePower75375 : (g^(75375:Nat)).val = (21555512,1994872358) := by
  exact circle_power_odd 75374 237390502 1353481531 21555512 1994872358 CirclePower75374 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1716230583045360009) 21555512 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301013965910868208) 1994872358 2147483647).mpr (by norm_num))
theorem CirclePower150750 : (g^(150750:Nat)).val = (1744081624,1674178435) := by
  exact circle_power_even 75375 21555512 1994872358 1744081624 1674178435 CirclePower75375 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3979051084614898020) 1744081624 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86000990102674592) 1674178435 2147483647).mpr (by norm_num))
theorem CirclePower301500 : (g^(301500:Nat)).val = (1221659592,1472458078) := by
  exact circle_power_even 150750 1744081624 1674178435 1221659592 1472458078 CirclePower150750 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238947278955428151) 1221659592 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5839807687561156880) 1472458078 2147483647).mpr (by norm_num))
theorem CirclePower301501 : (g^(301501:Nat)).val = (1988724901,1733933668) := by
  exact circle_power_odd 301500 1221659592 1472458078 1988724901 1733933668 CirclePower301500 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1867094249332537010) 1988724901 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1549078809282272372) 1733933668 2147483647).mpr (by norm_num))
theorem CirclePower603002 : (g^(603002:Nat)).val = (648004641,2116554061) := by
  exact circle_power_even 301501 1988724901 1733933668 648004641 2116554061 CirclePower301501 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (948500766833525577) 648004641 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6896634124467733736) 2116554061 2147483647).mpr (by norm_num))
theorem CirclePower1206004 : (g^(1206004:Nat)).val = (500195389,142216157) := by
  exact circle_power_even 603002 648004641 2116554061 500195389 142216157 CirclePower603002 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4059891078378052840) 500195389 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2743073708910794202) 142216157 2147483647).mpr (by norm_num))
theorem CirclePower2412008 : (g^(2412008:Nat)).val = (1082071738,1881296407) := by
  exact circle_power_even 1206004 500195389 142216157 1082071738 1881296407 CirclePower1206004 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229969991865012672) 1082071738 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (142271731945400146) 1881296407 2147483647).mpr (by norm_num))
theorem CirclePower4824016 : (g^(4824016:Nat)).val = (1336660009,1435051626) := by
  exact circle_power_even 2412008 1082071738 1881296407 1336660009 1435051626 CirclePower2412008 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2368396924812769005) 1336660009 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4071395345631290732) 1435051626 2147483647).mpr (by norm_num))
theorem CirclePower9648032 : (g^(9648032:Nat)).val = (2134852677,1819376134) := by
  exact circle_power_even 4824016 1336660009 1435051626 2134852677 1819376134 CirclePower4824016 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-272713189625363795) 2134852677 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3836352238649249268) 1819376134 2147483647).mpr (by norm_num))
theorem CirclePower19296064 : (g^(19296064:Nat)).val = (1096075951,412047555) := by
  exact circle_power_even 9648032 2134852677 1819376134 1096075951 412047555 CirclePower9648032 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1247466435525280373) 1096075951 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7768200020279621436) 412047555 2147483647).mpr (by norm_num))
theorem CirclePower38592128 : (g^(38592128:Nat)).val = (1162998603,723072684) := by
  exact circle_power_even 19296064 1096075951 412047555 1162998603 723072684 CirclePower19296064 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1031599302779076376) 1162998603 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (903270831407699610) 723072684 2147483647).mpr (by norm_num))
theorem CirclePower77184256 : (g^(77184256:Nat)).val = (1617956218,504819577) := by
  exact circle_power_even 38592128 1162998603 723072684 1617956218 504819577 CirclePower38592128 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (829731644232987753) 1617956218 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1681865042718920904) 504819577 2147483647).mpr (by norm_num))
theorem CirclePower154368512 : (g^(154368512:Nat)).val = (675031269,2036702978) := by
  exact circle_power_even 77184256 1617956218 504819577 675031269 2036702978 CirclePower77184256 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2362939518042404595) 675031269 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1633551947150559572) 2036702978 2147483647).mpr (by norm_num))
theorem CirclePower308737024 : (g^(308737024:Nat)).val = (487335260,1723906508) := by
  exact circle_power_even 154368512 675031269 2036702978 487335260 1723906508 CirclePower154368512 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3692491806466318123) 487335260 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2749676391630838164) 1723906508 2147483647).mpr (by norm_num))
theorem CirclePower617474048 : (g^(617474048:Nat)).val = (1230403144,1643992814) := by
  exact circle_power_even 308737024 487335260 1723906508 1230403144 1643992814 CirclePower308737024 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2734357992685486464) 1230403144 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1680240852583744160) 1643992814 2147483647).mpr (by norm_num))
theorem CirclePower161206272 : (g^(161206272:Nat)).val = (770270429,1093294449) := by
  exact circle_power_even 80603136 503490833 1230403144 770270429 1093294449 CirclePower80603136 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1260388877850050847) 770270429 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1238993407796757904) 1093294449 2147483647).mpr (by norm_num))
theorem SecondGeometry16X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨252304,by omega⟩ = (503490833 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(80603136:Int)) = _
  exact circle_nat_coordinate 80603136 _ _ CirclePower80603136
#print axioms SecondGeometry16X0
theorem SecondGeometry16X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨252306,by omega⟩ = (1230403144 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(617474048:Int)) = _
  exact circle_nat_coordinate 617474048 _ _ CirclePower617474048
#print axioms SecondGeometry16X1
theorem SecondGeometry16X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨126152,by omega⟩ = (770270429 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(161206272:Int)) = _
  exact circle_nat_coordinate 161206272 _ _ CirclePower161206272
#print axioms SecondGeometry16X2
end AspisRefine.PinnedArithmetic
