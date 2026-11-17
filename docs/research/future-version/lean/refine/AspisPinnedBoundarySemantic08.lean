import AspisPinnedArithmeticSemantic08
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic08Add27 : (word 1038344182 1772039540 1194508725 2011848163 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 1038344182 1772039540 1194508725 2011848163 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic08Add26 : (word 1657453346 1757239933 2114977654 1850681618 0 0 0 0) + (word 1038344182 1772039540 1194508725 2011848163 0 0 0 0) = (word 548313881 1381795826 1162002732 1715046134 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2695797528) 548313881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3529279473) 1381795826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3309486379) 1162002732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3862529781) 1715046134 2147483647).mpr (by norm_num)
theorem Semantic08Add25 : (word 840763166 1953759860 692989517 1009369968 0 0 0 0) + (word 548313881 1381795826 1162002732 1715046134 0 0 0 0) = (word 1389077047 1188072039 1854992249 576932455 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3335555686) 1188072039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2724416102) 576932455 2147483647).mpr (by norm_num)
theorem Semantic08Add24 : (word 384746908 503430127 798651751 284500640 0 0 0 0) + (word 1389077047 1188072039 1854992249 576932455 0 0 0 0) = (word 1773823955 1691502166 506160353 861433095 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2653644000) 506160353 2147483647).mpr (by norm_num)
theorem Semantic08Add23 : (word 2073857376 875328952 1523836404 872259429 0 0 0 0) + (word 1773823955 1691502166 506160353 861433095 0 0 0 0) = (word 1700197684 419347471 2029996757 1733692524 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3847681331) 1700197684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2566831118) 419347471 2147483647).mpr (by norm_num)
theorem Semantic08Add22 : (word 1996069350 1823071307 140318395 367979135 0 0 0 0) + (word 1700197684 419347471 2029996757 1733692524 0 0 0 0) = (word 1548783387 94935131 22831505 2101671659 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3696267034) 1548783387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2242418778) 94935131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2170315152) 22831505 2147483647).mpr (by norm_num)
theorem Semantic08Add21 : (word 800880906 1821144691 1476396772 37387561 0 0 0 0) + (word 1548783387 94935131 22831505 2101671659 0 0 0 0) = (word 202180646 1916079822 1499228277 2139059220 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2349664293) 202180646 2147483647).mpr (by norm_num)
theorem Semantic08Add20 : (word 22535091 1120276969 691879677 1733381353 0 0 0 0) + (word 202180646 1916079822 1499228277 2139059220 0 0 0 0) = (word 224715737 888873144 43624307 1724956926 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3036356791) 888873144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2191107954) 43624307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3872440573) 1724956926 2147483647).mpr (by norm_num)
theorem Semantic08Add19 : (word 191876073 800956473 668840595 1492293988 0 0 0 0) + (word 224715737 888873144 43624307 1724956926 0 0 0 0) = (word 416591810 1689829617 712464902 1069767267 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3217250914) 1069767267 2147483647).mpr (by norm_num)
theorem Semantic08Add18 : (word 692478663 1959114518 917365007 2051301737 0 0 0 0) + (word 416591810 1689829617 712464902 1069767267 0 0 0 0) = (word 1109070473 1501460488 1629829909 973585357 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3648944135) 1501460488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3121069004) 973585357 2147483647).mpr (by norm_num)
theorem Semantic08Add17 : (word 650010805 1891570783 729513524 589085214 0 0 0 0) + (word 1109070473 1501460488 1629829909 973585357 0 0 0 0) = (word 1759081278 1245547624 211859786 1562670571 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3393031271) 1245547624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2359343433) 211859786 2147483647).mpr (by norm_num)
theorem Semantic08Add16 : (word 2014389998 993665471 1029975205 1552372455 0 0 0 0) + (word 1759081278 1245547624 211859786 1562670571 0 0 0 0) = (word 1625987629 91729448 1241834991 967559379 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3773471276) 1625987629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2239213095) 91729448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3115043026) 967559379 2147483647).mpr (by norm_num)
theorem Semantic08Add15 : (word 908816898 1296951679 1595709544 1299810956 0 0 0 0) + (word 1625987629 91729448 1241834991 967559379 0 0 0 0) = (word 387320880 1388681127 690060888 119886688 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2534804527) 387320880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2837544535) 690060888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2267370335) 119886688 2147483647).mpr (by norm_num)
theorem Semantic08Add14 : (word 1536546151 1717682796 968422263 960742763 0 0 0 0) + (word 387320880 1388681127 690060888 119886688 0 0 0 0) = (word 1923867031 958880276 1658483151 1080629451 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3106363923) 958880276 2147483647).mpr (by norm_num)
theorem Semantic08Add13 : (word 963354426 1750249497 719182030 1968069581 0 0 0 0) + (word 1923867031 958880276 1658483151 1080629451 0 0 0 0) = (word 739737810 561646126 230181534 901215385 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2887221457) 739737810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2709129773) 561646126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2377665181) 230181534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3048699032) 901215385 2147483647).mpr (by norm_num)
theorem Semantic08Add12 : (word 1730706127 1258362912 174236668 2058405559 0 0 0 0) + (word 739737810 561646126 230181534 901215385 0 0 0 0) = (word 322960290 1820009038 404418202 812137297 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2470443937) 322960290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2959620944) 812137297 2147483647).mpr (by norm_num)
theorem Semantic08Add11 : (word 1527048313 48564196 1353245781 195990926 0 0 0 0) + (word 322960290 1820009038 404418202 812137297 0 0 0 0) = (word 1850008603 1868573234 1757663983 1008128223 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic08Add10 : (word 189978100 1438193578 1500437091 253824650 0 0 0 0) + (word 1850008603 1868573234 1757663983 1008128223 0 0 0 0) = (word 2039986703 1159283165 1110617427 1261952873 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3306766812) 1159283165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3258101074) 1110617427 2147483647).mpr (by norm_num)
theorem Semantic08Add09 : (word 1628937757 1962844372 1393981810 90114938 0 0 0 0) + (word 2039986703 1159283165 1110617427 1261952873 0 0 0 0) = (word 1521440813 974643890 357115590 1352067811 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3668924460) 1521440813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3122127537) 974643890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2504599237) 357115590 2147483647).mpr (by norm_num)
theorem Semantic08Add08 : (word 1582406777 1447690324 676115962 738034023 0 0 0 0) + (word 1521440813 974643890 357115590 1352067811 0 0 0 0) = (word 956363943 274850567 1033231552 2090101834 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3103847590) 956363943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2422334214) 274850567 2147483647).mpr (by norm_num)
theorem Semantic08Add07 : (word 508459394 856152689 1898307690 1451835266 0 0 0 0) + (word 956363943 274850567 1033231552 2090101834 0 0 0 0) = (word 1464823337 1131003256 784055595 1394453453 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2931539242) 784055595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3541937100) 1394453453 2147483647).mpr (by norm_num)
theorem Semantic08Add06 : (word 2011527774 339500996 1092066210 714420035 0 0 0 0) + (word 1464823337 1131003256 784055595 1394453453 0 0 0 0) = (word 1328867464 1470504252 1876121805 2108873488 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3476351111) 1328867464 2147483647).mpr (by norm_num)
theorem Semantic08Add05 : (word 502967852 738879729 226067666 1958563859 0 0 0 0) + (word 1328867464 1470504252 1876121805 2108873488 0 0 0 0) = (word 1831835316 61900334 2102189471 1919953700 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2209383981) 61900334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4067437347) 1919953700 2147483647).mpr (by norm_num)
theorem Semantic08Add04 : (word 622698573 1743792875 1783389313 1343445944 0 0 0 0) + (word 1831835316 61900334 2102189471 1919953700 0 0 0 0) = (word 307050242 1805693209 1738095137 1115915997 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2454533889) 307050242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3885578784) 1738095137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3263399644) 1115915997 2147483647).mpr (by norm_num)
theorem Semantic08Add03 : (word 347885038 1508258711 1119841231 1448165352 0 0 0 0) + (word 307050242 1805693209 1738095137 1115915997 0 0 0 0) = (word 654935280 1166468273 710452721 416597702 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3313951920) 1166468273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2857936368) 710452721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2564081349) 416597702 2147483647).mpr (by norm_num)
theorem Semantic08Add02 : (word 81984658 1233783880 1887516097 1843328433 0 0 0 0) + (word 654935280 1166468273 710452721 416597702 0 0 0 0) = (word 736919938 252768506 450485171 112442488 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2400252153) 252768506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2597968818) 450485171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2259926135) 112442488 2147483647).mpr (by norm_num)
theorem Semantic08Add01 : (word 376078832 905070419 1302048125 1104947605 0 0 0 0) + (word 736919938 252768506 450485171 112442488 0 0 0 0) = (word 1112998770 1157838925 1752533296 1217390093 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic08Add00 : (word 281065939 1038226458 155000581 347419691 0 0 0 0) + (word 1112998770 1157838925 1752533296 1217390093 0 0 0 0) = (word 1394064709 48581736 1907533877 1564809784 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2196065383) 48581736 2147483647).mpr (by norm_num)
theorem Semantic08BoundaryCell : (word 281065939 1038226458 155000581 347419691 0 0 0 0) + (word 1394064709 48581736 1907533877 1564809784 0 0 0 0) = (word 1675130648 1086808194 2062534458 1912229475 0 0 0 0) := by
  ext <;> norm_num [word]
attribute [local irreducible] word
theorem Semantic08Sum28 : Semantic08Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic08Tail28,List.sum_nil,word]; rfl
theorem Semantic08Sum27 : Semantic08Tail27.sum = (word 1038344182 1772039540 1194508725 2011848163 0 0 0 0) := by
  rw [Semantic08Tail27]
  exact sum_step _ _ _ _ Semantic08Sum28 Semantic08Add27
theorem Semantic08Sum26 : Semantic08Tail26.sum = (word 548313881 1381795826 1162002732 1715046134 0 0 0 0) := by
  rw [Semantic08Tail26]
  exact sum_step _ _ _ _ Semantic08Sum27 Semantic08Add26
theorem Semantic08Sum25 : Semantic08Tail25.sum = (word 1389077047 1188072039 1854992249 576932455 0 0 0 0) := by
  rw [Semantic08Tail25]
  exact sum_step _ _ _ _ Semantic08Sum26 Semantic08Add25
theorem Semantic08Sum24 : Semantic08Tail24.sum = (word 1773823955 1691502166 506160353 861433095 0 0 0 0) := by
  rw [Semantic08Tail24]
  exact sum_step _ _ _ _ Semantic08Sum25 Semantic08Add24
theorem Semantic08Sum23 : Semantic08Tail23.sum = (word 1700197684 419347471 2029996757 1733692524 0 0 0 0) := by
  rw [Semantic08Tail23]
  exact sum_step _ _ _ _ Semantic08Sum24 Semantic08Add23
theorem Semantic08Sum22 : Semantic08Tail22.sum = (word 1548783387 94935131 22831505 2101671659 0 0 0 0) := by
  rw [Semantic08Tail22]
  exact sum_step _ _ _ _ Semantic08Sum23 Semantic08Add22
theorem Semantic08Sum21 : Semantic08Tail21.sum = (word 202180646 1916079822 1499228277 2139059220 0 0 0 0) := by
  rw [Semantic08Tail21]
  exact sum_step _ _ _ _ Semantic08Sum22 Semantic08Add21
theorem Semantic08Sum20 : Semantic08Tail20.sum = (word 224715737 888873144 43624307 1724956926 0 0 0 0) := by
  rw [Semantic08Tail20]
  exact sum_step _ _ _ _ Semantic08Sum21 Semantic08Add20
theorem Semantic08Sum19 : Semantic08Tail19.sum = (word 416591810 1689829617 712464902 1069767267 0 0 0 0) := by
  rw [Semantic08Tail19]
  exact sum_step _ _ _ _ Semantic08Sum20 Semantic08Add19
theorem Semantic08Sum18 : Semantic08Tail18.sum = (word 1109070473 1501460488 1629829909 973585357 0 0 0 0) := by
  rw [Semantic08Tail18]
  exact sum_step _ _ _ _ Semantic08Sum19 Semantic08Add18
theorem Semantic08Sum17 : Semantic08Tail17.sum = (word 1759081278 1245547624 211859786 1562670571 0 0 0 0) := by
  rw [Semantic08Tail17]
  exact sum_step _ _ _ _ Semantic08Sum18 Semantic08Add17
theorem Semantic08Sum16 : Semantic08Tail16.sum = (word 1625987629 91729448 1241834991 967559379 0 0 0 0) := by
  rw [Semantic08Tail16]
  exact sum_step _ _ _ _ Semantic08Sum17 Semantic08Add16
theorem Semantic08Sum15 : Semantic08Tail15.sum = (word 387320880 1388681127 690060888 119886688 0 0 0 0) := by
  rw [Semantic08Tail15]
  exact sum_step _ _ _ _ Semantic08Sum16 Semantic08Add15
theorem Semantic08Sum14 : Semantic08Tail14.sum = (word 1923867031 958880276 1658483151 1080629451 0 0 0 0) := by
  rw [Semantic08Tail14]
  exact sum_step _ _ _ _ Semantic08Sum15 Semantic08Add14
theorem Semantic08Sum13 : Semantic08Tail13.sum = (word 739737810 561646126 230181534 901215385 0 0 0 0) := by
  rw [Semantic08Tail13]
  exact sum_step _ _ _ _ Semantic08Sum14 Semantic08Add13
theorem Semantic08Sum12 : Semantic08Tail12.sum = (word 322960290 1820009038 404418202 812137297 0 0 0 0) := by
  rw [Semantic08Tail12]
  exact sum_step _ _ _ _ Semantic08Sum13 Semantic08Add12
theorem Semantic08Sum11 : Semantic08Tail11.sum = (word 1850008603 1868573234 1757663983 1008128223 0 0 0 0) := by
  rw [Semantic08Tail11]
  exact sum_step _ _ _ _ Semantic08Sum12 Semantic08Add11
theorem Semantic08Sum10 : Semantic08Tail10.sum = (word 2039986703 1159283165 1110617427 1261952873 0 0 0 0) := by
  rw [Semantic08Tail10]
  exact sum_step _ _ _ _ Semantic08Sum11 Semantic08Add10
theorem Semantic08Sum9 : Semantic08Tail9.sum = (word 1521440813 974643890 357115590 1352067811 0 0 0 0) := by
  rw [Semantic08Tail9]
  exact sum_step _ _ _ _ Semantic08Sum10 Semantic08Add09
theorem Semantic08Sum8 : Semantic08Tail8.sum = (word 956363943 274850567 1033231552 2090101834 0 0 0 0) := by
  rw [Semantic08Tail8]
  exact sum_step _ _ _ _ Semantic08Sum9 Semantic08Add08
theorem Semantic08Sum7 : Semantic08Tail7.sum = (word 1464823337 1131003256 784055595 1394453453 0 0 0 0) := by
  rw [Semantic08Tail7]
  exact sum_step _ _ _ _ Semantic08Sum8 Semantic08Add07
theorem Semantic08Sum6 : Semantic08Tail6.sum = (word 1328867464 1470504252 1876121805 2108873488 0 0 0 0) := by
  rw [Semantic08Tail6]
  exact sum_step _ _ _ _ Semantic08Sum7 Semantic08Add06
theorem Semantic08Sum5 : Semantic08Tail5.sum = (word 1831835316 61900334 2102189471 1919953700 0 0 0 0) := by
  rw [Semantic08Tail5]
  exact sum_step _ _ _ _ Semantic08Sum6 Semantic08Add05
theorem Semantic08Sum4 : Semantic08Tail4.sum = (word 307050242 1805693209 1738095137 1115915997 0 0 0 0) := by
  rw [Semantic08Tail4]
  exact sum_step _ _ _ _ Semantic08Sum5 Semantic08Add04
theorem Semantic08Sum3 : Semantic08Tail3.sum = (word 654935280 1166468273 710452721 416597702 0 0 0 0) := by
  rw [Semantic08Tail3]
  exact sum_step _ _ _ _ Semantic08Sum4 Semantic08Add03
theorem Semantic08Sum2 : Semantic08Tail2.sum = (word 736919938 252768506 450485171 112442488 0 0 0 0) := by
  rw [Semantic08Tail2]
  exact sum_step _ _ _ _ Semantic08Sum3 Semantic08Add02
theorem Semantic08Sum1 : Semantic08Tail1.sum = (word 1112998770 1157838925 1752533296 1217390093 0 0 0 0) := by
  rw [Semantic08Tail1]
  exact sum_step _ _ _ _ Semantic08Sum2 Semantic08Add01
theorem Semantic08Sum0 : Semantic08Tail0.sum = (word 1394064709 48581736 1907533877 1564809784 0 0 0 0) := by
  rw [Semantic08Tail0]
  exact sum_step _ _ _ _ Semantic08Sum1 Semantic08Add00
theorem Semantic08Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic08Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic08Coefficients).eval 1 = (word 1675130648 1086808194 2062534458 1912229475 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic08Spine,Semantic08Sum0]
  exact Semantic08BoundaryCell
#print axioms Semantic08Boundary
end AspisRefine.PinnedArithmetic
