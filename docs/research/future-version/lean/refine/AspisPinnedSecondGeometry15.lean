import AspisPinnedSecondGeometry14
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower163 : (g^(163:Nat)).val = (1027654423,1354925944) := by
  exact circle_power_odd 162 154394112 954850232 1027654423 1354925944 CirclePower162 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1210761383061504712) 1027654423 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195773561327286640) 1354925944 2147483647).mpr (by norm_num))
theorem CirclePower326 : (g^(326:Nat)).val = (1727516045,379603300) := by
  exact circle_power_even 163 1027654423 1354925944 1727516045 379603300 CirclePower163 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-779750700612828207) 1727516045 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2784791278378100624) 379603300 2147483647).mpr (by norm_num))
theorem CirclePower327 : (g^(327:Nat)).val = (1737134773,1303677580) := by
  exact circle_power_odd 326 1727516045 379603300 1737134773 1303677580 CirclePower326 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-481341468994783810) 1737134773 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2190510770241406635) 1303677580 2147483647).mpr (by norm_num))
theorem CirclePower654 : (g^(654:Nat)).val = (1911626802,1408919644) := by
  exact circle_power_even 327 1737134773 1303677580 1911626802 1408919644 CirclePower327 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1318061986971105129) 1911626802 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4529327313996978680) 1408919644 2147483647).mpr (by norm_num))
theorem CirclePower655 : (g^(655:Nat)).val = (1313681983,1972142913) := by
  exact circle_power_odd 654 1911626802 1408919644 1313681983 1972142913 CirclePower654 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1786526762425697408) 1313681983 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2423965388917519334) 1972142913 2147483647).mpr (by norm_num))
theorem CirclePower1310 : (g^(1310:Nat)).val = (793894552,1599670093) := by
  exact circle_power_even 655 1313681983 1972142913 793894552 1599670093 CirclePower655 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2163587316837313280) 793894552 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5181537225418472958) 1599670093 2147483647).mpr (by norm_num))
theorem CirclePower2620 : (g^(2620:Nat)).val = (2121571368,1302040857) := by
  exact circle_power_even 1310 793894552 1599670093 2121571368 1302040857 CirclePower1310 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1928675846743347945) 2121571368 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2539938743660066672) 1302040857 2147483647).mpr (by norm_num))
theorem CirclePower2621 : (g^(2621:Nat)).val = (1778869350,1795924493) := by
  exact circle_power_odd 2620 2121571368 1302040857 1778869350 1795924493 CirclePower2620 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1651003196461909575) 1778869350 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2690177580566365578) 1795924493 2147483647).mpr (by norm_num))
theorem CirclePower5242 : (g^(5242:Nat)).val = (1771056820,904719349) := by
  exact circle_power_even 2621 1778869350 1795924493 1771056820 904719349 CirclePower2621 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-60968620187884549) 1771056820 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6389430071023979100) 904719349 2147483647).mpr (by norm_num))
theorem CirclePower10484 : (g^(10484:Nat)).val = (606649137,1082788883) := by
  exact circle_power_even 5242 1771056820 904719349 606649137 1082788883 CirclePower5242 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2318125159213528599) 606649137 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3204618746464820360) 1082788883 2147483647).mpr (by norm_num))
theorem CirclePower10485 : (g^(10485:Nat)).val = (2063034690,32316781) := by
  exact circle_power_odd 10484 606649137 1082788883 2063034690 32316781 CirclePower10484 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1372989104243665435) 2063034690 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (769238280294324517) 32316781 2147483647).mpr (by norm_num))
theorem CirclePower20970 : (g^(20970:Nat)).val = (1300850629,812648596) := by
  exact circle_power_even 10485 2063034690 32316781 1300850629 812648596 CirclePower10485 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4255067757809194139) 1300850629 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (133341280544265780) 812648596 2147483647).mpr (by norm_num))
theorem CirclePower41940 : (g^(41940:Nat)).val = (1472463844,610997366) := by
  exact circle_power_even 20970 1300850629 812648596 1472463844 610997366 CirclePower20970 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1031814618388924425) 1472463844 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2114268874525133768) 610997366 2147483647).mpr (by norm_num))
theorem CirclePower41941 : (g^(41941:Nat)).val = (1283723943,850942398) := by
  exact circle_power_odd 41940 1472463844 610997366 1283723943 850942398 CirclePower41940 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-774751880964930530) 1283723943 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1867101564354022344) 850942398 2147483647).mpr (by norm_num))
theorem CirclePower83882 : (g^(83882:Nat)).val = (648187579,834102135) := by
  exact circle_power_even 41941 1283723943 850942398 648187579 834102135 CirclePower41941 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (923844197117476845) 648187579 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2184750260852870628) 834102135 2147483647).mpr (by norm_num))
theorem CirclePower167764 : (g^(167764:Nat)).val = (131243923,1759673852) := by
  exact circle_power_even 83882 648187579 834102135 131243923 1759673852 CirclePower83882 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-275579234041676984) 131243923 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1081309287048762330) 1759673852 2147483647).mpr (by norm_num))
theorem CirclePower167765 : (g^(167765:Nat)).val = (2006526468,1640459028) := by
  exact circle_power_odd 167764 131243923 1759673852 2006526468 1640459028 CirclePower167764 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2231287248697464350) 2006526468 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166418849580249333) 1640459028 2147483647).mpr (by norm_num))
theorem CirclePower335530 : (g^(335530:Nat)).val = (1322885868,1241429159) := by
  exact circle_power_even 167765 2006526468 1640459028 1322885868 1241429159 CirclePower167765 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1335042644237850240) 1322885868 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6583248918703106208) 1241429159 2147483647).mpr (by norm_num))
theorem CirclePower671060 : (g^(671060:Nat)).val = (951350357,747142158) := by
  exact circle_power_even 335530 1322885868 1241429159 951350357 747142158 CirclePower335530 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (208880662938666143) 951350357 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3284538181128450024) 747142158 2147483647).mpr (by norm_num))
theorem CirclePower1342120 : (g^(1342120:Nat)).val = (721948885,2117340839) := by
  exact circle_power_even 671060 951350357 747142158 721948885 2117340839 CirclePower671060 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (346846097503130485) 721948885 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1421587917486100812) 2117340839 2147483647).mpr (by norm_num))
theorem CirclePower2684240 : (g^(2684240:Nat)).val = (1439005203,1572873073) := by
  exact circle_power_even 1342120 721948885 2117340839 1439005203 1572873073 CirclePower1342120 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3961922035944480696) 1439005203 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3057223715762029030) 1572873073 2147483647).mpr (by norm_num))
theorem CirclePower5368480 : (g^(5368480:Nat)).val = (1708861544,534473752) := by
  exact circle_power_even 2684240 1439005203 1572873073 1708861544 534473752 CirclePower2684240 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-403193729507392120) 1708861544 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4526745071411197638) 534473752 2147483647).mpr (by norm_num))
theorem CirclePower10736960 : (g^(10736960:Nat)).val = (314309249,131248393) := by
  exact circle_power_even 5368480 1708861544 534473752 314309249 131248393 CirclePower5368480 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2634545584985106432) 314309249 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1826683282140386176) 131248393 2147483647).mpr (by norm_num))
theorem CirclePower21473920 : (g^(21473920:Nat)).val = (682118921,1301035800) := by
  exact circle_power_even 10736960 314309249 131248393 682118921 1301035800 CirclePower10736960 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81564163341861552) 682118921 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82505167672573714) 1301035800 2147483647).mpr (by norm_num))
theorem CirclePower42947840 : (g^(42947840:Nat)).val = (1648441867,1092127870) := by
  exact circle_power_even 21473920 682118921 1301035800 1648441867 1092127870 CirclePower21473920 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1227407930495435759) 1648441867 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1774922272156743600) 1092127870 2147483647).mpr (by norm_num))
theorem CirclePower85895680 : (g^(85895680:Nat)).val = (2086010157,1806768621) := by
  exact circle_power_even 42947840 1648441867 1092127870 2086010157 1806768621 CirclePower42947840 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1524617304447708789) 2086010157 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3600618610051066580) 1806768621 2147483647).mpr (by norm_num))
theorem CirclePower171791360 : (g^(171791360:Nat)).val = (1444256873,169566921) := by
  exact circle_power_even 85895680 2086010157 1806768621 1444256873 169566921 CirclePower85895680 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1087025525276923008) 1444256873 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7537875389509766994) 169566921 2147483647).mpr (by norm_num))
theorem CirclePower343582720 : (g^(343582720:Nat)).val = (492724680,2037266255) := by
  exact circle_power_even 171791360 1444256873 169566921 492724680 2037266255 CirclePower171791360 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2057124974510317888) 492724680 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (489796382175396066) 2037266255 2147483647).mpr (by norm_num))
theorem CirclePower52 : (g^(52:Nat)).val = (601334839,2077241415) := by
  exact circle_power_even 26 1680257403 1306646628 601334839 2077241415 CirclePower26 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1115939529872534025) 601334839 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4391005339603974168) 2077241415 2147483647).mpr (by norm_num))
theorem CirclePower104 : (g^(104:Nat)).val = (595835346,937999867) := by
  exact circle_power_even 52 601334839 2077241415 595835346 937999867 CirclePower52 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3953328307596046304) 595835346 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2498235263706314370) 937999867 2147483647).mpr (by norm_num))
theorem CirclePower208 : (g^(208:Nat)).val = (1397719779,1280626794) := by
  exact circle_power_even 104 595835346 937999867 1397719779 1280626794 CirclePower104 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-524823990949077973) 1397719779 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1117786950603797964) 1280626794 2147483647).mpr (by norm_num))
theorem CirclePower209 : (g^(209:Nat)).val = (1797275270,153051719) := by
  exact circle_power_odd 208 1397719779 1280626794 1797275270 153051719 CirclePower208 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1623849912847145904) 1797275270 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1772325207574200705) 153051719 2147483647).mpr (by norm_num))
theorem CirclePower418 : (g^(418:Nat)).val = (484064663,997873469) := by
  exact circle_power_even 209 1797275270 153051719 484064663 997873469 CirclePower209 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3206773567464717939) 484064663 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (550152139179378260) 997873469 2147483647).mpr (by norm_num))
theorem CirclePower419 : (g^(419:Nat)).val = (848499905,1850949985) := by
  exact circle_power_odd 418 484064663 997873469 848499905 1850949985 CirclePower418 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1265315355581894661) 848499905 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (613799717776257587) 1850949985 2147483647).mpr (by norm_num))
theorem CirclePower838 : (g^(838:Nat)).val = (513840498,743723607) := by
  exact circle_power_even 419 848499905 1850949985 513840498 743723607 CirclePower419 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2706063758186491200) 513840498 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3141061772864502850) 743723607 2147483647).mpr (by norm_num))
theorem CirclePower839 : (g^(839:Nat)).val = (295375198,1721081793) := by
  exact circle_power_odd 838 513840498 743723607 295375198 1721081793 CirclePower838 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-943050325692524565) 295375198 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (651555828087655068) 1721081793 2147483647).mpr (by norm_num))
theorem CirclePower1678 : (g^(1678:Nat)).val = (249239033,1728528480) := by
  exact circle_power_even 839 295375198 1721081793 249239033 1728528480 CirclePower839 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2874876030602555645) 249239033 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1016729750763140028) 1728528480 2147483647).mpr (by norm_num))
theorem CirclePower1679 : (g^(1679:Nat)).val = (1160550210,1075894865) := by
  exact circle_power_odd 1678 249239033 1728528480 1160550210 1075894865 CirclePower1678 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2191794548533740974) 1160550210 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316038044054144119) 1075894865 2147483647).mpr (by norm_num))
theorem CirclePower3358 : (g^(3358:Nat)).val = (585244479,1302608201) := by
  exact circle_power_even 1679 1160550210 1075894865 585244479 1302608201 CirclePower1679 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (189327029397675875) 585244479 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2497260023027343300) 1302608201 2147483647).mpr (by norm_num))
theorem CirclePower6716 : (g^(6716:Nat)).val = (1763443488,803827759) := by
  exact circle_power_even 3358 585244479 1302608201 1763443488 803827759 CirclePower3358 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1354277025112474960) 1763443488 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1524688515870744558) 803827759 2147483647).mpr (by norm_num))
theorem CirclePower6717 : (g^(6717:Nat)).val = (445047768,764086726) := by
  exact circle_power_odd 6716 1763443488 803827759 445047768 764086726 CirclePower6716 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1019263098540707681) 445047768 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2236067193584014142) 764086726 2147483647).mpr (by norm_num))
theorem CirclePower13434 : (g^(13434:Nat)).val = (1825587691,1948130135) := by
  exact circle_power_even 6717 445047768 764086726 1825587691 1948130135 CirclePower6717 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-385761009047617252) 1825587691 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (680110183929455136) 1948130135 2147483647).mpr (by norm_num))
theorem CirclePower26868 : (g^(26868:Nat)).val = (649322392,334825296) := by
  exact circle_power_even 13434 1825587691 1948130135 649322392 334825296 CirclePower13434 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-462440605364406744) 649322392 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7112964789844336570) 334825296 2147483647).mpr (by norm_num))
theorem CirclePower26869 : (g^(26869:Nat)).val = (2080621806,1999151532) := by
  exact circle_power_odd 26868 649322392 334825296 2080621806 1999151532 CirclePower26868 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-424562432668829824) 2080621806 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (823348470664291208) 1999151532 2147483647).mpr (by norm_num))
theorem CirclePower53738 : (g^(53738:Nat)).val = (2054239707,403290526) := by
  exact circle_power_even 26869 2080621806 1999151532 2054239707 403290526 CirclePower26869 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332380251704754612) 2054239707 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8318956541955013584) 403290526 2147483647).mpr (by norm_num))
theorem CirclePower107476 : (g^(107476:Nat)).val = (261437512,1257770895) := by
  exact circle_power_even 53738 2054239707 403290526 261437512 1257770895 CirclePower53738 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4057257525454089173) 261437512 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1656910823932231764) 1257770895 2147483647).mpr (by norm_num))
theorem CirclePower107477 : (g^(107477:Nat)).val = (1587806118,2120763898) := by
  exact circle_power_odd 107476 261437512 1257770895 1587806118 2120763898 CirclePower107476 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1594868364962416561) 1587806118 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (331505858707246166) 2120763898 2147483647).mpr (by norm_num))
theorem CirclePower214954 : (g^(214954:Nat)).val = (1968415357,971576172) := by
  exact circle_power_even 107477 1587806118 2120763898 1968415357 971576172 CirclePower107477 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1976511242701924480) 1968415357 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6734723784155855928) 971576172 2147483647).mpr (by norm_num))
theorem CirclePower429908 : (g^(429908:Nat)).val = (1668749686,1147366470) := by
  exact circle_power_even 214954 1968415357 971576172 1668749686 1147366470 CirclePower214954 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2930698759675263865) 1668749686 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3824930914920146808) 1147366470 2147483647).mpr (by norm_num))
theorem CirclePower429909 : (g^(429909:Nat)).val = (968433467,1842926203) := by
  exact circle_power_odd 429908 1668749686 1147366470 968433467 1842926203 CirclePower429908 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1454874245936275438) 968433467 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2115994333770270518) 1842926203 2147483647).mpr (by norm_num))
theorem CirclePower859818 : (g^(859818:Nat)).val = (238716491,63153795) := by
  exact circle_power_even 429909 968433467 1842926203 238716491 63153795 CirclePower429909 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2458513609698357120) 238716491 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3569502824392871602) 63153795 2147483647).mpr (by norm_num))
theorem CirclePower1719636 : (g^(1719636:Nat)).val = (738657334,1327952483) := by
  exact circle_power_even 859818 238716491 63153795 738657334 1327952483 CirclePower859818 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (52997161252451056) 738657334 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (30151704671466690) 1327952483 2147483647).mpr (by norm_num))
theorem CirclePower3439272 : (g^(3439272:Nat)).val = (877993302,467586528) := by
  exact circle_power_even 1719636 738657334 1327952483 877993302 467586528 CirclePower1719636 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1217843140033877733) 877993302 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1961803681542920644) 467586528 2147483647).mpr (by norm_num))
theorem CirclePower6878544 : (g^(6878544:Nat)).val = (129757861,31533686) := by
  exact circle_power_even 3439272 877993302 467586528 129757861 31533686 CirclePower3439272 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (552235077189768420) 129757861 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (821075679378870912) 31533686 2147483647).mpr (by norm_num))
theorem CirclePower13757088 : (g^(13757088:Nat)).val = (1392771510,489028041) := by
  exact circle_power_even 6878544 129757861 31533686 1392771510 489028041 CirclePower6878544 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15842729138548725) 1392771510 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8183487289611292) 489028041 2147483647).mpr (by norm_num))
theorem CirclePower27514176 : (g^(27514176:Nat)).val = (252985208,134860516) := by
  exact circle_power_even 13757088 1392771510 489028041 252985208 134860516 CirclePower13757088 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1700664054183382419) 252985208 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1362208646191823820) 134860516 2147483647).mpr (by norm_num))
theorem CirclePower55028352 : (g^(55028352:Nat)).val = (411440295,1787495750) := by
  exact circle_power_even 27514176 252985208 134860516 411440295 1787495750 CirclePower27514176 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45814156691017008) 411440295 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (68235431382494656) 1787495750 2147483647).mpr (by norm_num))
theorem CirclePower110056704 : (g^(110056704:Nat)).val = (1784853060,139405507) := by
  exact circle_power_even 55028352 411440295 1787495750 1784853060 139405507 CirclePower55028352 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3025857939918375475) 1784853060 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1470895557382492500) 139405507 2147483647).mpr (by norm_num))
theorem CirclePower220113408 : (g^(220113408:Nat)).val = (1094503125,1037614966) := by
  exact circle_power_even 110056704 1784853060 139405507 1094503125 1037614966 CirclePower110056704 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3166266550409436551) 1094503125 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (497636691499602840) 1037614966 2147483647).mpr (by norm_num))
theorem CirclePower440226816 : (g^(440226816:Nat)).val = (2140758064,1664070661) := by
  exact circle_power_even 220113408 1094503125 1037614966 2140758064 1664070661 CirclePower220113408 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121292272967584469) 2140758064 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2271345645667537500) 1664070661 2147483647).mpr (by norm_num))
theorem CirclePower880453632 : (g^(880453632:Nat)).val = (2037266255,1654758967) := by
  exact circle_power_even 440226816 2140758064 1664070661 2037266255 1654758967 CirclePower440226816 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1813713923780051175) 2037266255 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7124745373203120608) 1654758967 2147483647).mpr (by norm_num))
theorem CirclePower687165440 : (g^(687165440:Nat)).val = (367815756,2111655399) := by
  exact circle_power_even 343582720 492724680 2037266255 367815756 2111655399 CirclePower343582720 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3907676183480622625) 367815756 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2007622727139346800) 2111655399 2147483647).mpr (by norm_num))
theorem SecondGeometry15X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨175892,by omega⟩ = (492724680 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(343582720:Int)) = _
  exact circle_nat_coordinate 343582720 _ _ CirclePower343582720
#print axioms SecondGeometry15X0
theorem SecondGeometry15X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨175894,by omega⟩ = (2037266255 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(880453632:Int)) = _
  exact circle_nat_coordinate 880453632 _ _ CirclePower880453632
#print axioms SecondGeometry15X1
theorem SecondGeometry15X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨87946,by omega⟩ = (367815756 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(687165440:Int)) = _
  exact circle_nat_coordinate 687165440 _ _ CirclePower687165440
#print axioms SecondGeometry15X2
end AspisRefine.PinnedArithmetic
