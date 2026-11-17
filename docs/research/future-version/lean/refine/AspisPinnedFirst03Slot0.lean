import AspisPinnedFirst03Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First03Slot0Cell28 : (word 1247243048 722244880 1764242391 683325940 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1247243048 722244880 1764242391 683325940 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First03Slot0Cell27 : (word 304725155 306422044 11030088 912015367 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1247243048 722244880 1764242391 683325940 0 0 0 0) = (word 447372904 1249791908 1484747808 226631864 700395943 1352366805 516049821 950627897) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2907842179465799755) 447372904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9802442002098013569) 1249791908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3235714043787367057) 1484747808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4783179132080986255) 226631864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2098227588383269863) 700395943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6995629728953567867) 1352366805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3136425228741420891) 516049821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5243096950192143469) 950627897 2147483647).mpr (by norm_num)
theorem First03Slot0Cell26 : (word 263158958 1261294584 1117107576 1081601346 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 447372904 1249791908 1484747808 226631864 700395943 1352366805 516049821 950627897) = (word 1887777341 1861961797 286624892 1863060733 1635025821 1373607670 146852219 1689029315) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2831430572916885388) 1887777341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15386803541165832106) 1861961797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-255351559281709500) 286624892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9714473693776351302) 1863060733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2170941135374648694) 1635025821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12419728080433061166) 1373607670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2263441272241787338) 146852219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8509869946140510080) 1689029315 2147483647).mpr (by norm_num)
theorem First03Slot0Cell25 : (word 952489186 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1887777341 1861961797 286624892 1863060733 1635025821 1373607670 146852219 1689029315) = (word 1033400076 413004511 1214431477 1285306959 243192316 1627644190 1146315042 209495825) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13721441708167584735) 1033400076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18700329996258647232) 413004511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1208292811767795512) 1214431477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14911625695816499499) 1285306959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6214532838386320545) 243192316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16920630376305496512) 1627644190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1600640483619463881) 1146315042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12682874598601484430) 209495825 2147483647).mpr (by norm_num)
theorem First03Slot0Cell24 : (word 738068068 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1033400076 413004511 1214431477 1285306959 243192316 1627644190 1146315042 209495825) = (word 455683622 1456456920 60400854 1842073474 1656709531 1418410390 977159960 203321971) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1091379316690524784) 455683622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17210766779179985519) 1456456920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (666629239631050064) 60400854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10238175814875165231) 1842073474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1528395288246713030) 1656709531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12666775627873410799) 1418410390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1368517603949174803) 977159960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9462298166372910680) 203321971 2147483647).mpr (by norm_num)
theorem First03Slot0Cell23 : (word 1354379152 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 455683622 1456456920 60400854 1842073474 1656709531 1418410390 977159960 203321971) = (word 1935555818 428132124 529881998 1301758137 1731787621 47405231 509075132 426664304) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6074260139027303488) 1935555818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16676646258230039620) 428132124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-243118109205671726) 529881998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12693754546418398132) 1301758137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1605134865659451722) 1731787621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12908454355258786556) 47405231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-477433586856215201) 509075132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10099551839920635815) 426664304 2147483647).mpr (by norm_num)
theorem First03Slot0Cell22 : (word 478029705 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1935555818 428132124 529881998 1301758137 1731787621 47405231 509075132 426664304) = (word 772522942 1521364228 2038916247 615084055 1642863413 1720977510 255413840 1212674680) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-193583426527608334) 772522942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13760219718436908838) 1521364228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5691402336745786380) 2038916247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8784901369046037909) 615084055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3788678790851587234) 1642863413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10405357427410437502) 1720977510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3409595378991279218) 255413840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7366654348271597636) 1212674680 2147483647).mpr (by norm_num)
theorem First03Slot0Cell21 : (word 958670552 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 772522942 1521364228 2038916247 615084055 1642863413 1720977510 255413840 1212674680) = (word 1628749173 1149014178 1621926169 663952073 1547395914 1335838989 1258716312 531422975) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4316853739179354964) 1628749173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20109646160012308312) 1149014178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1127655619703089018) 1621926169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13535335687479673494) 663952073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2541584379004162471) 1547395914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15815635537951616918) 1335838989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3532186113923664763) 1258716312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12119375504130934622) 531422975 2147483647).mpr (by norm_num)
theorem First03Slot0Cell20 : (word 71112613 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1628749173 1149014178 1621926169 663952073 1547395914 1335838989 1258716312 531422975) = (word 31391443 1516534272 591273642 1555339815 712615461 1225977043 1048328508 2027885231) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2632334735255216597) 31391443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21913175454095638537) 1516534272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4784511635311173298) 591273642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13426133265145540609) 1555339815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4228212140627879184) 712615461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17009891192968863994) 1225977043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5560821616187028899) 1048328508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10884457447360322027) 2027885231 2147483647).mpr (by norm_num)
theorem First03Slot0Cell19 : (word 2082646343 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 31391443 1516534272 591273642 1555339815 712615461 1225977043 1048328508 2027885231) = (word 1033589234 692810724 1673696723 1781384058 1885799350 990589877 1975384297 1974802818) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14355568548664982264) 1033589234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20824548067699860379) 692810724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4554032952779411580) 1673696723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12557066579258798188) 1781384058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8860657752023382456) 1885799350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16432852134089769931) 990589877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2119958904739385421) 1975384297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11596467654903676344) 1974802818 2147483647).mpr (by norm_num)
theorem First03Slot0Cell18 : (word 1173756253 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1033589234 692810724 1673696723 1781384058 1885799350 990589877 1975384297 1974802818) = (word 428863628 234562979 1645651980 1633942033 1817661602 454238734 269525872 215470718) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6287466021417446753) 428863628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31169804110768135737) 234562979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2939009860668472385) 1645651980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16170703658425530228) 1633942033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-595255314494989377) 1817661602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22073315666527177405) 454238734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4314704013310218894) 269525872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15007225146950750966) 215470718 2147483647).mpr (by norm_num)
theorem First03Slot0Cell17 : (word 1279700315 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 428863628 234562979 1645651980 1633942033 1817661602 454238734 269525872 215470718) = (word 1564737427 1671738521 156705983 1042251035 993230671 1660259334 1337028351 675020418) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-713804164478279222) 1564737427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15629225339876041039) 1671738521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4297322600533644408) 156705983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8872029821176114398) 1042251035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1522257547391874294) 993230671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9119236746836015362) 1660259334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3784744883972289576) 1337028351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9216580959798574950) 675020418 2147483647).mpr (by norm_num)
theorem First03Slot0Cell16 : (word 411444896 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1564737427 1671738521 156705983 1042251035 993230671 1660259334 1337028351 675020418) = (word 240910054 1002562537 1205268914 867700426 1033020929 230968825 1819838609 539586586) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4316366749258112952) 240910054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18588911746308618856) 1002562537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (55514197236940278) 1205268914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13562186674301758702) 867700426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-173440661018442565) 1033020929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16556968373070067695) 230968825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (464286475254862948) 1819838609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10018169839821655888) 539586586 2147483647).mpr (by norm_num)
theorem First03Slot0Cell15 : (word 317259902 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 240910054 1002562537 1205268914 867700426 1033020929 230968825 1819838609 539586586) = (word 640067497 254739652 1806770670 1060011074 1891218920 369126799 2094287537 1233757455) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1814248753185137767) 640067497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20522609588013439840) 254739652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3115157206974766075) 1806770670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9697721136535832644) 1060011074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2395837985183121920) 1891218920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14066910764674909165) 369126799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4374886621571897929) 2094287537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8131434785363481432) 1233757455 2147483647).mpr (by norm_num)
theorem First03Slot0Cell14 : (word 933545038 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 640067497 254739652 1806770670 1060011074 1891218920 369126799 2094287537 1233757455) = (word 1746274237 2066644288 1361036575 827285242 2091150252 254822124 2136938096 1836752507) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1514093197571113026) 1746274237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27094653392883508689) 2066644288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5807320406661547734) 1361036575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12390043780653961375) 827285242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3984726037325626684) 2091150252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17854281074803342035) 254822124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7000345187215123640) 2136938096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11302987802217680751) 1836752507 2147483647).mpr (by norm_num)
theorem First03Slot0Cell13 : (word 1834717372 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1746274237 2066644288 1361036575 827285242 2091150252 254822124 2136938096 1836752507) = (word 1932109167 523702906 1276471159 255042554 1054599428 379104702 1593420414 818128184) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1382839263971029144) 1932109167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30414566182928159962) 523702906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5197662832271935961) 1276471159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16424121094058229179) 255042554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1739255379798639081) 1054599428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23920812325608166804) 379104702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6414939001310726252) 1593420414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12817253792148067425) 818128184 2147483647).mpr (by norm_num)
theorem First03Slot0Cell12 : (word 1826033196 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1932109167 523702906 1276471159 255042554 1054599428 379104702 1593420414 818128184) = (word 117813369 1974024741 963186935 366115082 1140012045 1710057939 1643150044 274546082) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4619262420308712211) 117813369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19832619138286747155) 1974024741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6080323181898745222) 963186935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9921809881880315390) 366115082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6082693690489245870) 1140012045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15318240521378514080) 1710057939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6276028660877008186) 1643150044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7851458942536336642) 274546082 2147483647).mpr (by norm_num)
theorem First03Slot0Cell11 : (word 890251005 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 117813369 1974024741 963186935 366115082 1140012045 1710057939 1643150044 274546082) = (word 2010920756 1941774129 495731624 1515270381 898905077 94926913 2028873719 980895907) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (592747892795014418) 2010920756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19815526227133814514) 1941774129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (287498204848682872) 495731624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12920441144440254307) 1515270381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (579531768365736400) 898905077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15860038368884956802) 94926913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2941455140550990908) 2028873719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9384961362557083484) 980895907 2147483647).mpr (by norm_num)
theorem First03Slot0Cell10 : (word 303168956 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2010920756 1941774129 495731624 1515270381 898905077 94926913 2028873719 980895907) = (word 262111869 1890452241 1122650272 570616608 802893507 753643389 470766777 1745414085) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2135754726713133643) 262111869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24258035807376526583) 1890452241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3051784983195028500) 1122650272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13438947105808938172) 570616608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1681535498766460802) 802893507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19716775350079558154) 753643389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2593990446662282134) 470766777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10278912875187459626) 1745414085 2147483647).mpr (by norm_num)
theorem First03Slot0Cell9 : (word 773758265 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 262111869 1890452241 1122650272 570616608 802893507 753643389 470766777 1745414085) = (word 670228503 1108867217 232254489 506751923 1272807575 1285529677 1296327846 220429262) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8831204725110055958) 670228503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17017761245824123181) 1108867217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2138224281397433495) 232254489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10421873237593984693) 506751923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6684317343521935612) 1272807575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14185380843474022106) 1285529677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (530301567296626616) 1296327846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9205575049818533972) 220429262 2147483647).mpr (by norm_num)
theorem First03Slot0Cell8 : (word 1509303836 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 670228503 1108867217 232254489 506751923 1272807575 1285529677 1296327846 220429262) = (word 1164696608 1067646367 895095125 2127998980 261135552 718571160 1675453773 1385409465) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (107786977116290242) 1164696608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14750288369493467998) 1067646367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1525601312476103862) 895095125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10289264212752535920) 2127998980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2008885660421627653) 261135552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12095148512935629723) 718571160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2189810826235730589) 1675453773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7202082579106614227) 1385409465 2147483647).mpr (by norm_num)
theorem First03Slot0Cell7 : (word 148834519 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1164696608 1067646367 895095125 2127998980 261135552 718571160 1675453773 1385409465) = (word 1996606345 1188517124 243497719 108060978 380307869 552908342 1597031555 821494310) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8384614091125551173) 1996606345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23947687577453643534) 1188517124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-809543124983766699) 243497719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12537551158882089083) 108060978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2940733096157629451) 380307869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17920724979348819291) 552908342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-219082599282937487) 1597031555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11833650009163947563) 821494310 2147483647).mpr (by norm_num)
theorem First03Slot0Cell6 : (word 1831198308 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1996606345 1188517124 243497719 108060978 380307869 552908342 1597031555 821494310) = (word 558862443 1598292974 1676171985 1629417184 1782332536 36346167 1910013922 501094771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1229583475371071771) 558862443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15980172574151282519) 1598292974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2622590982970784156) 1676171985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9294079990556034522) 1629417184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3289467325000919619) 1782332536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14629395954795445499) 36346167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2872977433879561312) 1910013922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6129838931656243554) 501094771 2147483647).mpr (by norm_num)
theorem First03Slot0Cell5 : (word 1973833653 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 558862443 1598292974 1676171985 1629417184 1782332536 36346167 1910013922 501094771) = (word 390712967 93481136 365341338 2094894732 363764492 1465766870 360916132 330008437) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1717983720387562584) 390712967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26447832085233091163) 93481136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5082290024045007590) 365341338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13300242401293870732) 2094894732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2900473591758684241) 363764492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17918707144497414503) 1465766870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5679846770660435852) 360916132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11395884728497137122) 330008437 2147483647).mpr (by norm_num)
theorem First03Slot0Cell4 : (word 1193015304 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 390712967 93481136 365341338 2094894732 363764492 1465766870 360916132 330008437) = (word 288497684 1545076761 323785507 1803013628 599196964 443155867 1966910479 610481477) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8752505061204006388) 288497684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11467180153852971239) 1545076761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2454348934447118888) 323785507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8212900273866384233) 1803013628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3440028210711895038) 599196964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7884021585136758241) 443155867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2803877844398150617) 1966910479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8610790123008941382) 610481477 2147483647).mpr (by norm_num)
theorem First03Slot0Cell3 : (word 1884076949 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 288497684 1545076761 323785507 1803013628 599196964 443155867 1966910479 610481477) = (word 938332908 2059795091 1653528851 2129328939 1437429068 933431703 1094862998 1812621870) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4692011447156698616) 938332908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20917054979463011635) 2059795091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-511018284330657300) 1653528851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11235459305204497854) 2129328939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1449289520969728107) 1437429068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15358675889623209186) 933431703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (135842500127297669) 1094862998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9267123831109290528) 1812621870 2147483647).mpr (by norm_num)
theorem First03Slot0Cell2 : (word 363970006 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 938332908 2059795091 1653528851 2129328939 1437429068 933431703 1094862998 1812621870) = (word 1591306269 2075972832 924587480 635237229 1650179809 374945810 339501357 709718677) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10604896074807002698) 1591306269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27975682310243723053) 2075972832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-248097689596662550) 924587480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16371410303016441229) 635237229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5602891125223412103) 1650179809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21145257872987463692) 374945810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1284979770036194455) 339501357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15161098451753590052) 709718677 2147483647).mpr (by norm_num)
theorem First03Slot0Cell1 : (word 1894705351 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1591306269 2075972832 924587480 635237229 1650179809 374945810 339501357 709718677) = (word 1267933995 275791744 1814928271 610431365 393945577 297244157 2522177 1413578702) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1350951894141224358) 1267933995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15572363306549638053) 275791744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3427683779190878998) 1814928271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11144366491943630068) 610431365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (221459811984052444) 393945577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13680879022613927937) 297244157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3354545805826130170) 2522177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8372823883180212705) 1413578702 2147483647).mpr (by norm_num)
theorem First03Slot0Cell0 : (word 1154089326 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1267933995 275791744 1814928271 610431365 393945577 297244157 2522177 1413578702) = (word 291912765 234261297 853174559 220170837 1572266338 1015048737 1881610197 2039206268) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3697016921925673255) 291912765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13753043417359534832) 234261297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1850326182315101543) 853174559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6669640015842174416) 220170837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1598576766441131114) 1572266338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10224017417856247495) 1015048737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2734036234027702501) 1881610197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7658209158650198060) 2039206268 2147483647).mpr (by norm_num)
def First03Slot0Tail29 : List WideExact := []
theorem First03Slot0Horner29 : horner PinnedGamma First03Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First03Slot0Tail28 : List WideExact := (word 1247243048 722244880 1764242391 683325940 0 0 0 0) :: First03Slot0Tail29
theorem First03Slot0Horner28 : horner PinnedGamma First03Slot0Tail28 = (word 1247243048 722244880 1764242391 683325940 0 0 0 0) := by
  rw [First03Slot0Tail28]
  exact horner_step _ _ _ _ _ First03Slot0Horner29 First03Slot0Cell28
def First03Slot0Tail27 : List WideExact := (word 304725155 306422044 11030088 912015367 0 0 0 0) :: First03Slot0Tail28
theorem First03Slot0Horner27 : horner PinnedGamma First03Slot0Tail27 = (word 447372904 1249791908 1484747808 226631864 700395943 1352366805 516049821 950627897) := by
  rw [First03Slot0Tail27]
  exact horner_step _ _ _ _ _ First03Slot0Horner28 First03Slot0Cell27
def First03Slot0Tail26 : List WideExact := (word 263158958 1261294584 1117107576 1081601346 0 0 0 0) :: First03Slot0Tail27
theorem First03Slot0Horner26 : horner PinnedGamma First03Slot0Tail26 = (word 1887777341 1861961797 286624892 1863060733 1635025821 1373607670 146852219 1689029315) := by
  rw [First03Slot0Tail26]
  exact horner_step _ _ _ _ _ First03Slot0Horner27 First03Slot0Cell26
def First03Slot0Tail25 : List WideExact := (word 952489186 0 0 0 0 0 0 0) :: First03Slot0Tail26
theorem First03Slot0Horner25 : horner PinnedGamma First03Slot0Tail25 = (word 1033400076 413004511 1214431477 1285306959 243192316 1627644190 1146315042 209495825) := by
  rw [First03Slot0Tail25]
  exact horner_step _ _ _ _ _ First03Slot0Horner26 First03Slot0Cell25
def First03Slot0Tail24 : List WideExact := (word 738068068 0 0 0 0 0 0 0) :: First03Slot0Tail25
theorem First03Slot0Horner24 : horner PinnedGamma First03Slot0Tail24 = (word 455683622 1456456920 60400854 1842073474 1656709531 1418410390 977159960 203321971) := by
  rw [First03Slot0Tail24]
  exact horner_step _ _ _ _ _ First03Slot0Horner25 First03Slot0Cell24
def First03Slot0Tail23 : List WideExact := (word 1354379152 0 0 0 0 0 0 0) :: First03Slot0Tail24
theorem First03Slot0Horner23 : horner PinnedGamma First03Slot0Tail23 = (word 1935555818 428132124 529881998 1301758137 1731787621 47405231 509075132 426664304) := by
  rw [First03Slot0Tail23]
  exact horner_step _ _ _ _ _ First03Slot0Horner24 First03Slot0Cell23
def First03Slot0Tail22 : List WideExact := (word 478029705 0 0 0 0 0 0 0) :: First03Slot0Tail23
theorem First03Slot0Horner22 : horner PinnedGamma First03Slot0Tail22 = (word 772522942 1521364228 2038916247 615084055 1642863413 1720977510 255413840 1212674680) := by
  rw [First03Slot0Tail22]
  exact horner_step _ _ _ _ _ First03Slot0Horner23 First03Slot0Cell22
def First03Slot0Tail21 : List WideExact := (word 958670552 0 0 0 0 0 0 0) :: First03Slot0Tail22
theorem First03Slot0Horner21 : horner PinnedGamma First03Slot0Tail21 = (word 1628749173 1149014178 1621926169 663952073 1547395914 1335838989 1258716312 531422975) := by
  rw [First03Slot0Tail21]
  exact horner_step _ _ _ _ _ First03Slot0Horner22 First03Slot0Cell21
def First03Slot0Tail20 : List WideExact := (word 71112613 0 0 0 0 0 0 0) :: First03Slot0Tail21
theorem First03Slot0Horner20 : horner PinnedGamma First03Slot0Tail20 = (word 31391443 1516534272 591273642 1555339815 712615461 1225977043 1048328508 2027885231) := by
  rw [First03Slot0Tail20]
  exact horner_step _ _ _ _ _ First03Slot0Horner21 First03Slot0Cell20
def First03Slot0Tail19 : List WideExact := (word 2082646343 0 0 0 0 0 0 0) :: First03Slot0Tail20
theorem First03Slot0Horner19 : horner PinnedGamma First03Slot0Tail19 = (word 1033589234 692810724 1673696723 1781384058 1885799350 990589877 1975384297 1974802818) := by
  rw [First03Slot0Tail19]
  exact horner_step _ _ _ _ _ First03Slot0Horner20 First03Slot0Cell19
def First03Slot0Tail18 : List WideExact := (word 1173756253 0 0 0 0 0 0 0) :: First03Slot0Tail19
theorem First03Slot0Horner18 : horner PinnedGamma First03Slot0Tail18 = (word 428863628 234562979 1645651980 1633942033 1817661602 454238734 269525872 215470718) := by
  rw [First03Slot0Tail18]
  exact horner_step _ _ _ _ _ First03Slot0Horner19 First03Slot0Cell18
def First03Slot0Tail17 : List WideExact := (word 1279700315 0 0 0 0 0 0 0) :: First03Slot0Tail18
theorem First03Slot0Horner17 : horner PinnedGamma First03Slot0Tail17 = (word 1564737427 1671738521 156705983 1042251035 993230671 1660259334 1337028351 675020418) := by
  rw [First03Slot0Tail17]
  exact horner_step _ _ _ _ _ First03Slot0Horner18 First03Slot0Cell17
def First03Slot0Tail16 : List WideExact := (word 411444896 0 0 0 0 0 0 0) :: First03Slot0Tail17
theorem First03Slot0Horner16 : horner PinnedGamma First03Slot0Tail16 = (word 240910054 1002562537 1205268914 867700426 1033020929 230968825 1819838609 539586586) := by
  rw [First03Slot0Tail16]
  exact horner_step _ _ _ _ _ First03Slot0Horner17 First03Slot0Cell16
def First03Slot0Tail15 : List WideExact := (word 317259902 0 0 0 0 0 0 0) :: First03Slot0Tail16
theorem First03Slot0Horner15 : horner PinnedGamma First03Slot0Tail15 = (word 640067497 254739652 1806770670 1060011074 1891218920 369126799 2094287537 1233757455) := by
  rw [First03Slot0Tail15]
  exact horner_step _ _ _ _ _ First03Slot0Horner16 First03Slot0Cell15
def First03Slot0Tail14 : List WideExact := (word 933545038 0 0 0 0 0 0 0) :: First03Slot0Tail15
theorem First03Slot0Horner14 : horner PinnedGamma First03Slot0Tail14 = (word 1746274237 2066644288 1361036575 827285242 2091150252 254822124 2136938096 1836752507) := by
  rw [First03Slot0Tail14]
  exact horner_step _ _ _ _ _ First03Slot0Horner15 First03Slot0Cell14
def First03Slot0Tail13 : List WideExact := (word 1834717372 0 0 0 0 0 0 0) :: First03Slot0Tail14
theorem First03Slot0Horner13 : horner PinnedGamma First03Slot0Tail13 = (word 1932109167 523702906 1276471159 255042554 1054599428 379104702 1593420414 818128184) := by
  rw [First03Slot0Tail13]
  exact horner_step _ _ _ _ _ First03Slot0Horner14 First03Slot0Cell13
def First03Slot0Tail12 : List WideExact := (word 1826033196 0 0 0 0 0 0 0) :: First03Slot0Tail13
theorem First03Slot0Horner12 : horner PinnedGamma First03Slot0Tail12 = (word 117813369 1974024741 963186935 366115082 1140012045 1710057939 1643150044 274546082) := by
  rw [First03Slot0Tail12]
  exact horner_step _ _ _ _ _ First03Slot0Horner13 First03Slot0Cell12
def First03Slot0Tail11 : List WideExact := (word 890251005 0 0 0 0 0 0 0) :: First03Slot0Tail12
theorem First03Slot0Horner11 : horner PinnedGamma First03Slot0Tail11 = (word 2010920756 1941774129 495731624 1515270381 898905077 94926913 2028873719 980895907) := by
  rw [First03Slot0Tail11]
  exact horner_step _ _ _ _ _ First03Slot0Horner12 First03Slot0Cell11
def First03Slot0Tail10 : List WideExact := (word 303168956 0 0 0 0 0 0 0) :: First03Slot0Tail11
theorem First03Slot0Horner10 : horner PinnedGamma First03Slot0Tail10 = (word 262111869 1890452241 1122650272 570616608 802893507 753643389 470766777 1745414085) := by
  rw [First03Slot0Tail10]
  exact horner_step _ _ _ _ _ First03Slot0Horner11 First03Slot0Cell10
def First03Slot0Tail9 : List WideExact := (word 773758265 0 0 0 0 0 0 0) :: First03Slot0Tail10
theorem First03Slot0Horner9 : horner PinnedGamma First03Slot0Tail9 = (word 670228503 1108867217 232254489 506751923 1272807575 1285529677 1296327846 220429262) := by
  rw [First03Slot0Tail9]
  exact horner_step _ _ _ _ _ First03Slot0Horner10 First03Slot0Cell9
def First03Slot0Tail8 : List WideExact := (word 1509303836 0 0 0 0 0 0 0) :: First03Slot0Tail9
theorem First03Slot0Horner8 : horner PinnedGamma First03Slot0Tail8 = (word 1164696608 1067646367 895095125 2127998980 261135552 718571160 1675453773 1385409465) := by
  rw [First03Slot0Tail8]
  exact horner_step _ _ _ _ _ First03Slot0Horner9 First03Slot0Cell8
def First03Slot0Tail7 : List WideExact := (word 148834519 0 0 0 0 0 0 0) :: First03Slot0Tail8
theorem First03Slot0Horner7 : horner PinnedGamma First03Slot0Tail7 = (word 1996606345 1188517124 243497719 108060978 380307869 552908342 1597031555 821494310) := by
  rw [First03Slot0Tail7]
  exact horner_step _ _ _ _ _ First03Slot0Horner8 First03Slot0Cell7
def First03Slot0Tail6 : List WideExact := (word 1831198308 0 0 0 0 0 0 0) :: First03Slot0Tail7
theorem First03Slot0Horner6 : horner PinnedGamma First03Slot0Tail6 = (word 558862443 1598292974 1676171985 1629417184 1782332536 36346167 1910013922 501094771) := by
  rw [First03Slot0Tail6]
  exact horner_step _ _ _ _ _ First03Slot0Horner7 First03Slot0Cell6
def First03Slot0Tail5 : List WideExact := (word 1973833653 0 0 0 0 0 0 0) :: First03Slot0Tail6
theorem First03Slot0Horner5 : horner PinnedGamma First03Slot0Tail5 = (word 390712967 93481136 365341338 2094894732 363764492 1465766870 360916132 330008437) := by
  rw [First03Slot0Tail5]
  exact horner_step _ _ _ _ _ First03Slot0Horner6 First03Slot0Cell5
def First03Slot0Tail4 : List WideExact := (word 1193015304 0 0 0 0 0 0 0) :: First03Slot0Tail5
theorem First03Slot0Horner4 : horner PinnedGamma First03Slot0Tail4 = (word 288497684 1545076761 323785507 1803013628 599196964 443155867 1966910479 610481477) := by
  rw [First03Slot0Tail4]
  exact horner_step _ _ _ _ _ First03Slot0Horner5 First03Slot0Cell4
def First03Slot0Tail3 : List WideExact := (word 1884076949 0 0 0 0 0 0 0) :: First03Slot0Tail4
theorem First03Slot0Horner3 : horner PinnedGamma First03Slot0Tail3 = (word 938332908 2059795091 1653528851 2129328939 1437429068 933431703 1094862998 1812621870) := by
  rw [First03Slot0Tail3]
  exact horner_step _ _ _ _ _ First03Slot0Horner4 First03Slot0Cell3
def First03Slot0Tail2 : List WideExact := (word 363970006 0 0 0 0 0 0 0) :: First03Slot0Tail3
theorem First03Slot0Horner2 : horner PinnedGamma First03Slot0Tail2 = (word 1591306269 2075972832 924587480 635237229 1650179809 374945810 339501357 709718677) := by
  rw [First03Slot0Tail2]
  exact horner_step _ _ _ _ _ First03Slot0Horner3 First03Slot0Cell2
def First03Slot0Tail1 : List WideExact := (word 1894705351 0 0 0 0 0 0 0) :: First03Slot0Tail2
theorem First03Slot0Horner1 : horner PinnedGamma First03Slot0Tail1 = (word 1267933995 275791744 1814928271 610431365 393945577 297244157 2522177 1413578702) := by
  rw [First03Slot0Tail1]
  exact horner_step _ _ _ _ _ First03Slot0Horner2 First03Slot0Cell1
def First03Slot0Tail0 : List WideExact := (word 1154089326 0 0 0 0 0 0 0) :: First03Slot0Tail1
theorem First03Slot0Horner0 : horner PinnedGamma First03Slot0Tail0 = (word 291912765 234261297 853174559 220170837 1572266338 1015048737 1881610197 2039206268) := by
  rw [First03Slot0Tail0]
  exact horner_step _ _ _ _ _ First03Slot0Horner1 First03Slot0Cell0
theorem First03Slot0Spine : List.ofFn First03Slot0 = First03Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First03Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨39570,by omega⟩ : Fin 262144) 0) = (word 291912765 234261297 853174559 220170837 1572266338 1015048737 1881610197 2039206268) := by
  rw [first_batched_horner,First03Word0,First03Slot0Spine,First03Slot0Horner0]
#print axioms First03Slot0Actual
end AspisRefine.PinnedArithmetic
