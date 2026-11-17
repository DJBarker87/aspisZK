import AspisPinnedFirst19Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First19Slot3Cell28 : (word 985928603 103945987 1471946335 1584520987 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 985928603 103945987 1471946335 1584520987 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First19Slot3Cell27 : (word 1765646053 1097631150 260490721 2014728051 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 985928603 103945987 1471946335 1584520987 0 0 0 0) = (word 1217179559 1527912208 1312327188 739341959 150609833 1990937414 1441091230 2054313041) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-738087675830395567) 1217179559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9842707434574017160) 1527912208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2194208114319932613) 1312327188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4524455231278106215) 739341959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (761596251548854310) 150609833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5754295305867923734) 1990937414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1218653991375880172) 1441091230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6065103734455348452) 2054313041 2147483647).mpr (by norm_num)
theorem First19Slot3Cell26 : (word 1586640092 458947903 290612818 871856393 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1217179559 1527912208 1312327188 739341959 150609833 1990937414 1441091230 2054313041) = (word 368088488 976801278 829611390 1920438876 2136550103 1929725832 543341099 1047941735) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9147241009601338334) 368088488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24382200744689457455) 976801278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2914841059322622337) 829611390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14509892975669843144) 1920438876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4983258600560830096) 2136550103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20656317419108782340) 1929725832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (392063989737124333) 543341099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12705973979371598429) 1047941735 2147483647).mpr (by norm_num)
theorem First19Slot3Cell25 : (word 1972186995 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 368088488 976801278 829611390 1920438876 2136550103 1929725832 543341099 1047941735) = (word 1657665808 1987131298 1914048603 1874637577 2069933562 1958679399 699281363 2023919365) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10053282947599509446) 1657665808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19992644884472852077) 1987131298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-583748111322982403) 1914048603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14538952878954068429) 1874637577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4117747522516350696) 2069933562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14735468063898027809) 1958679399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (124211565090806862) 699281363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13141573738013265827) 2023919365 2147483647).mpr (by norm_num)
theorem First19Slot3Cell24 : (word 1287509537 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1657665808 1987131298 1914048603 1874637577 2069933562 1958679399 699281363 2023919365) = (word 613838819 1529748602 680971647 2037598855 1253275224 928715678 418638479 922191438) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11179969585595750885) 613838819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29353074461855185164) 1529748602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (528946077150767664) 680971647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19438251296487781730) 2037598855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5011399497737332497) 1253275224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23374389639074155656) 928715678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2147267035038132883) 418638479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17527580567879193336) 922191438 2147483647).mpr (by norm_num)
theorem First19Slot3Cell23 : (word 217146829 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 613838819 1529748602 680971647 2037598855 1253275224 928715678 418638479 922191438) = (word 1639063538 1139366816 510190519 2063930890 1743629566 1510014625 452403135 866347583) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9872716135961985538) 1639063538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17312593639438023484) 1139366816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1161638401675963479) 510190519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11943525021215177876) 2063930890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5037571924130019597) 1743629566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13256986790806188064) 1510014625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1031009301506497858) 452403135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10935239700668996889) 866347583 2147483647).mpr (by norm_num)
theorem First19Slot3Cell22 : (word 385929983 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1639063538 1139366816 510190519 2063930890 1743629566 1510014625 452403135 866347583) = (word 1258690576 302468983 1853316580 961199455 194764 1181255465 707771628 619100209) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8694726368466184396) 1258690576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18544353796395483238) 302468983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (841108259063394018) 1853316580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14085137700224618787) 961199455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2090647271056479736) 194764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15013519701658766823) 1181255465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-129739897408219028) 707771628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12252418479144307917) 619100209 2147483647).mpr (by norm_num)
theorem First19Slot3Cell21 : (word 1091644542 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1258690576 302468983 1853316580 961199455 194764 1181255465 707771628 619100209) = (word 70967099 648495286 989210450 1591269831 2017708104 1761759423 1280305859 962098834) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-798971810486425475) 70967099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16624870902315118769) 648495286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1384914936538709434) 989210450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8768000701637621096) 1591269831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (927214684808382105) 2017708104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12129768005510308165) 1761759423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2450040585639122150) 1280305859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9050635612962673738) 962098834 2147483647).mpr (by norm_num)
theorem First19Slot3Cell20 : (word 1887333051 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 70967099 648495286 989210450 1591269831 2017708104 1761759423 1280305859 962098834) = (word 1412857979 47711392 515516414 1526449842 1898361030 1030092220 1194419837 512977942) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6193396807094158425) 1412857979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22287348096279962262) 47711392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (635506981508389767) 515516414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13997288476265615173) 1526449842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1494872023432403674) 1898361030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15544337578411215970) 1030092220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1946224826577101863) 1194419837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12472516717276617813) 512977942 2147483647).mpr (by norm_num)
theorem First19Slot3Cell19 : (word 1952588466 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1412857979 47711392 515516414 1526449842 1898361030 1030092220 1194419837 512977942) = (word 1072260683 2084916502 899841251 1193873093 1425253118 196752980 1037137031 1311139730) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1542440086267160456) 1072260683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18295393562259928589) 2084916502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4328995992205205260) 899841251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11461422539390763165) 1193873093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3637960124770443283) 1425253118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13094476640963550224) 196752980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3067072337224439922) 1037137031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9763012849485743781) 1311139730 2147483647).mpr (by norm_num)
theorem First19Slot3Cell18 : (word 1124236591 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1072260683 2084916502 899841251 1193873093 1425253118 196752980 1037137031 1311139730) = (word 1923247091 211279175 47608413 481821262 1672863294 1789268319 797318101 806082360) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5345550477981329502) 1923247091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20962534238114290076) 211279175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1595172568393846877) 47608413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12465052766315641702) 481821262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2385117461932857949) 1672863294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16815872844958931672) 1789268319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2290072342152751746) 797318101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10184550132106543729) 806082360 2147483647).mpr (by norm_num)
theorem First19Slot3Cell17 : (word 94969571 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1923247091 211279175 47608413 481821262 1672863294 1789268319 797318101 806082360) = (word 1900564541 420999514 464620841 957839467 894378543 1379321879 981925158 1351327725) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2453791106813162428) 1900564541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13956402338583919968) 420999514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2741015092754479040) 464620841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11203784957474359883) 957839467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2741073107454960447) 894378543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12578863696787575887) 1379321879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2173297805873170296) 981925158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8343505959627748094) 1351327725 2147483647).mpr (by norm_num)
theorem First19Slot3Cell16 : (word 267822185 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1900564541 420999514 464620841 957839467 894378543 1379321879 981925158 1351327725) = (word 1712574078 51759253 1366448355 1973566369 1323864128 1788986813 1743263763 1453033215) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5797364143266951566) 1712574078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17453662726032592132) 51759253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1020191695903486721) 1366448355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11339897404806883944) 1973566369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-164697269105668393) 1323864128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14829945024082652384) 1788986813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1059060452358816854) 1743263763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9641390755377402719) 1453033215 2147483647).mpr (by norm_num)
theorem First19Slot3Cell15 : (word 2043033276 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1712574078 51759253 1366448355 1973566369 1323864128 1788986813 1743263763 1453033215) = (word 1560277970 927600028 1092305271 747371990 919751501 1702982041 716168912 311816015) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5954201849186543130) 1560277970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27621650160800656547) 927600028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2267440866990497422) 1092305271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15595318820580922917) 747371990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (970575303416082716) 919751501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20092538618639507135) 1702982041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2646389247610463440) 716168912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14634984420484980151) 311816015 2147483647).mpr (by norm_num)
theorem First19Slot3Cell14 : (word 150157134 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1560277970 927600028 1092305271 747371990 919751501 1702982041 716168912 311816015) = (word 1946435588 901981746 800642351 1935354711 1380359239 825312559 972585529 1819299453) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-290138698906742979) 1946435588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15893663675079188576) 901981746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2021586029573347742) 800642351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11327074610261227173) 1935354711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2057217115331310629) 1380359239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13236887081919940566) 825312559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2469106649524104036) 972585529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9295738208898653487) 1819299453 2147483647).mpr (by norm_num)
theorem First19Slot3Cell13 : (word 1400972143 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1946435588 901981746 800642351 1935354711 1380359239 825312559 972585529 1819299453) = (word 1808138328 529896739 816209734 242260864 1751089954 1755450646 307317144 1282803110) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9789576345054011394) 1808138328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23008528446078330799) 529896739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1368373494750608995) 816209734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13889817857730774013) 242260864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2573631885002521532) 1751089954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18150646122523784220) 1755450646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (927727697613906622) 307317144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12715672625641667552) 1282803110 2147483647).mpr (by norm_num)
theorem First19Slot3Cell12 : (word 396264273 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1808138328 529896739 816209734 242260864 1751089954 1755450646 307317144 1282803110) = (word 1202387381 1202505789 574995053 1793305922 1725377145 278011360 462433500 2010289259) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3812626217820139417) 1202387381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15166173306144072625) 1202505789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2468896457722112494) 574995053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11685460049216240959) 1793305922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (500549758049487813) 1725377145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13513844774561151339) 278011360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2967925460504136677) 462433500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9486283260561882031) 2010289259 2147483647).mpr (by norm_num)
theorem First19Slot3Cell11 : (word 17910298 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1202387381 1202505789 574995053 1793305922 1725377145 278011360 462433500 2010289259) = (word 563092871 26369857 1574791770 1534004316 323087230 2071379951 749551003 570728535) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12158621408782954229) 563092871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19523160083459602924) 26369857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (418091333656425126) 1574791770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12089900557639033689) 1534004316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5486661222003966433) 323087230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15317555047107197339) 2071379951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (204807833298796116) 749551003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11200167312577963692) 570728535 2147483647).mpr (by norm_num)
theorem First19Slot3Cell10 : (word 2092780921 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 563092871 26369857 1574791770 1534004316 323087230 2071379951 749551003 570728535) = (word 1401075537 457454770 1449422853 447606700 659571110 100101411 166506426 1193796827) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4937300954454402703) 1401075537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17555190249267860388) 457454770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-986066517931926382) 1449422853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10579723073819802496) 447606700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1335933540878736741) 659571110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12140330623357235294) 100101411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (417026616298408123) 166506426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10998979495983018418) 1193796827 2147483647).mpr (by norm_num)
theorem First19Slot3Cell9 : (word 379085554 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1401075537 457454770 1449422853 447606700 659571110 100101411 166506426 1193796827) = (word 1700690958 538359305 1105305280 1988939347 75944855 347731217 1595095181 228394106) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1826417228559419995) 1700690958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12989737747807539893) 538359305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2914061200423647310) 1105305280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6606000817200847062) 1988939347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-26587921943118147) 75944855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10047642691180243321) 347731217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3285230227909001620) 1595095181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6703419111131470884) 228394106 2147483647).mpr (by norm_num)
theorem First19Slot3Cell8 : (word 193478438 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1700690958 538359305 1105305280 1988939347 75944855 347731217 1595095181 228394106) = (word 2111937186 828220601 1188448775 409947014 1985555454 982334781 1616328360 1750839250) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13727357604780914) 2111937186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20045663273851069344) 828220601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2968155785293743643) 1188448775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9798090293151247641) 409947014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3307181630045436839) 1985555454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14186873065132618100) 982334781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1976736867361072958) 1616328360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9286634143034781367) 1750839250 2147483647).mpr (by norm_num)
theorem First19Slot3Cell7 : (word 1029168549 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2111937186 828220601 1188448775 409947014 1985555454 982334781 1616328360 1750839250) = (word 1818955546 1971781680 1846422182 1261514394 2087989486 1766258167 1568781555 198303062) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-947024399424023948) 1818955546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25084900035418132689) 1971781680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5311103368731853286) 1846422182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14393118200176045338) 1261514394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3222972540729137160) 2087989486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20155287949134202559) 1766258167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6054078217918670034) 1568781555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11483024971901046933) 198303062 2147483647).mpr (by norm_num)
theorem First19Slot3Cell6 : (word 1913349802 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1818955546 1971781680 1846422182 1261514394 2087989486 1766258167 1568781555 198303062) = (word 283780335 39817067 844942604 409786582 566992093 635399219 1907278528 9121066) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3001927719959669304) 283780335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27479521531716554986) 39817067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5435100993358534126) 844942604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17862490511951280092) 409786582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4852014895364831534) 566992093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21309343364241124968) 635399219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6064724651905010911) 1907278528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14152352883009169721) 9121066 2147483647).mpr (by norm_num)
theorem First19Slot3Cell5 : (word 220482461 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 283780335 39817067 844942604 409786582 566992093 635399219 1907278528 9121066) = (word 1403126604 1941001126 193187003 720778705 892059466 153290304 1657468771 856117176) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5269591349750878328) 1403126604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15650049791865456871) 1941001126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3327927348927755301) 193187003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6924549724708295485) 720778705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5423630293257062721) 892059466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10315938888988745399) 153290304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4258428389684740933) 1657468771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5526152116011639699) 856117176 2147483647).mpr (by norm_num)
theorem First19Slot3Cell4 : (word 392966825 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1403126604 1941001126 193187003 720778705 892059466 153290304 1657468771 856117176) = (word 1581581058 1842388799 1164681353 1814300035 875971612 853628692 988647428 455999669) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1336305591498569543) 1581581058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18616679105841146166) 1842388799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2043391488694711570) 1164681353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10901905221350151022) 1814300035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (921394803267296442) 875971612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15962140535474848403) 853628692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2299291188992941493) 988647428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7501814453553751988) 455999669 2147483647).mpr (by norm_num)
theorem First19Slot3Cell3 : (word 1132029593 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1581581058 1842388799 1164681353 1814300035 875971612 853628692 988647428 455999669) = (word 2102709461 1562514438 1202153900 1355233950 805355923 905473659 1006289366 293130624) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3286302164295917145) 2102709461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20796287600386871611) 1562514438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1680010083549198626) 1202153900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13163439194647518771) 1355233950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-180093090990627584) 805355923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16416746006652153713) 905473659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1512970260452242679) 1006289366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11274274965061125836) 293130624 2147483647).mpr (by norm_num)
theorem First19Slot3Cell2 : (word 1005060766 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2102709461 1562514438 1202153900 1355233950 805355923 905473659 1006289366 293130624) = (word 1314535618 2020052921 1553500927 1201143312 1798027059 1489943484 176710282 2097308043) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (85251608144541949) 1314535618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19515779781159000854) 2020052921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3294212136203043335) 1553500927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12438873489679088380) 1201143312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2576077509500835202) 1798027059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15940066064224862326) 1489943484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2813969855746534704) 176710282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10232570272926374052) 2097308043 2147483647).mpr (by norm_num)
theorem First19Slot3Cell1 : (word 369670302 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1314535618 2020052921 1553500927 1201143312 1798027059 1489943484 176710282 2097308043) = (word 1922268355 1738993211 554240288 1770000890 1084507178 1433236864 1578983715 262991599) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11417115887745435240) 1922268355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22827294977250377354) 1738993211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-457311699398398397) 554240288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15775089831654674617) 1770000890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6495698054640895462) 1084507178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19118391773543079280) 1433236864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1390894476494535379) 1578983715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14089280320035525457) 262991599 2147483647).mpr (by norm_num)
theorem First19Slot3Cell0 : (word 1585040679 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1922268355 1738993211 554240288 1770000890 1084507178 1433236864 1578983715 262991599) = (word 1271309004 98761020 1600237594 1351496613 50642906 792804341 676063406 1246771555) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2255121367271850836) 1271309004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22213134937698674725) 98761020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1962532360384220809) 1600237594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15001252515028132933) 1351496613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1991132133728511897) 50642906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18265536436546095799) 792804341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1419870736581074651) 676063406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11690293168923193851) 1246771555 2147483647).mpr (by norm_num)
def First19Slot3Tail29 : List WideExact := []
theorem First19Slot3Horner29 : horner PinnedGamma First19Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First19Slot3Tail28 : List WideExact := (word 985928603 103945987 1471946335 1584520987 0 0 0 0) :: First19Slot3Tail29
theorem First19Slot3Horner28 : horner PinnedGamma First19Slot3Tail28 = (word 985928603 103945987 1471946335 1584520987 0 0 0 0) := by
  rw [First19Slot3Tail28]
  exact horner_step _ _ _ _ _ First19Slot3Horner29 First19Slot3Cell28
def First19Slot3Tail27 : List WideExact := (word 1765646053 1097631150 260490721 2014728051 0 0 0 0) :: First19Slot3Tail28
theorem First19Slot3Horner27 : horner PinnedGamma First19Slot3Tail27 = (word 1217179559 1527912208 1312327188 739341959 150609833 1990937414 1441091230 2054313041) := by
  rw [First19Slot3Tail27]
  exact horner_step _ _ _ _ _ First19Slot3Horner28 First19Slot3Cell27
def First19Slot3Tail26 : List WideExact := (word 1586640092 458947903 290612818 871856393 0 0 0 0) :: First19Slot3Tail27
theorem First19Slot3Horner26 : horner PinnedGamma First19Slot3Tail26 = (word 368088488 976801278 829611390 1920438876 2136550103 1929725832 543341099 1047941735) := by
  rw [First19Slot3Tail26]
  exact horner_step _ _ _ _ _ First19Slot3Horner27 First19Slot3Cell26
def First19Slot3Tail25 : List WideExact := (word 1972186995 0 0 0 0 0 0 0) :: First19Slot3Tail26
theorem First19Slot3Horner25 : horner PinnedGamma First19Slot3Tail25 = (word 1657665808 1987131298 1914048603 1874637577 2069933562 1958679399 699281363 2023919365) := by
  rw [First19Slot3Tail25]
  exact horner_step _ _ _ _ _ First19Slot3Horner26 First19Slot3Cell25
def First19Slot3Tail24 : List WideExact := (word 1287509537 0 0 0 0 0 0 0) :: First19Slot3Tail25
theorem First19Slot3Horner24 : horner PinnedGamma First19Slot3Tail24 = (word 613838819 1529748602 680971647 2037598855 1253275224 928715678 418638479 922191438) := by
  rw [First19Slot3Tail24]
  exact horner_step _ _ _ _ _ First19Slot3Horner25 First19Slot3Cell24
def First19Slot3Tail23 : List WideExact := (word 217146829 0 0 0 0 0 0 0) :: First19Slot3Tail24
theorem First19Slot3Horner23 : horner PinnedGamma First19Slot3Tail23 = (word 1639063538 1139366816 510190519 2063930890 1743629566 1510014625 452403135 866347583) := by
  rw [First19Slot3Tail23]
  exact horner_step _ _ _ _ _ First19Slot3Horner24 First19Slot3Cell23
def First19Slot3Tail22 : List WideExact := (word 385929983 0 0 0 0 0 0 0) :: First19Slot3Tail23
theorem First19Slot3Horner22 : horner PinnedGamma First19Slot3Tail22 = (word 1258690576 302468983 1853316580 961199455 194764 1181255465 707771628 619100209) := by
  rw [First19Slot3Tail22]
  exact horner_step _ _ _ _ _ First19Slot3Horner23 First19Slot3Cell22
def First19Slot3Tail21 : List WideExact := (word 1091644542 0 0 0 0 0 0 0) :: First19Slot3Tail22
theorem First19Slot3Horner21 : horner PinnedGamma First19Slot3Tail21 = (word 70967099 648495286 989210450 1591269831 2017708104 1761759423 1280305859 962098834) := by
  rw [First19Slot3Tail21]
  exact horner_step _ _ _ _ _ First19Slot3Horner22 First19Slot3Cell21
def First19Slot3Tail20 : List WideExact := (word 1887333051 0 0 0 0 0 0 0) :: First19Slot3Tail21
theorem First19Slot3Horner20 : horner PinnedGamma First19Slot3Tail20 = (word 1412857979 47711392 515516414 1526449842 1898361030 1030092220 1194419837 512977942) := by
  rw [First19Slot3Tail20]
  exact horner_step _ _ _ _ _ First19Slot3Horner21 First19Slot3Cell20
def First19Slot3Tail19 : List WideExact := (word 1952588466 0 0 0 0 0 0 0) :: First19Slot3Tail20
theorem First19Slot3Horner19 : horner PinnedGamma First19Slot3Tail19 = (word 1072260683 2084916502 899841251 1193873093 1425253118 196752980 1037137031 1311139730) := by
  rw [First19Slot3Tail19]
  exact horner_step _ _ _ _ _ First19Slot3Horner20 First19Slot3Cell19
def First19Slot3Tail18 : List WideExact := (word 1124236591 0 0 0 0 0 0 0) :: First19Slot3Tail19
theorem First19Slot3Horner18 : horner PinnedGamma First19Slot3Tail18 = (word 1923247091 211279175 47608413 481821262 1672863294 1789268319 797318101 806082360) := by
  rw [First19Slot3Tail18]
  exact horner_step _ _ _ _ _ First19Slot3Horner19 First19Slot3Cell18
def First19Slot3Tail17 : List WideExact := (word 94969571 0 0 0 0 0 0 0) :: First19Slot3Tail18
theorem First19Slot3Horner17 : horner PinnedGamma First19Slot3Tail17 = (word 1900564541 420999514 464620841 957839467 894378543 1379321879 981925158 1351327725) := by
  rw [First19Slot3Tail17]
  exact horner_step _ _ _ _ _ First19Slot3Horner18 First19Slot3Cell17
def First19Slot3Tail16 : List WideExact := (word 267822185 0 0 0 0 0 0 0) :: First19Slot3Tail17
theorem First19Slot3Horner16 : horner PinnedGamma First19Slot3Tail16 = (word 1712574078 51759253 1366448355 1973566369 1323864128 1788986813 1743263763 1453033215) := by
  rw [First19Slot3Tail16]
  exact horner_step _ _ _ _ _ First19Slot3Horner17 First19Slot3Cell16
def First19Slot3Tail15 : List WideExact := (word 2043033276 0 0 0 0 0 0 0) :: First19Slot3Tail16
theorem First19Slot3Horner15 : horner PinnedGamma First19Slot3Tail15 = (word 1560277970 927600028 1092305271 747371990 919751501 1702982041 716168912 311816015) := by
  rw [First19Slot3Tail15]
  exact horner_step _ _ _ _ _ First19Slot3Horner16 First19Slot3Cell15
def First19Slot3Tail14 : List WideExact := (word 150157134 0 0 0 0 0 0 0) :: First19Slot3Tail15
theorem First19Slot3Horner14 : horner PinnedGamma First19Slot3Tail14 = (word 1946435588 901981746 800642351 1935354711 1380359239 825312559 972585529 1819299453) := by
  rw [First19Slot3Tail14]
  exact horner_step _ _ _ _ _ First19Slot3Horner15 First19Slot3Cell14
def First19Slot3Tail13 : List WideExact := (word 1400972143 0 0 0 0 0 0 0) :: First19Slot3Tail14
theorem First19Slot3Horner13 : horner PinnedGamma First19Slot3Tail13 = (word 1808138328 529896739 816209734 242260864 1751089954 1755450646 307317144 1282803110) := by
  rw [First19Slot3Tail13]
  exact horner_step _ _ _ _ _ First19Slot3Horner14 First19Slot3Cell13
def First19Slot3Tail12 : List WideExact := (word 396264273 0 0 0 0 0 0 0) :: First19Slot3Tail13
theorem First19Slot3Horner12 : horner PinnedGamma First19Slot3Tail12 = (word 1202387381 1202505789 574995053 1793305922 1725377145 278011360 462433500 2010289259) := by
  rw [First19Slot3Tail12]
  exact horner_step _ _ _ _ _ First19Slot3Horner13 First19Slot3Cell12
def First19Slot3Tail11 : List WideExact := (word 17910298 0 0 0 0 0 0 0) :: First19Slot3Tail12
theorem First19Slot3Horner11 : horner PinnedGamma First19Slot3Tail11 = (word 563092871 26369857 1574791770 1534004316 323087230 2071379951 749551003 570728535) := by
  rw [First19Slot3Tail11]
  exact horner_step _ _ _ _ _ First19Slot3Horner12 First19Slot3Cell11
def First19Slot3Tail10 : List WideExact := (word 2092780921 0 0 0 0 0 0 0) :: First19Slot3Tail11
theorem First19Slot3Horner10 : horner PinnedGamma First19Slot3Tail10 = (word 1401075537 457454770 1449422853 447606700 659571110 100101411 166506426 1193796827) := by
  rw [First19Slot3Tail10]
  exact horner_step _ _ _ _ _ First19Slot3Horner11 First19Slot3Cell10
def First19Slot3Tail9 : List WideExact := (word 379085554 0 0 0 0 0 0 0) :: First19Slot3Tail10
theorem First19Slot3Horner9 : horner PinnedGamma First19Slot3Tail9 = (word 1700690958 538359305 1105305280 1988939347 75944855 347731217 1595095181 228394106) := by
  rw [First19Slot3Tail9]
  exact horner_step _ _ _ _ _ First19Slot3Horner10 First19Slot3Cell9
def First19Slot3Tail8 : List WideExact := (word 193478438 0 0 0 0 0 0 0) :: First19Slot3Tail9
theorem First19Slot3Horner8 : horner PinnedGamma First19Slot3Tail8 = (word 2111937186 828220601 1188448775 409947014 1985555454 982334781 1616328360 1750839250) := by
  rw [First19Slot3Tail8]
  exact horner_step _ _ _ _ _ First19Slot3Horner9 First19Slot3Cell8
def First19Slot3Tail7 : List WideExact := (word 1029168549 0 0 0 0 0 0 0) :: First19Slot3Tail8
theorem First19Slot3Horner7 : horner PinnedGamma First19Slot3Tail7 = (word 1818955546 1971781680 1846422182 1261514394 2087989486 1766258167 1568781555 198303062) := by
  rw [First19Slot3Tail7]
  exact horner_step _ _ _ _ _ First19Slot3Horner8 First19Slot3Cell7
def First19Slot3Tail6 : List WideExact := (word 1913349802 0 0 0 0 0 0 0) :: First19Slot3Tail7
theorem First19Slot3Horner6 : horner PinnedGamma First19Slot3Tail6 = (word 283780335 39817067 844942604 409786582 566992093 635399219 1907278528 9121066) := by
  rw [First19Slot3Tail6]
  exact horner_step _ _ _ _ _ First19Slot3Horner7 First19Slot3Cell6
def First19Slot3Tail5 : List WideExact := (word 220482461 0 0 0 0 0 0 0) :: First19Slot3Tail6
theorem First19Slot3Horner5 : horner PinnedGamma First19Slot3Tail5 = (word 1403126604 1941001126 193187003 720778705 892059466 153290304 1657468771 856117176) := by
  rw [First19Slot3Tail5]
  exact horner_step _ _ _ _ _ First19Slot3Horner6 First19Slot3Cell5
def First19Slot3Tail4 : List WideExact := (word 392966825 0 0 0 0 0 0 0) :: First19Slot3Tail5
theorem First19Slot3Horner4 : horner PinnedGamma First19Slot3Tail4 = (word 1581581058 1842388799 1164681353 1814300035 875971612 853628692 988647428 455999669) := by
  rw [First19Slot3Tail4]
  exact horner_step _ _ _ _ _ First19Slot3Horner5 First19Slot3Cell4
def First19Slot3Tail3 : List WideExact := (word 1132029593 0 0 0 0 0 0 0) :: First19Slot3Tail4
theorem First19Slot3Horner3 : horner PinnedGamma First19Slot3Tail3 = (word 2102709461 1562514438 1202153900 1355233950 805355923 905473659 1006289366 293130624) := by
  rw [First19Slot3Tail3]
  exact horner_step _ _ _ _ _ First19Slot3Horner4 First19Slot3Cell3
def First19Slot3Tail2 : List WideExact := (word 1005060766 0 0 0 0 0 0 0) :: First19Slot3Tail3
theorem First19Slot3Horner2 : horner PinnedGamma First19Slot3Tail2 = (word 1314535618 2020052921 1553500927 1201143312 1798027059 1489943484 176710282 2097308043) := by
  rw [First19Slot3Tail2]
  exact horner_step _ _ _ _ _ First19Slot3Horner3 First19Slot3Cell2
def First19Slot3Tail1 : List WideExact := (word 369670302 0 0 0 0 0 0 0) :: First19Slot3Tail2
theorem First19Slot3Horner1 : horner PinnedGamma First19Slot3Tail1 = (word 1922268355 1738993211 554240288 1770000890 1084507178 1433236864 1578983715 262991599) := by
  rw [First19Slot3Tail1]
  exact horner_step _ _ _ _ _ First19Slot3Horner2 First19Slot3Cell1
def First19Slot3Tail0 : List WideExact := (word 1585040679 0 0 0 0 0 0 0) :: First19Slot3Tail1
theorem First19Slot3Horner0 : horner PinnedGamma First19Slot3Tail0 = (word 1271309004 98761020 1600237594 1351496613 50642906 792804341 676063406 1246771555) := by
  rw [First19Slot3Tail0]
  exact horner_step _ _ _ _ _ First19Slot3Horner1 First19Slot3Cell0
theorem First19Slot3Spine : List.ofFn First19Slot3 = First19Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First19Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨165038,by omega⟩ : Fin 262144) 3) = (word 1271309004 98761020 1600237594 1351496613 50642906 792804341 676063406 1246771555) := by
  rw [first_batched_horner,First19Word3,First19Slot3Spine,First19Slot3Horner0]
#print axioms First19Slot3Actual
end AspisRefine.PinnedArithmetic
