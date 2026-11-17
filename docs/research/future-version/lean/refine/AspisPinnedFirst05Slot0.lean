import AspisPinnedFirst05Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First05Slot0Cell28 : (word 756712139 337560277 562533156 1980139316 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 756712139 337560277 562533156 1980139316 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First05Slot0Cell27 : (word 349930879 1941728663 702096769 1470432838 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 756712139 337560277 562533156 1980139316 0 0 0 0) = (word 802802733 431116374 1164473094 1846506174 1923337260 641705262 67466791 298853898) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4778713236944152340) 802802733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7751679714217644306) 431116374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8775078907615552) 1164473094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4463531402640238187) 1846506174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1637370078920572160) 1923337260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4791741173418968770) 641705262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1535666588841867416) 67466791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5524581735825252966) 298853898 2147483647).mpr (by norm_num)
theorem First05Slot0Cell26 : (word 1556009632 1536436282 45033511 2127041667 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 802802733 431116374 1164473094 1846506174 1923337260 641705262 67466791 298853898) = (word 1887580899 1888382387 1498612017 1814671475 1628651753 1507121694 1827674933 1588937050) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3384866202857431386) 1887580899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14585502533364101923) 1888382387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3467514663461508291) 1498612017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9720139683301683548) 1814671475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (366860448431377829) 1628651753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9381958242494449532) 1507121694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2302546113615857722) 1827674933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9559174891696241539) 1588937050 2147483647).mpr (by norm_num)
theorem First05Slot0Cell25 : (word 2106671933 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1887580899 1888382387 1498612017 1814671475 1628651753 1507121694 1827674933 1588937050) = (word 1654233243 461781366 91211603 1127852887 1892994726 1730654189 1567478466 1746903695) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6146837149477666751) 1654233243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31385460715249147128) 461781366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2123787099201953048) 91211603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18833730323915470704) 1127852887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-751872280342876579) 1892994726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24672415553116938613) 1730654189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3222991730122495732) 1567478466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16012544739227183448) 1746903695 2147483647).mpr (by norm_num)
theorem First05Slot0Cell24 : (word 854564091 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1654233243 461781366 91211603 1127852887 1892994726 1730654189 1567478466 1746903695) = (word 232606611 84262499 952938564 1771062608 193386337 69633641 1948090836 1774910379) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7767765409747003763) 232606611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22422736572208815653) 84262499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1362572542408853312) 952938564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14729368198688133281) 1771062608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-296318093443969318) 193386337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18400979752005120822) 69633641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1615664393977431403) 1948090836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11863992818030624369) 1774910379 2147483647).mpr (by norm_num)
theorem First05Slot0Cell23 : (word 881873324 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 232606611 84262499 952938564 1771062608 193386337 69633641 1948090836 1774910379) = (word 189782249 2026850783 1448514337 101165514 2022487371 1662119637 679485927 362205549) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7784558295970187784) 189782249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22777163067015679896) 2026850783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-539337434856502218) 1448514337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9032415785314975022) 101165514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2917901857981880868) 2022487371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15096129558338960159) 1662119637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (742296423552634003) 679485927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9700121483536977722) 362205549 2147483647).mpr (by norm_num)
theorem First05Slot0Cell22 : (word 533831987 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 189782249 2026850783 1448514337 101165514 2022487371 1662119637 679485927 362205549) = (word 1607376544 1375086693 1234519944 1977258724 202437536 1737343540 278581638 901992993) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (783024817645479112) 1607376544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17637150224146148100) 1375086693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2022249948199015502) 1234519944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12918759293691970719) 1977258724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (243706200482205857) 202437536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14162803832948849689) 1737343540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4462917753325216107) 278581638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9691056566908238059) 901992993 2147483647).mpr (by norm_num)
theorem First05Slot0Cell21 : (word 1335154022 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1607376544 1375086693 1234519944 1977258724 202437536 1737343540 278581638 901992993) = (word 937488984 524655308 1707883805 801803353 391448961 303252880 897342170 103318648) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9480977205626972307) 937488984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18056074888554052068) 524655308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2099177362157483393) 1707883805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12758869235097752678) 801803353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4509161515185828218) 391448961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15013383299061957739) 303252880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1644617508690194259) 897342170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12227562837178217786) 103318648 2147483647).mpr (by norm_num)
theorem First05Slot0Cell20 : (word 1657905827 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 937488984 524655308 1707883805 801803353 391448961 303252880 897342170 103318648) = (word 253820269 540063434 1480153626 1953517042 1550330681 1857141019 1057388693 137641622) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3751241335529722159) 253820269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15195753277811352726) 540063434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3796342311568979882) 1480153626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7092305990188953728) 1953517042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3566509467751848011) 1550330681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10245733239340755176) 1857141019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4214491526502069543) 1057388693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6882560027914974930) 137641622 2147483647).mpr (by norm_num)
theorem First05Slot0Cell19 : (word 789396116 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 253820269 540063434 1480153626 1953517042 1550330681 1857141019 1057388693 137641622) = (word 1518618243 363132482 864783318 636286934 632138098 581327414 115202912 132994927) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2873087920632050944) 1518618243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20941120789763676525) 363132482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1414278584126307860) 864783318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13178000335646074075) 636286934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (557726204114945892) 632138098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13781186800785891697) 581327414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2116543456495987009) 115202912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12383308626997584960) 132994927 2147483647).mpr (by norm_num)
theorem First05Slot0Cell18 : (word 1704554893 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1518618243 363132482 864783318 636286934 632138098 581327414 115202912 132994927) = (word 1373408159 305481384 184827968 1573622982 1208878472 2014169046 546105725 1232890517) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (921510256780563003) 1373408159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8862015747711098345) 305481384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3094945263213434780) 184827968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6105113888348971853) 1573622982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2568011545301169086) 1208878472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7228030381976422697) 2014169046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2276311449227673365) 546105725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5416567056674153600) 1232890517 2147483647).mpr (by norm_num)
theorem First05Slot0Cell17 : (word 32063236 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1373408159 305481384 184827968 1573622982 1208878472 2014169046 546105725 1232890517) = (word 1098534278 2062724782 79001749 1166036542 1547310733 118015383 311695524 190336415) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10435649818178089479) 1098534278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15928631461701677780) 2062724782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1247226079390495845) 79001749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12240694606253060212) 1166036542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3083917325216078978) 1547310733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13292426389918082772) 118015383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1373038521741205718) 311695524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10935755927144437110) 190336415 2147483647).mpr (by norm_num)
theorem First05Slot0Cell16 : (word 217336054 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1098534278 2062724782 79001749 1166036542 1547310733 118015383 311695524 190336415) = (word 191191981 959807994 507587406 981255265 1956012536 548720630 1667204036 1537722964) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2931133333343547353) 191191981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11564670855664997434) 959807994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2016913764141900426) 507587406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9421908932520711133) 981255265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-675176813087699599) 1956012536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10273188032627698632) 548720630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (912551771342860740) 1667204036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6653266953294937149) 1537722964 2147483647).mpr (by norm_num)
theorem First05Slot0Cell15 : (word 1760471597 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 191191981 959807994 507587406 981255265 1956012536 548720630 1667204036 1537722964) = (word 701803387 236092839 64789025 8566824 1856952365 289367657 856142749 796280217) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5396419446915167929) 701803387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21843436681588083142) 236092839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1625039783858405371) 64789025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11991137147532906685) 8566824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1349274150478150768) 1856952365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15942424010806110734) 289367657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2905401435860735280) 856142749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9834061572337766348) 796280217 2147483647).mpr (by norm_num)
theorem First05Slot0Cell14 : (word 533203834 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 701803387 236092839 64789025 8566824 1856952365 289367657 856142749 796280217) = (word 1811431404 1478884297 722117395 1067008272 1918476853 391145416 1734216226 1884572155) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (352083358088596487) 1811431404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10945059205548910864) 1478884297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3938802542694613756) 722117395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6787984185458014657) 1067008272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2703593140812477167) 1918476853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8540426493950756475) 391145416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3805280523161429295) 1734216226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4613661625810305119) 1884572155 2147483647).mpr (by norm_num)
theorem First05Slot0Cell13 : (word 133014768 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1811431404 1478884297 722117395 1067008272 1918476853 391145416 1734216226 1884572155) = (word 1811321411 670869848 416711965 1400005286 588200737 858026865 1556095148 1304595744) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4797805336220072106) 1811321411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25905802057199443428) 670869848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3701195182782018123) 416711965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14703559413429915615) 1400005286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (278812395945731670) 588200737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20774379091774774270) 858026865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4038318125436511947) 1556095148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11697674793977746079) 1304595744 2147483647).mpr (by norm_num)
theorem First05Slot0Cell12 : (word 1565980171 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1811321411 670869848 416711965 1400005286 588200737 858026865 1556095148 1304595744) = (word 929363977 563187044 1350904071 1878754291 1827465656 1736529364 1645206254 1505906011) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5540688697320673774) 929363977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20426075686526094885) 563187044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1041839067636593358) 1350904071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11580874812553982816) 1878754291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (37995118608707841) 1827465656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16468596903503260303) 1736529364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (900682124545236913) 1645206254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9909517141163831981) 1505906011 2147483647).mpr (by norm_num)
theorem First05Slot0Cell11 : (word 77463720 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 929363977 563187044 1350904071 1878754291 1827465656 1736529364 1645206254 1505906011) = (word 31812218 1427045862 1141216795 1052523410 1068575281 26591753 1915175462 1439861764) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7111407251800784661) 31812218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27773061616125576472) 1427045862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1504748578642441315) 1141216795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16145804901364622216) 1052523410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-968617161413911924) 1068575281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19942977161317474787) 26591753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2652768398375007371) 1915175462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14800073932078166618) 1439861764 2147483647).mpr (by norm_num)
theorem First05Slot0Cell10 : (word 1492791873 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 31812218 1427045862 1141216795 1052523410 1068575281 26591753 1915175462 1439861764) = (word 336369512 869027624 795906404 1412365759 1095237835 1585974296 2013201160 932138349) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3675095604233652385) 336369512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23775548575788097591) 869027624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1156618133823704387) 795906404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11104985843137597994) 1412365759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1732425104046055500) 1095237835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16901976878039451454) 1585974296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3214669161989237220) 2013201160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9649239594985411800) 932138349 2147483647).mpr (by norm_num)
theorem First05Slot0Cell9 : (word 2118207596 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 336369512 869027624 795906404 1412365759 1095237835 1585974296 2013201160 932138349) = (word 927419756 2115072313 1652040879 1770240521 1659168660 719120206 163288853 398624090) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4482505337010558173) 927419756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23757353493553957618) 2115072313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-71367011003581306) 1652040879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13553885014526104783) 1770240521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-483818097538325613) 1659168660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17349237361519831135) 719120206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1609763021231327540) 163288853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11541911320901734132) 398624090 2147483647).mpr (by norm_num)
theorem First05Slot0Cell8 : (word 1606828372 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 927419756 2115072313 1652040879 1770240521 1659168660 719120206 163288853 398624090) = (word 104957696 2102866136 1464733171 1307910044 1288682272 478409896 1344185906 1117264539) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3906912626605437012) 104957696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18924932559514203403) 2102866136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2144212092419998432) 1464733171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12912473737236871859) 1307910044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1938607190644466415) 1288682272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14195271883909528450) 478409896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2296357067409198342) 1344185906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11555689499390115289) 1117264539 2147483647).mpr (by norm_num)
theorem First05Slot0Cell7 : (word 1461888695 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 104957696 2102866136 1464733171 1307910044 1288682272 478409896 1344185906 1117264539) = (word 627886797 1173455870 1604096339 1469369780 1203893425 625343953 659588438 755266981) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4571303193408054560) 627886797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23541874414389194720) 1173455870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (582175119576921844) 1604096339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12922825059548437465) 1469369780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3043211824570218814) 1203893425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17257823159428958297) 625343953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2664873526214358177) 659588438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11210140544646749894) 755266981 2147483647).mpr (by norm_num)
theorem First05Slot0Cell6 : (word 1397279497 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 627886797 1173455870 1604096339 1469369780 1203893425 625343953 659588438 755266981) = (word 412267375 1236391550 1263617897 1003673261 622967892 1265074877 850405035 577755858) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3472982210750465721) 412267375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19123218113993847646) 1236391550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1838212489465822815) 1263617897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10905439903460558603) 1003673261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1251649242324321014) 622967892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13459136270283741305) 1265074877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2591237272074734983) 850405035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10390523893428960756) 577755858 2147483647).mpr (by norm_num)
theorem First05Slot0Cell5 : (word 864450934 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 412267375 1236391550 1263617897 1003673261 622967892 1265074877 850405035 577755858) = (word 773046735 325953664 1867738403 1465367696 2082098336 890752101 52266307 1387592336) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3244258380744779410) 773046735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16977288168354530613) 325953664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-349873348923527922) 1867738403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10412813462459924277) 1465367696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1661339825225673685) 2082098336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12851928371002694365) 890752101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1313023803792288992) 52266307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9290408016616138962) 1387592336 2147483647).mpr (by norm_num)
theorem First05Slot0Cell4 : (word 1141514301 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 773046735 325953664 1867738403 1465367696 2082098336 890752101 52266307 1387592336) = (word 1488383300 226839236 1133766793 505313765 685249857 1560489974 1846096313 1170532928) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6264281853476908138) 1488383300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19148356971020421203) 226839236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2958995536976476930) 1133766793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11431873513759318298) 505313765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2002675415940992354) 685249857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12885791710589493600) 1560489974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3441258369099601207) 1846096313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11829341302618612675) 1170532928 2147483647).mpr (by norm_num)
theorem First05Slot0Cell3 : (word 1808985432 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1488383300 226839236 1133766793 505313765 685249857 1560489974 1846096313 1170532928) = (word 1530737802 1924580593 650762407 1360964248 691344311 893661174 630442821 1872599292) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-425170976397182453) 1530737802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21931729457663210865) 1924580593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2291711389572415979) 650762407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11866779471853920377) 1360964248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2934781861697696411) 691344311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17062045964035100451) 893661174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3763933924185304920) 630442821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10028797578809881716) 1872599292 2147483647).mpr (by norm_num)
theorem First05Slot0Cell2 : (word 1101240727 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1530737802 1924580593 650762407 1360964248 691344311 893661174 630442821 1872599292) = (word 1711334551 844634882 16576027 1637472871 1645219032 2097073662 516990666 674595130) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11557853172235214579) 1711334551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19496729003726963592) 844634882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1913122305545438385) 16576027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12825387105960066855) 1637472871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6240676191233722185) 1645219032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17215865271070800251) 2097073662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-958353459295671916) 516990666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11126456871381321234) 674595130 2147483647).mpr (by norm_num)
theorem First05Slot0Cell1 : (word 1142904177 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1711334551 844634882 16576027 1637472871 1645219032 2097073662 516990666 674595130) = (word 1629558404 1546946024 289373575 6741068 1314670277 1699780849 2113126866 171394153) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7932803866686452557) 1629558404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15758622338415904473) 1546946024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (173636566536534644) 289373575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13616257487731263539) 6741068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1108326234571446157) 1314670277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13782457826608044081) 1699780849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-734477666877011733) 2113126866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11088534285357055497) 171394153 2147483647).mpr (by norm_num)
theorem First05Slot0Cell0 : (word 1156835774 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1629558404 1546946024 289373575 6741068 1314670277 1699780849 2113126866 171394153) = (word 572299233 1522176502 896141410 1997590981 581494432 379068774 160405251 1749217932) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4619971266460367129) 572299233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19780318745570243520) 1522176502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3551854196876941116) 896141410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13439940666315000859) 1997590981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5970083981104047903) 581494432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17401979840870457460) 379068774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4451290482173232330) 160405251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8369708928421107377) 1749217932 2147483647).mpr (by norm_num)
def First05Slot0Tail29 : List WideExact := []
theorem First05Slot0Horner29 : horner PinnedGamma First05Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First05Slot0Tail28 : List WideExact := (word 756712139 337560277 562533156 1980139316 0 0 0 0) :: First05Slot0Tail29
theorem First05Slot0Horner28 : horner PinnedGamma First05Slot0Tail28 = (word 756712139 337560277 562533156 1980139316 0 0 0 0) := by
  rw [First05Slot0Tail28]
  exact horner_step _ _ _ _ _ First05Slot0Horner29 First05Slot0Cell28
def First05Slot0Tail27 : List WideExact := (word 349930879 1941728663 702096769 1470432838 0 0 0 0) :: First05Slot0Tail28
theorem First05Slot0Horner27 : horner PinnedGamma First05Slot0Tail27 = (word 802802733 431116374 1164473094 1846506174 1923337260 641705262 67466791 298853898) := by
  rw [First05Slot0Tail27]
  exact horner_step _ _ _ _ _ First05Slot0Horner28 First05Slot0Cell27
def First05Slot0Tail26 : List WideExact := (word 1556009632 1536436282 45033511 2127041667 0 0 0 0) :: First05Slot0Tail27
theorem First05Slot0Horner26 : horner PinnedGamma First05Slot0Tail26 = (word 1887580899 1888382387 1498612017 1814671475 1628651753 1507121694 1827674933 1588937050) := by
  rw [First05Slot0Tail26]
  exact horner_step _ _ _ _ _ First05Slot0Horner27 First05Slot0Cell26
def First05Slot0Tail25 : List WideExact := (word 2106671933 0 0 0 0 0 0 0) :: First05Slot0Tail26
theorem First05Slot0Horner25 : horner PinnedGamma First05Slot0Tail25 = (word 1654233243 461781366 91211603 1127852887 1892994726 1730654189 1567478466 1746903695) := by
  rw [First05Slot0Tail25]
  exact horner_step _ _ _ _ _ First05Slot0Horner26 First05Slot0Cell25
def First05Slot0Tail24 : List WideExact := (word 854564091 0 0 0 0 0 0 0) :: First05Slot0Tail25
theorem First05Slot0Horner24 : horner PinnedGamma First05Slot0Tail24 = (word 232606611 84262499 952938564 1771062608 193386337 69633641 1948090836 1774910379) := by
  rw [First05Slot0Tail24]
  exact horner_step _ _ _ _ _ First05Slot0Horner25 First05Slot0Cell24
def First05Slot0Tail23 : List WideExact := (word 881873324 0 0 0 0 0 0 0) :: First05Slot0Tail24
theorem First05Slot0Horner23 : horner PinnedGamma First05Slot0Tail23 = (word 189782249 2026850783 1448514337 101165514 2022487371 1662119637 679485927 362205549) := by
  rw [First05Slot0Tail23]
  exact horner_step _ _ _ _ _ First05Slot0Horner24 First05Slot0Cell23
def First05Slot0Tail22 : List WideExact := (word 533831987 0 0 0 0 0 0 0) :: First05Slot0Tail23
theorem First05Slot0Horner22 : horner PinnedGamma First05Slot0Tail22 = (word 1607376544 1375086693 1234519944 1977258724 202437536 1737343540 278581638 901992993) := by
  rw [First05Slot0Tail22]
  exact horner_step _ _ _ _ _ First05Slot0Horner23 First05Slot0Cell22
def First05Slot0Tail21 : List WideExact := (word 1335154022 0 0 0 0 0 0 0) :: First05Slot0Tail22
theorem First05Slot0Horner21 : horner PinnedGamma First05Slot0Tail21 = (word 937488984 524655308 1707883805 801803353 391448961 303252880 897342170 103318648) := by
  rw [First05Slot0Tail21]
  exact horner_step _ _ _ _ _ First05Slot0Horner22 First05Slot0Cell21
def First05Slot0Tail20 : List WideExact := (word 1657905827 0 0 0 0 0 0 0) :: First05Slot0Tail21
theorem First05Slot0Horner20 : horner PinnedGamma First05Slot0Tail20 = (word 253820269 540063434 1480153626 1953517042 1550330681 1857141019 1057388693 137641622) := by
  rw [First05Slot0Tail20]
  exact horner_step _ _ _ _ _ First05Slot0Horner21 First05Slot0Cell20
def First05Slot0Tail19 : List WideExact := (word 789396116 0 0 0 0 0 0 0) :: First05Slot0Tail20
theorem First05Slot0Horner19 : horner PinnedGamma First05Slot0Tail19 = (word 1518618243 363132482 864783318 636286934 632138098 581327414 115202912 132994927) := by
  rw [First05Slot0Tail19]
  exact horner_step _ _ _ _ _ First05Slot0Horner20 First05Slot0Cell19
def First05Slot0Tail18 : List WideExact := (word 1704554893 0 0 0 0 0 0 0) :: First05Slot0Tail19
theorem First05Slot0Horner18 : horner PinnedGamma First05Slot0Tail18 = (word 1373408159 305481384 184827968 1573622982 1208878472 2014169046 546105725 1232890517) := by
  rw [First05Slot0Tail18]
  exact horner_step _ _ _ _ _ First05Slot0Horner19 First05Slot0Cell18
def First05Slot0Tail17 : List WideExact := (word 32063236 0 0 0 0 0 0 0) :: First05Slot0Tail18
theorem First05Slot0Horner17 : horner PinnedGamma First05Slot0Tail17 = (word 1098534278 2062724782 79001749 1166036542 1547310733 118015383 311695524 190336415) := by
  rw [First05Slot0Tail17]
  exact horner_step _ _ _ _ _ First05Slot0Horner18 First05Slot0Cell17
def First05Slot0Tail16 : List WideExact := (word 217336054 0 0 0 0 0 0 0) :: First05Slot0Tail17
theorem First05Slot0Horner16 : horner PinnedGamma First05Slot0Tail16 = (word 191191981 959807994 507587406 981255265 1956012536 548720630 1667204036 1537722964) := by
  rw [First05Slot0Tail16]
  exact horner_step _ _ _ _ _ First05Slot0Horner17 First05Slot0Cell16
def First05Slot0Tail15 : List WideExact := (word 1760471597 0 0 0 0 0 0 0) :: First05Slot0Tail16
theorem First05Slot0Horner15 : horner PinnedGamma First05Slot0Tail15 = (word 701803387 236092839 64789025 8566824 1856952365 289367657 856142749 796280217) := by
  rw [First05Slot0Tail15]
  exact horner_step _ _ _ _ _ First05Slot0Horner16 First05Slot0Cell15
def First05Slot0Tail14 : List WideExact := (word 533203834 0 0 0 0 0 0 0) :: First05Slot0Tail15
theorem First05Slot0Horner14 : horner PinnedGamma First05Slot0Tail14 = (word 1811431404 1478884297 722117395 1067008272 1918476853 391145416 1734216226 1884572155) := by
  rw [First05Slot0Tail14]
  exact horner_step _ _ _ _ _ First05Slot0Horner15 First05Slot0Cell14
def First05Slot0Tail13 : List WideExact := (word 133014768 0 0 0 0 0 0 0) :: First05Slot0Tail14
theorem First05Slot0Horner13 : horner PinnedGamma First05Slot0Tail13 = (word 1811321411 670869848 416711965 1400005286 588200737 858026865 1556095148 1304595744) := by
  rw [First05Slot0Tail13]
  exact horner_step _ _ _ _ _ First05Slot0Horner14 First05Slot0Cell13
def First05Slot0Tail12 : List WideExact := (word 1565980171 0 0 0 0 0 0 0) :: First05Slot0Tail13
theorem First05Slot0Horner12 : horner PinnedGamma First05Slot0Tail12 = (word 929363977 563187044 1350904071 1878754291 1827465656 1736529364 1645206254 1505906011) := by
  rw [First05Slot0Tail12]
  exact horner_step _ _ _ _ _ First05Slot0Horner13 First05Slot0Cell12
def First05Slot0Tail11 : List WideExact := (word 77463720 0 0 0 0 0 0 0) :: First05Slot0Tail12
theorem First05Slot0Horner11 : horner PinnedGamma First05Slot0Tail11 = (word 31812218 1427045862 1141216795 1052523410 1068575281 26591753 1915175462 1439861764) := by
  rw [First05Slot0Tail11]
  exact horner_step _ _ _ _ _ First05Slot0Horner12 First05Slot0Cell11
def First05Slot0Tail10 : List WideExact := (word 1492791873 0 0 0 0 0 0 0) :: First05Slot0Tail11
theorem First05Slot0Horner10 : horner PinnedGamma First05Slot0Tail10 = (word 336369512 869027624 795906404 1412365759 1095237835 1585974296 2013201160 932138349) := by
  rw [First05Slot0Tail10]
  exact horner_step _ _ _ _ _ First05Slot0Horner11 First05Slot0Cell10
def First05Slot0Tail9 : List WideExact := (word 2118207596 0 0 0 0 0 0 0) :: First05Slot0Tail10
theorem First05Slot0Horner9 : horner PinnedGamma First05Slot0Tail9 = (word 927419756 2115072313 1652040879 1770240521 1659168660 719120206 163288853 398624090) := by
  rw [First05Slot0Tail9]
  exact horner_step _ _ _ _ _ First05Slot0Horner10 First05Slot0Cell9
def First05Slot0Tail8 : List WideExact := (word 1606828372 0 0 0 0 0 0 0) :: First05Slot0Tail9
theorem First05Slot0Horner8 : horner PinnedGamma First05Slot0Tail8 = (word 104957696 2102866136 1464733171 1307910044 1288682272 478409896 1344185906 1117264539) := by
  rw [First05Slot0Tail8]
  exact horner_step _ _ _ _ _ First05Slot0Horner9 First05Slot0Cell8
def First05Slot0Tail7 : List WideExact := (word 1461888695 0 0 0 0 0 0 0) :: First05Slot0Tail8
theorem First05Slot0Horner7 : horner PinnedGamma First05Slot0Tail7 = (word 627886797 1173455870 1604096339 1469369780 1203893425 625343953 659588438 755266981) := by
  rw [First05Slot0Tail7]
  exact horner_step _ _ _ _ _ First05Slot0Horner8 First05Slot0Cell7
def First05Slot0Tail6 : List WideExact := (word 1397279497 0 0 0 0 0 0 0) :: First05Slot0Tail7
theorem First05Slot0Horner6 : horner PinnedGamma First05Slot0Tail6 = (word 412267375 1236391550 1263617897 1003673261 622967892 1265074877 850405035 577755858) := by
  rw [First05Slot0Tail6]
  exact horner_step _ _ _ _ _ First05Slot0Horner7 First05Slot0Cell6
def First05Slot0Tail5 : List WideExact := (word 864450934 0 0 0 0 0 0 0) :: First05Slot0Tail6
theorem First05Slot0Horner5 : horner PinnedGamma First05Slot0Tail5 = (word 773046735 325953664 1867738403 1465367696 2082098336 890752101 52266307 1387592336) := by
  rw [First05Slot0Tail5]
  exact horner_step _ _ _ _ _ First05Slot0Horner6 First05Slot0Cell5
def First05Slot0Tail4 : List WideExact := (word 1141514301 0 0 0 0 0 0 0) :: First05Slot0Tail5
theorem First05Slot0Horner4 : horner PinnedGamma First05Slot0Tail4 = (word 1488383300 226839236 1133766793 505313765 685249857 1560489974 1846096313 1170532928) := by
  rw [First05Slot0Tail4]
  exact horner_step _ _ _ _ _ First05Slot0Horner5 First05Slot0Cell4
def First05Slot0Tail3 : List WideExact := (word 1808985432 0 0 0 0 0 0 0) :: First05Slot0Tail4
theorem First05Slot0Horner3 : horner PinnedGamma First05Slot0Tail3 = (word 1530737802 1924580593 650762407 1360964248 691344311 893661174 630442821 1872599292) := by
  rw [First05Slot0Tail3]
  exact horner_step _ _ _ _ _ First05Slot0Horner4 First05Slot0Cell3
def First05Slot0Tail2 : List WideExact := (word 1101240727 0 0 0 0 0 0 0) :: First05Slot0Tail3
theorem First05Slot0Horner2 : horner PinnedGamma First05Slot0Tail2 = (word 1711334551 844634882 16576027 1637472871 1645219032 2097073662 516990666 674595130) := by
  rw [First05Slot0Tail2]
  exact horner_step _ _ _ _ _ First05Slot0Horner3 First05Slot0Cell2
def First05Slot0Tail1 : List WideExact := (word 1142904177 0 0 0 0 0 0 0) :: First05Slot0Tail2
theorem First05Slot0Horner1 : horner PinnedGamma First05Slot0Tail1 = (word 1629558404 1546946024 289373575 6741068 1314670277 1699780849 2113126866 171394153) := by
  rw [First05Slot0Tail1]
  exact horner_step _ _ _ _ _ First05Slot0Horner2 First05Slot0Cell1
def First05Slot0Tail0 : List WideExact := (word 1156835774 0 0 0 0 0 0 0) :: First05Slot0Tail1
theorem First05Slot0Horner0 : horner PinnedGamma First05Slot0Tail0 = (word 572299233 1522176502 896141410 1997590981 581494432 379068774 160405251 1749217932) := by
  rw [First05Slot0Tail0]
  exact horner_step _ _ _ _ _ First05Slot0Horner1 First05Slot0Cell0
theorem First05Slot0Spine : List.ofFn First05Slot0 = First05Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First05Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨79656,by omega⟩ : Fin 262144) 0) = (word 572299233 1522176502 896141410 1997590981 581494432 379068774 160405251 1749217932) := by
  rw [first_batched_horner,First05Word0,First05Slot0Spine,First05Slot0Horner0]
#print axioms First05Slot0Actual
end AspisRefine.PinnedArithmetic
