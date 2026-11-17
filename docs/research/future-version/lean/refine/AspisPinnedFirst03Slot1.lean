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
theorem First03Slot1Cell28 : (word 2062439985 2101159045 399280971 2059409907 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 2062439985 2101159045 399280971 2059409907 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First03Slot1Cell27 : (word 344339513 1972355954 653749447 79855231 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2062439985 2101159045 399280971 2059409907 0 0 0 0) = (word 1347856083 1324219569 164170103 1302117957 178112820 115442356 1501246407 1763520771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5150813012872044257) 1347856083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10931133963649391574) 1324219569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (245108633966964597) 164170103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8517684718201926661) 1302117957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2006667023759703230) 178112820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10258340708216184230) 115442356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1834526251563988072) 1501246407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7308935372132586756) 1763520771 2147483647).mpr (by norm_num)
theorem First03Slot1Cell26 : (word 439485074 1216486166 545920988 2130553832 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1347856083 1324219569 164170103 1302117957 178112820 115442356 1501246407 1763520771) = (word 1368097010 223668524 44527516 486006375 1418083615 516721814 1000630091 1604552237) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8715525490507314824) 1368097010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19285816847358423212) 223668524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1066023457990509316) 44527516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10088818536323645538) 486006375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3676653480131268903) 1418083615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16091479390682854931) 516721814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-561205177529925231) 1000630091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8577866161005141637) 1604552237 2147483647).mpr (by norm_num)
theorem First03Slot1Cell25 : (word 445088367 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1368097010 223668524 44527516 486006375 1418083615 516721814 1000630091 1604552237) = (word 141544349 855447748 815624236 1672980293 2006954615 1417224674 2021201069 1090493774) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5046830520155787557) 141544349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14873312600701786813) 855447748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2177592637709399613) 815624236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8852419714107010460) 1672980293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27546973042898641) 2006954615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12354525816914244180) 1417224674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2089122950530529323) 2021201069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7064452980395452464) 1090493774 2147483647).mpr (by norm_num)
theorem First03Slot1Cell24 : (word 1296282259 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 141544349 855447748 815624236 1672980293 2006954615 1417224674 2021201069 1090493774) = (word 408271732 2131719336 803977874 517230588 1928852535 873962205 1505498754 700712274) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5198617676978576915) 408271732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26016659042873899398) 2131719336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1307054212322200783) 803977874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14980316775576158847) 517230588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-392919901232180901) 1928852535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18265370449026242445) 873962205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2631574965604949896) 1505498754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12791119154417346332) 700712274 2147483647).mpr (by norm_num)
theorem First03Slot1Cell23 : (word 86260422 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 408271732 2131719336 803977874 517230588 1928852535 873962205 1505498754 700712274) = (word 261089151 1281765744 334559774 919701132 1092965811 1565782617 1122691438 1889077317) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-433927754554333828) 261089151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20900983138056390290) 1281765744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2357339236832842502) 334559774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13239349517760481806) 919701132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526196085166341273) 1092965811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16583135840600698359) 1565782617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4021628805516592447) 1122691438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9512511637862650469) 1889077317 2147483647).mpr (by norm_num)
theorem First03Slot1Cell22 : (word 838768012 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 261089151 1281765744 334559774 919701132 1092965811 1565782617 1122691438 1889077317) = (word 1110071622 1252317227 1588488961 1535201317 261270013 206011664 1508538409 1063391421) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11503611038743106594) 1110071622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19299471485717568007) 1252317227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3220410917626785704) 1588488961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12554443024010879311) 1535201317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6355132636449040149) 261270013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15974248741266235356) 206011664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-845656439234807740) 1508538409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10601590805923707749) 1063391421 2147483647).mpr (by norm_num)
theorem First03Slot1Cell21 : (word 1095595796 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1110071622 1252317227 1588488961 1535201317 261270013 206011664 1508538409 1063391421) = (word 949648777 245562467 239360069 1100680955 1087823726 1504051589 983512164 237429397) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2845398563409345696) 949648777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22958557738278887199) 245562467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1555939607870487196) 239360069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10918796641956550549) 1100680955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-511004098619390343) 1087823726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16697624311941447634) 1504051589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2518767956196214827) 983512164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10382005424608922808) 237429397 2147483647).mpr (by norm_num)
theorem First03Slot1Cell20 : (word 424985385 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 949648777 245562467 239360069 1100680955 1087823726 1504051589 983512164 237429397) = (word 313943541 1430229814 1635115884 675442375 2074941894 2054353920 1200353467 2079569386) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2232858207692271775) 313943541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13572326877897057390) 1430229814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1208090107193451602) 1635115884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9621659853092318580) 675442375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1724641449658468673) 2074941894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10471860905335056377) 2054353920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (920938396744697740) 1200353467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7870054718205303750) 2079569386 2147483647).mpr (by norm_num)
theorem First03Slot1Cell19 : (word 250581197 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 313943541 1430229814 1635115884 675442375 2074941894 2054353920 1200353467 2079569386) = (word 1064679739 1057898557 1782959342 1943411609 1284860551 572153788 153856416 1507316156) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8226466642456327964) 1064679739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26462255292892880447) 1057898557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-244416545285047286) 1782959342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16478868902109295532) 1943411609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4305272708107323400) 1284860551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20474372190029165993) 572153788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3280979170919376711) 153856416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14290555970579025880) 1507316156 2147483647).mpr (by norm_num)
theorem First03Slot1Cell18 : (word 714326219 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1064679739 1057898557 1782959342 1943411609 1284860551 572153788 153856416 1507316156) = (word 1900326606 167999514 1573065739 271534788 1932745107 484281509 872027684 1254745224) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8995065600968591404) 1900326606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20453862284129601876) 167999514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1010884005915283648) 1573065739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11875788671469796609) 271534788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4414885577086926934) 1932745107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14696759244484692813) 484281509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1426161062123969096) 872027684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12345031729271351967) 1254745224 2147483647).mpr (by norm_num)
theorem First03Slot1Cell17 : (word 205514914 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1900326606 167999514 1573065739 271534788 1932745107 484281509 872027684 1254745224) = (word 1956457644 1424468170 433437776 1147694645 1974719263 39350200 1674896193 1159493559) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2151594813125110914) 1956457644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19298996838316640775) 1424468170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6943464101106250927) 433437776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10437194209058862216) 1147694645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4747600178816358580) 1974719263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14471554184462064638) 39350200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6967635856155794294) 1674896193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9032144286458263798) 1159493559 2147483647).mpr (by norm_num)
theorem First03Slot1Cell16 : (word 22412266 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1956457644 1424468170 433437776 1147694645 1974719263 39350200 1674896193 1159493559) = (word 705622548 509704431 400243392 290403774 1541710877 573282707 2092619620 1497427637) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1284203122940198412) 705622548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22733201178289003741) 509704431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5307810293454796817) 400243392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13147294628420390942) 290403774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2990986285593683905) 1541710877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18140781953709348714) 573282707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4405548206251018723) 2092619620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9860106370673846706) 1497427637 2147483647).mpr (by norm_num)
theorem First03Slot1Cell15 : (word 1879160866 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 705622548 509704431 400243392 290403774 1541710877 573282707 2092619620 1497427637) = (word 610019924 1261217367 1137825841 32421350 751813644 331547424 2132282560 1415222506) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1327926618085677369) 610019924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21103022009465612520) 1261217367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2932956844641611461) 1137825841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10733668092929599838) 32421350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1979054407226080525) 751813644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16006659616859282146) 331547424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4262351795537983488) 2132282560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8124703966204860029) 1415222506 2147483647).mpr (by norm_num)
theorem First03Slot1Cell14 : (word 670561434 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 610019924 1261217367 1137825841 32421350 751813644 331547424 2132282560 1415222506) = (word 1975582006 926722471 1473940188 338224992 1527324957 1299335013 227014899 1044046481) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (655915011839651522) 1975582006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22469194690957110934) 926722471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2262205946485840439) 1473940188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10409374910517205173) 338224992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1272068444555741720) 1527324957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17271309054610915130) 1299335013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4819573005598513336) 227014899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8055118185636549616) 1044046481 2147483647).mpr (by norm_num)
theorem First03Slot1Cell13 : (word 1795311800 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1975582006 926722471 1473940188 338224992 1527324957 1299335013 227014899 1044046481) = (word 960575408 1572563337 548734479 929720445 749234193 1075441822 1166760021 400958825) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1150082710116693004) 960575408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16517944963003341483) 1572563337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3768460720847224816) 548734479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11530157907209598317) 929720445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1453248673400124449) 749234193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14093043448784410601) 1075441822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4254060059563683369) 1166760021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9723433180920610683) 400958825 2147483647).mpr (by norm_num)
theorem First03Slot1Cell12 : (word 1879758236 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 960575408 1572563337 548734479 929720445 749234193 1075441822 1166760021 400958825) = (word 1778896112 645992129 936408397 1315035357 988768716 2116691626 203381227 385044069) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2055966095573495428) 1778896112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16460285915213050133) 645992129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (480969136658642826) 936408397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10894487561078561645) 1315035357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (35098742150792591) 988768716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13680569331521674242) 2116691626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1181201660586125469) 203381227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8347812045625788604) 385044069 2147483647).mpr (by norm_num)
theorem First03Slot1Cell11 : (word 116705199 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1778896112 645992129 936408397 1315035357 988768716 2116691626 203381227 385044069) = (word 312623415 1413190611 427352978 755406131 656367506 2031489289 1243583906 203592054) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4369379236290981952) 312623415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14560269804047606612) 1413190611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (792639111490492781) 427352978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11908553310992283880) 755406131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (133956190855466670) 656367506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12346313017576143994) 2031489289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (514254250878539418) 1243583906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10511139296363441780) 203592054 2147483647).mpr (by norm_num)
theorem First03Slot1Cell10 : (word 1768722213 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 312623415 1413190611 427352978 755406131 656367506 2031489289 1243583906 203592054) = (word 1510657395 455525409 48314087 573236887 1104971121 1909355475 336844841 476742256) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2935007944426567218) 1510657395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15561009930054870002) 455525409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1736395106571580620) 48314087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11437021626982070639) 573236887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-966296085889910839) 1104971121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13008979436731373586) 1909355475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (52712125346172253) 336844841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8668995465956398986) 476742256 2147483647).mpr (by norm_num)
theorem First03Slot1Cell9 : (word 1923173262 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1510657395 455525409 48314087 573236887 1104971121 1909355475 336844841 476742256) = (word 1491932712 2103206661 1700396980 169077553 761843057 453609000 926193964 567359004) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3785277877994579325) 1491932712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10135633520384172299) 2103206661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (484093726129016409) 1700396980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9630256523830154397) 169077553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (530363543140194247) 761843057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9831774568483033188) 453609000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226475142462268746) 926193964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7352211530110245693) 567359004 2147483647).mpr (by norm_num)
theorem First03Slot1Cell8 : (word 1482263684 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1491932712 2103206661 1700396980 169077553 761843057 453609000 926193964 567359004) = (word 896331403 1372727584 827265629 1398795492 94963124 475806109 69623746 1543824002) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3140156093263824866) 896331403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18413670421736794556) 1372727584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3593336279423705535) 827265629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10709081921241174617) 1398795492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2106773234810584963) 94963124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15419085690782418974) 475806109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4991688897715653259) 69623746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8227509366487050790) 1543824002 2147483647).mpr (by norm_num)
theorem First03Slot1Cell7 : (word 194065133 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 896331403 1372727584 827265629 1398795492 94963124 475806109 69623746 1543824002) = (word 267355464 1554622976 199582330 740555878 2069765942 293705830 46117668 819588591) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11319193581444711815) 267355464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13760772201588031276) 1554622976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2838970509948781631) 199582330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8510332169572216923) 740555878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7215532725294100278) 2069765942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11609097358885388111) 293705830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1958992655000064506) 46117668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8624537173212325939) 819588591 2147483647).mpr (by norm_num)
theorem First03Slot1Cell6 : (word 1754612444 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 267355464 1554622976 199582330 740555878 2069765942 293705830 46117668 819588591) = (word 1993483968 1544603189 714076961 2020315686 226508283 972826381 358122855 236673391) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5569294200636809755) 1993483968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10815023231780743563) 1544603189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1152090896764099071) 714076961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8723209806712500209) 2020315686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3009444339563126439) 226508283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8960896383796455290) 972826381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1234127930671989702) 358122855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6630137670499918659) 236673391 2147483647).mpr (by norm_num)
theorem First03Slot1Cell5 : (word 1770513597 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1993483968 1544603189 714076961 2020315686 226508283 972826381 358122855 236673391) = (word 849865513 923078890 387797656 297139743 1745128284 324260817 1627884814 1520399696) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5560073772436119951) 849865513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14907521764010541256) 923078890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31207453936817297) 387797656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10929649551058544997) 297139743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1393585270180114380) 1745128284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12823910230750689020) 324260817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1153741385928712086) 1627884814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9719066428662699638) 1520399696 2147483647).mpr (by norm_num)
theorem First03Slot1Cell4 : (word 1491943168 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 849865513 923078890 387797656 297139743 1745128284 324260817 1627884814 1520399696) = (word 1285628583 1122710029 942800203 772686588 998132508 511824040 1753852351 1168226757) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2223773500490252521) 1285628583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19506297164638887473) 1122710029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3067255087988462794) 942800203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10613833730163634148) 772686588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (921878085994280100) 998132508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15339498495161671533) 511824040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4044825409106572080) 1753852351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7896107327474401845) 1168226757 2147483647).mpr (by norm_num)
theorem First03Slot1Cell3 : (word 376303014 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1285628583 1122710029 942800203 772686588 998132508 511824040 1753852351 1168226757) = (word 332897616 1555705070 1816676981 1403735603 1978388501 555095222 1668856659 1445989245) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1048867745569684319) 332897616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21933500534302656476) 1555705070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2835521773487043174) 1816676981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11541502183322419205) 1403735603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1614787146937929568) 1978388501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17035723150681177294) 555095222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3749254693380467908) 1668856659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9325922270152450482) 1445989245 2147483647).mpr (by norm_num)
theorem First03Slot1Cell2 : (word 756967886 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 332897616 1555705070 1816676981 1403735603 1978388501 555095222 1668856659 1445989245) = (word 606197122 654943919 526155132 2135646015 159086334 1986873223 168061779 1068155669) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3589134653220443286) 606197122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28145074341429305004) 654943919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2945836884008963944) 526155132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14763793358346538896) 2135646015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1007375640821674852) 159086334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19764561395796516805) 1986873223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4876943696889095786) 168061779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13147525462215358867) 1068155669 2147483647).mpr (by norm_num)
theorem First03Slot1Cell1 : (word 1143105067 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 606197122 654943919 526155132 2135646015 159086334 1986873223 168061779 1068155669) = (word 936889138 967546291 1957950409 1297464831 1336770953 2009308212 1962096686 606557789) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14061438255629315483) 936889138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14152148383394858430) 967546291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5058641455059582209) 1957950409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10705203499101368899) 1297464831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7524094077055047439) 1336770953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11296764132788225522) 2009308212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4345427026676591129) 1962096686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10974098187220921866) 606557789 2147483647).mpr (by norm_num)
theorem First03Slot1Cell0 : (word 1670365361 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 936889138 967546291 1957950409 1297464831 1336770953 2009308212 1962096686 606557789) = (word 544075656 429351259 142619977 1043920646 1465713009 1777566297 30410999 666367243) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (517416750561720306) 544075656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27896946688990619370) 429351259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2841518750893736137) 142619977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15935754328932523712) 1043920646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2933372224141403251) 1465713009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20112668365916891059) 1777566297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4784001819985029208) 30410999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13883174200881058374) 666367243 2147483647).mpr (by norm_num)
def First03Slot1Tail29 : List WideExact := []
theorem First03Slot1Horner29 : horner PinnedGamma First03Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First03Slot1Tail28 : List WideExact := (word 2062439985 2101159045 399280971 2059409907 0 0 0 0) :: First03Slot1Tail29
theorem First03Slot1Horner28 : horner PinnedGamma First03Slot1Tail28 = (word 2062439985 2101159045 399280971 2059409907 0 0 0 0) := by
  rw [First03Slot1Tail28]
  exact horner_step _ _ _ _ _ First03Slot1Horner29 First03Slot1Cell28
def First03Slot1Tail27 : List WideExact := (word 344339513 1972355954 653749447 79855231 0 0 0 0) :: First03Slot1Tail28
theorem First03Slot1Horner27 : horner PinnedGamma First03Slot1Tail27 = (word 1347856083 1324219569 164170103 1302117957 178112820 115442356 1501246407 1763520771) := by
  rw [First03Slot1Tail27]
  exact horner_step _ _ _ _ _ First03Slot1Horner28 First03Slot1Cell27
def First03Slot1Tail26 : List WideExact := (word 439485074 1216486166 545920988 2130553832 0 0 0 0) :: First03Slot1Tail27
theorem First03Slot1Horner26 : horner PinnedGamma First03Slot1Tail26 = (word 1368097010 223668524 44527516 486006375 1418083615 516721814 1000630091 1604552237) := by
  rw [First03Slot1Tail26]
  exact horner_step _ _ _ _ _ First03Slot1Horner27 First03Slot1Cell26
def First03Slot1Tail25 : List WideExact := (word 445088367 0 0 0 0 0 0 0) :: First03Slot1Tail26
theorem First03Slot1Horner25 : horner PinnedGamma First03Slot1Tail25 = (word 141544349 855447748 815624236 1672980293 2006954615 1417224674 2021201069 1090493774) := by
  rw [First03Slot1Tail25]
  exact horner_step _ _ _ _ _ First03Slot1Horner26 First03Slot1Cell25
def First03Slot1Tail24 : List WideExact := (word 1296282259 0 0 0 0 0 0 0) :: First03Slot1Tail25
theorem First03Slot1Horner24 : horner PinnedGamma First03Slot1Tail24 = (word 408271732 2131719336 803977874 517230588 1928852535 873962205 1505498754 700712274) := by
  rw [First03Slot1Tail24]
  exact horner_step _ _ _ _ _ First03Slot1Horner25 First03Slot1Cell24
def First03Slot1Tail23 : List WideExact := (word 86260422 0 0 0 0 0 0 0) :: First03Slot1Tail24
theorem First03Slot1Horner23 : horner PinnedGamma First03Slot1Tail23 = (word 261089151 1281765744 334559774 919701132 1092965811 1565782617 1122691438 1889077317) := by
  rw [First03Slot1Tail23]
  exact horner_step _ _ _ _ _ First03Slot1Horner24 First03Slot1Cell23
def First03Slot1Tail22 : List WideExact := (word 838768012 0 0 0 0 0 0 0) :: First03Slot1Tail23
theorem First03Slot1Horner22 : horner PinnedGamma First03Slot1Tail22 = (word 1110071622 1252317227 1588488961 1535201317 261270013 206011664 1508538409 1063391421) := by
  rw [First03Slot1Tail22]
  exact horner_step _ _ _ _ _ First03Slot1Horner23 First03Slot1Cell22
def First03Slot1Tail21 : List WideExact := (word 1095595796 0 0 0 0 0 0 0) :: First03Slot1Tail22
theorem First03Slot1Horner21 : horner PinnedGamma First03Slot1Tail21 = (word 949648777 245562467 239360069 1100680955 1087823726 1504051589 983512164 237429397) := by
  rw [First03Slot1Tail21]
  exact horner_step _ _ _ _ _ First03Slot1Horner22 First03Slot1Cell21
def First03Slot1Tail20 : List WideExact := (word 424985385 0 0 0 0 0 0 0) :: First03Slot1Tail21
theorem First03Slot1Horner20 : horner PinnedGamma First03Slot1Tail20 = (word 313943541 1430229814 1635115884 675442375 2074941894 2054353920 1200353467 2079569386) := by
  rw [First03Slot1Tail20]
  exact horner_step _ _ _ _ _ First03Slot1Horner21 First03Slot1Cell20
def First03Slot1Tail19 : List WideExact := (word 250581197 0 0 0 0 0 0 0) :: First03Slot1Tail20
theorem First03Slot1Horner19 : horner PinnedGamma First03Slot1Tail19 = (word 1064679739 1057898557 1782959342 1943411609 1284860551 572153788 153856416 1507316156) := by
  rw [First03Slot1Tail19]
  exact horner_step _ _ _ _ _ First03Slot1Horner20 First03Slot1Cell19
def First03Slot1Tail18 : List WideExact := (word 714326219 0 0 0 0 0 0 0) :: First03Slot1Tail19
theorem First03Slot1Horner18 : horner PinnedGamma First03Slot1Tail18 = (word 1900326606 167999514 1573065739 271534788 1932745107 484281509 872027684 1254745224) := by
  rw [First03Slot1Tail18]
  exact horner_step _ _ _ _ _ First03Slot1Horner19 First03Slot1Cell18
def First03Slot1Tail17 : List WideExact := (word 205514914 0 0 0 0 0 0 0) :: First03Slot1Tail18
theorem First03Slot1Horner17 : horner PinnedGamma First03Slot1Tail17 = (word 1956457644 1424468170 433437776 1147694645 1974719263 39350200 1674896193 1159493559) := by
  rw [First03Slot1Tail17]
  exact horner_step _ _ _ _ _ First03Slot1Horner18 First03Slot1Cell17
def First03Slot1Tail16 : List WideExact := (word 22412266 0 0 0 0 0 0 0) :: First03Slot1Tail17
theorem First03Slot1Horner16 : horner PinnedGamma First03Slot1Tail16 = (word 705622548 509704431 400243392 290403774 1541710877 573282707 2092619620 1497427637) := by
  rw [First03Slot1Tail16]
  exact horner_step _ _ _ _ _ First03Slot1Horner17 First03Slot1Cell16
def First03Slot1Tail15 : List WideExact := (word 1879160866 0 0 0 0 0 0 0) :: First03Slot1Tail16
theorem First03Slot1Horner15 : horner PinnedGamma First03Slot1Tail15 = (word 610019924 1261217367 1137825841 32421350 751813644 331547424 2132282560 1415222506) := by
  rw [First03Slot1Tail15]
  exact horner_step _ _ _ _ _ First03Slot1Horner16 First03Slot1Cell15
def First03Slot1Tail14 : List WideExact := (word 670561434 0 0 0 0 0 0 0) :: First03Slot1Tail15
theorem First03Slot1Horner14 : horner PinnedGamma First03Slot1Tail14 = (word 1975582006 926722471 1473940188 338224992 1527324957 1299335013 227014899 1044046481) := by
  rw [First03Slot1Tail14]
  exact horner_step _ _ _ _ _ First03Slot1Horner15 First03Slot1Cell14
def First03Slot1Tail13 : List WideExact := (word 1795311800 0 0 0 0 0 0 0) :: First03Slot1Tail14
theorem First03Slot1Horner13 : horner PinnedGamma First03Slot1Tail13 = (word 960575408 1572563337 548734479 929720445 749234193 1075441822 1166760021 400958825) := by
  rw [First03Slot1Tail13]
  exact horner_step _ _ _ _ _ First03Slot1Horner14 First03Slot1Cell13
def First03Slot1Tail12 : List WideExact := (word 1879758236 0 0 0 0 0 0 0) :: First03Slot1Tail13
theorem First03Slot1Horner12 : horner PinnedGamma First03Slot1Tail12 = (word 1778896112 645992129 936408397 1315035357 988768716 2116691626 203381227 385044069) := by
  rw [First03Slot1Tail12]
  exact horner_step _ _ _ _ _ First03Slot1Horner13 First03Slot1Cell12
def First03Slot1Tail11 : List WideExact := (word 116705199 0 0 0 0 0 0 0) :: First03Slot1Tail12
theorem First03Slot1Horner11 : horner PinnedGamma First03Slot1Tail11 = (word 312623415 1413190611 427352978 755406131 656367506 2031489289 1243583906 203592054) := by
  rw [First03Slot1Tail11]
  exact horner_step _ _ _ _ _ First03Slot1Horner12 First03Slot1Cell11
def First03Slot1Tail10 : List WideExact := (word 1768722213 0 0 0 0 0 0 0) :: First03Slot1Tail11
theorem First03Slot1Horner10 : horner PinnedGamma First03Slot1Tail10 = (word 1510657395 455525409 48314087 573236887 1104971121 1909355475 336844841 476742256) := by
  rw [First03Slot1Tail10]
  exact horner_step _ _ _ _ _ First03Slot1Horner11 First03Slot1Cell10
def First03Slot1Tail9 : List WideExact := (word 1923173262 0 0 0 0 0 0 0) :: First03Slot1Tail10
theorem First03Slot1Horner9 : horner PinnedGamma First03Slot1Tail9 = (word 1491932712 2103206661 1700396980 169077553 761843057 453609000 926193964 567359004) := by
  rw [First03Slot1Tail9]
  exact horner_step _ _ _ _ _ First03Slot1Horner10 First03Slot1Cell9
def First03Slot1Tail8 : List WideExact := (word 1482263684 0 0 0 0 0 0 0) :: First03Slot1Tail9
theorem First03Slot1Horner8 : horner PinnedGamma First03Slot1Tail8 = (word 896331403 1372727584 827265629 1398795492 94963124 475806109 69623746 1543824002) := by
  rw [First03Slot1Tail8]
  exact horner_step _ _ _ _ _ First03Slot1Horner9 First03Slot1Cell8
def First03Slot1Tail7 : List WideExact := (word 194065133 0 0 0 0 0 0 0) :: First03Slot1Tail8
theorem First03Slot1Horner7 : horner PinnedGamma First03Slot1Tail7 = (word 267355464 1554622976 199582330 740555878 2069765942 293705830 46117668 819588591) := by
  rw [First03Slot1Tail7]
  exact horner_step _ _ _ _ _ First03Slot1Horner8 First03Slot1Cell7
def First03Slot1Tail6 : List WideExact := (word 1754612444 0 0 0 0 0 0 0) :: First03Slot1Tail7
theorem First03Slot1Horner6 : horner PinnedGamma First03Slot1Tail6 = (word 1993483968 1544603189 714076961 2020315686 226508283 972826381 358122855 236673391) := by
  rw [First03Slot1Tail6]
  exact horner_step _ _ _ _ _ First03Slot1Horner7 First03Slot1Cell6
def First03Slot1Tail5 : List WideExact := (word 1770513597 0 0 0 0 0 0 0) :: First03Slot1Tail6
theorem First03Slot1Horner5 : horner PinnedGamma First03Slot1Tail5 = (word 849865513 923078890 387797656 297139743 1745128284 324260817 1627884814 1520399696) := by
  rw [First03Slot1Tail5]
  exact horner_step _ _ _ _ _ First03Slot1Horner6 First03Slot1Cell5
def First03Slot1Tail4 : List WideExact := (word 1491943168 0 0 0 0 0 0 0) :: First03Slot1Tail5
theorem First03Slot1Horner4 : horner PinnedGamma First03Slot1Tail4 = (word 1285628583 1122710029 942800203 772686588 998132508 511824040 1753852351 1168226757) := by
  rw [First03Slot1Tail4]
  exact horner_step _ _ _ _ _ First03Slot1Horner5 First03Slot1Cell4
def First03Slot1Tail3 : List WideExact := (word 376303014 0 0 0 0 0 0 0) :: First03Slot1Tail4
theorem First03Slot1Horner3 : horner PinnedGamma First03Slot1Tail3 = (word 332897616 1555705070 1816676981 1403735603 1978388501 555095222 1668856659 1445989245) := by
  rw [First03Slot1Tail3]
  exact horner_step _ _ _ _ _ First03Slot1Horner4 First03Slot1Cell3
def First03Slot1Tail2 : List WideExact := (word 756967886 0 0 0 0 0 0 0) :: First03Slot1Tail3
theorem First03Slot1Horner2 : horner PinnedGamma First03Slot1Tail2 = (word 606197122 654943919 526155132 2135646015 159086334 1986873223 168061779 1068155669) := by
  rw [First03Slot1Tail2]
  exact horner_step _ _ _ _ _ First03Slot1Horner3 First03Slot1Cell2
def First03Slot1Tail1 : List WideExact := (word 1143105067 0 0 0 0 0 0 0) :: First03Slot1Tail2
theorem First03Slot1Horner1 : horner PinnedGamma First03Slot1Tail1 = (word 936889138 967546291 1957950409 1297464831 1336770953 2009308212 1962096686 606557789) := by
  rw [First03Slot1Tail1]
  exact horner_step _ _ _ _ _ First03Slot1Horner2 First03Slot1Cell1
def First03Slot1Tail0 : List WideExact := (word 1670365361 0 0 0 0 0 0 0) :: First03Slot1Tail1
theorem First03Slot1Horner0 : horner PinnedGamma First03Slot1Tail0 = (word 544075656 429351259 142619977 1043920646 1465713009 1777566297 30410999 666367243) := by
  rw [First03Slot1Tail0]
  exact horner_step _ _ _ _ _ First03Slot1Horner1 First03Slot1Cell0
theorem First03Slot1Spine : List.ofFn First03Slot1 = First03Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First03Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨39570,by omega⟩ : Fin 262144) 1) = (word 544075656 429351259 142619977 1043920646 1465713009 1777566297 30410999 666367243) := by
  rw [first_batched_horner,First03Word1,First03Slot1Spine,First03Slot1Horner0]
#print axioms First03Slot1Actual
end AspisRefine.PinnedArithmetic
