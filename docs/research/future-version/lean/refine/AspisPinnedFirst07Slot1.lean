import AspisPinnedFirst07Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First07Slot1Cell28 : (word 1733085906 1302329632 2047323268 680812236 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1733085906 1302329632 2047323268 680812236 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First07Slot1Cell27 : (word 1331148002 1021013457 766546632 1682930582 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1733085906 1302329632 2047323268 680812236 0 0 0 0) = (word 963150442 761905091 619692279 1563256128 756538140 1729972498 1062353950 371647344) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3759254370820122252) 963150442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11996607980988578037) 761905091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3895673026486686978) 619692279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6417945959422698894) 1563256128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2479312034911963338) 756538140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9402195548786043646) 1729972498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3814316371319448334) 1062353950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6322272821568106538) 371647344 2147483647).mpr (by norm_num)
theorem First07Slot1Cell26 : (word 2012008267 1163804085 1835487455 1433745306 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 963150442 761905091 619692279 1563256128 756538140 1729972498 1062353950 371647344) = (word 942857029 1302813346 594802280 1305498571 450829305 753770415 352659307 1424197232) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4558732538935600779) 942857029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17146715987605494767) 1302813346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-284350447998180132) 594802280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11656926547327377899) 1305498571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-354119612705323060) 450829305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13257914928187209960) 753770415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (137952554658940) 352659307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10116045050050556846) 1424197232 2147483647).mpr (by norm_num)
theorem First07Slot1Cell25 : (word 694029352 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 942857029 1302813346 594802280 1305498571 450829305 753770415 352659307 1424197232) = (word 1502929436 624732000 678657563 658250956 1250643268 1126838648 1474303132 882306431) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10177847949299361871) 1502929436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14698632797405615631) 624732000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2162758214318632862) 678657563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9575594720381725558) 658250956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5756518925306047437) 1250643268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12452724007508657266) 1126838648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1401133190138840310) 1474303132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8899211374087256653) 882306431 2147483647).mpr (by norm_num)
theorem First07Slot1Cell24 : (word 1478928886 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1502929436 624732000 678657563 658250956 1250643268 1126838648 1474303132 882306431) = (word 1110227217 696581714 1169267364 448367304 246085995 1846076845 1959812700 1303119714) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-528913040618626999) 1110227217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19107569958464097030) 696581714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3122161539932049378) 1169267364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11448230076302817683) 448367304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2907437747964240630) 246085995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15228131109106517131) 1846076845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3480971395602748487) 1959812700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9017351257452700926) 1303119714 2147483647).mpr (by norm_num)
theorem First07Slot1Cell23 : (word 1789599530 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1110227217 696581714 1169267364 448367304 246085995 1846076845 1959812700 1303119714) = (word 435005332 1603920989 611027393 215129686 1766446287 1059197586 45436807 840605726) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2376154072586568023) 435005332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22741084228926620956) 1603920989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-106882270544856199) 611027393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12463168112925506456) 215129686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (512767945757058394) 1766446287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18160630477677070376) 1059197586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2499864184994575632) 45436807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10488216133134409242) 840605726 2147483647).mpr (by norm_num)
theorem First07Slot1Cell22 : (word 1670196266 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 435005332 1603920989 611027393 215129686 1766446287 1059197586 45436807 840605726) = (word 574159090 667403642 1209331070 978568421 1962751967 275246650 1417388135 972495157) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4250715502366417048) 574159090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11539089360154631218) 667403642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (550462403533187127) 1209331070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9700910781030377209) 978568421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2620646542411167701) 1962751967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10308100784252549151) 275246650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1781993225314487708) 1417388135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7313111677279162510) 972495157 2147483647).mpr (by norm_num)
theorem First07Slot1Cell21 : (word 1796405441 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 574159090 667403642 1209331070 978568421 1962751967 275246650 1417388135 972495157) = (word 1699557597 1467369889 1020428604 889127706 962852439 1259294530 385592805 2059422840) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-205423400594649125) 1699557597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21202344341673775597) 1467369889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4602096242243577071) 1020428604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10931625958160278352) 889127706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2218457269531631635) 962852439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14507212236812410346) 1259294530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5160973292315394601) 385592805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9444679961133436850) 2059422840 2147483647).mpr (by norm_num)
theorem First07Slot1Cell20 : (word 2101709402 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1699557597 1467369889 1020428604 889127706 962852439 1259294530 385592805 2059422840) = (word 138569343 623997993 421627726 121466263 703647645 98741755 1273269179 369557939) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10331402134607401597) 138569343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19196290243085179803) 623997993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-868784869264679481) 421627726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12858137037514661519) 121466263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5203820529196192251) 703647645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16999654341307326171) 98741755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (477442333191970096) 1273269179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11373387908894046618) 369557939 2147483647).mpr (by norm_num)
theorem First07Slot1Cell19 : (word 2003607651 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 138569343 623997993 421627726 121466263 703647645 98741755 1273269179 369557939) = (word 2097962925 67695750 1552809177 1747655724 1209106305 1763617424 164695319 1369866569) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2104927429521831677) 2097962925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11500266916108739803) 67695750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2107664817791574241) 1552809177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5430908436167405382) 1747655724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2156999234148309185) 1209106305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8335660755600948217) 1763617424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3000175521361003931) 164695319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3834125297657800703) 1369866569 2147483647).mpr (by norm_num)
theorem First07Slot1Cell18 : (word 1381729662 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2097962925 67695750 1552809177 1747655724 1209106305 1763617424 164695319 1369866569) = (word 1033476590 993528424 2075506607 1565465608 237730141 634215813 1985176999 1742976999) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7865096952740414988) 1033476590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19499906781457211030) 993528424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1680938493142756961) 2075506607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12931045124534075895) 1565465608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1290674004885093452) 237730141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14998990221893116219) 634215813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1380997001797096126) 1985176999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13030650001137033631) 1742976999 2147483647).mpr (by norm_num)
theorem First07Slot1Cell17 : (word 1536173310 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1033476590 993528424 2075506607 1565465608 237730141 634215813 1985176999 1742976999) = (word 2090488087 1766505648 2109925244 1395231840 1447349206 2146753344 857792211 1480267327) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4707310156012993436) 2090488087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28880265824357849897) 1766505648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (970185514849489489) 2109925244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13190141253314934066) 1395231840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1450083729131945273) 1447349206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20704468905396715953) 2146753344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3175502976122720399) 857792211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13009287224395991713) 1480267327 2147483647).mpr (by norm_num)
theorem First07Slot1Cell16 : (word 391562152 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2090488087 1766505648 2109925244 1395231840 1447349206 2146753344 857792211 1480267327) = (word 947396004 1195630364 95973810 1104513122 178790125 950506869 34233875 212376320) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5989411594391162401) 947396004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27578087035802601216) 1195630364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1599990265468146779) 95973810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18101129997991101622) 1104513122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1561497290835805708) 178790125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22420788884864125962) 950506869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3205630759969815984) 34233875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16008926221305010132) 212376320 2147483647).mpr (by norm_num)
theorem First07Slot1Cell15 : (word 202984801 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 947396004 1195630364 95973810 1104513122 178790125 950506869 34233875 212376320) = (word 869813667 1099092747 1566977340 1399649951 381455540 2053160002 2124740076 371156350) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5701628492050280588) 869813667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7380274312217547333) 1099092747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1783336593610404965) 1566977340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6932468730249269109) 1399649951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2853064427762300245) 381455540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7290058748499443876) 2053160002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2083399223860500726) 2124740076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5759073328661182497) 371156350 2147483647).mpr (by norm_num)
theorem First07Slot1Cell14 : (word 133433617 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 869813667 1099092747 1566977340 1399649951 381455540 2053160002 2124740076 371156350) = (word 565405594 1470734905 1511085931 351580533 1839900769 1839607200 2049159212 2129263976) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-374351391036582703) 565405594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25636217784272509365) 1470734905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (505020226082764027) 1511085931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14522259089031026188) 351580533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1872308985553689133) 1839900769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18990042566915903337) 1839607200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2535069544280944521) 2049159212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12562150513065233083) 2129263976 2147483647).mpr (by norm_num)
theorem First07Slot1Cell13 : (word 1784109150 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 565405594 1470734905 1511085931 351580533 1839900769 1839607200 2049159212 2129263976) = (word 417858167 1751761160 5803844 1158819561 1336795169 2136828577 416587187 491650409) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5072887074987374002) 417858167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29452554926185038769) 1751761160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (867780038471359634) 5803844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16849112208249588309) 1158819561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1754181952121989500) 1336795169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22981931746753050699) 2136828577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4638179185294597864) 416587187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13806807309249591605) 491650409 2147483647).mpr (by norm_num)
theorem First07Slot1Cell12 : (word 1515648398 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 417858167 1751761160 5803844 1158819561 1336795169 2136828577 416587187 491650409) = (word 1150445103 1159517420 1367207090 905048172 733447013 2136654492 1321677688 1640233284) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8550488617231497630) 1150445103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13284113634233386746) 1159517420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2877232327998970927) 1367207090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12503136033428852853) 905048172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4468929499638977842) 733447013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12131586872994604706) 2136654492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1886920821903551372) 1321677688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9614976457598399736) 1640233284 2147483647).mpr (by norm_num)
theorem First07Slot1Cell11 : (word 2064201175 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1150445103 1159517420 1367207090 905048172 733447013 2136654492 1321677688 1640233284) = (word 1523180014 1258940459 871651295 1055549188 356121221 450531458 1741645428 1458858007) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7178534732961386355) 1523180014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23827312052433759235) 1258940459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1231887339494216220) 871651295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14715708767458623665) 1055549188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2927050625315771240) 356121221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19362161503996355043) 450531458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1376526810331387590) 1741645428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12928931860932383239) 1458858007 2147483647).mpr (by norm_num)
theorem First07Slot1Cell10 : (word 1223206883 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1523180014 1258940459 871651295 1055549188 356121221 450531458 1741645428 1458858007) = (word 1173600208 1597946400 426082293 272530215 1875534913 663749996 1074902708 597689250) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4069368043297943253) 1173600208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22313995870218502162) 1597946400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1052345679846842961) 426082293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11457989815924461845) 272530215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-514934065920133154) 1875534913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17864665019786457354) 663749996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2010939050738917857) 1074902708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9705287998714661785) 597689250 2147483647).mpr (by norm_num)
theorem First07Slot1Cell9 : (word 1687826713 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1173600208 1597946400 426082293 272530215 1875534913 663749996 1074902708 597689250) = (word 599642452 463969140 789106515 327319567 348948830 1602812368 2103697168 2091299724) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (764229449201198095) 599642452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16144260344637799666) 463969140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3739698162638301182) 789106515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11079864896177525558) 327319567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2390579661625258571) 348948830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13746381106263822396) 1602812368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4026542236197032295) 2103697168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7470414595695195790) 2091299724 2147483647).mpr (by norm_num)
theorem First07Slot1Cell8 : (word 1825886441 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 599642452 463969140 789106515 327319567 348948830 1602812368 2103697168 2091299724) = (word 1757534184 1711289929 1270616582 423211840 97096063 233895678 470756075 1975934434) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6570682818506958250) 1757534184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23044499386757493267) 1711289929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1702852020668493873) 1270616582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11814629999507256439) 423211840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2398860796208709666) 97096063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18260535620883189294) 233895678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1553848246792513900) 470756075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10154457150725725164) 1975934434 2147483647).mpr (by norm_num)
theorem First07Slot1Cell7 : (word 302676143 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1757534184 1711289929 1270616582 423211840 97096063 233895678 470756075 1975934434) = (word 1157940027 1251512657 1943870660 1240074879 1751820072 1817274645 1004748156 1617838302) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6807660959562720669) 1157940027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17127612172746461249) 1251512657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-203347762916230094) 1943870660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9483920271865723907) 1240074879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4276886626696707426) 1751820072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15464985801436435398) 1817274645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1356275091762991991) 1004748156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8498332581585876979) 1617838302 2147483647).mpr (by norm_num)
theorem First07Slot1Cell6 : (word 1094062268 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1157940027 1251512657 1943870660 1240074879 1751820072 1817274645 1004748156 1617838302) = (word 1511317864 409983241 90909013 1593519811 1378962837 157608258 743717607 156129967) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6183164960098293515) 1511317864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26395822595714727786) 409983241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1507505532130537662) 90909013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16226115112356655949) 1593519811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2010041973498740061) 1378962837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20123581446694257620) 157608258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3543133901289209825) 743717607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14689605815067110746) 156129967 2147483647).mpr (by norm_num)
theorem First07Slot1Cell5 : (word 1057956610 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1511317864 409983241 90909013 1593519811 1378962837 157608258 743717607 156129967) = (word 1529158785 1939299182 1054692647 1794505437 1734931343 913341637 134823655 1136270923) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1355815471894052228) 1529158785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12601089944788089431) 1939299182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3938529726704674128) 1054692647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8178357421722779999) 1794505437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2938676612097926641) 1734931343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9307508752692979960) 913341637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1629957740523401995) 134823655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6761671948868881578) 1136270923 2147483647).mpr (by norm_num)
theorem First07Slot1Cell4 : (word 1242654004 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1529158785 1939299182 1054692647 1794505437 1734931343 913341637 134823655 1136270923) = (word 1011675185 822113347 2028325249 703722176 583357026 1640005431 2142638527 492422078) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8548862100371127866) 1011675185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19231548755081172185) 822113347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1065544203990377444) 2028325249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13909869544364466543) 703722176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3760980475826884091) 583357026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15803813681581237653) 1640005431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (826564976109222097) 2142638527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12198301854606007787) 492422078 2147483647).mpr (by norm_num)
theorem First07Slot1Cell3 : (word 1593374012 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1011675185 822113347 2028325249 703722176 583357026 1640005431 2142638527 492422078) = (word 532662374 887574951 1450729274 420073963 1935143403 1888244834 225231158 1737532430) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3860399920302915033) 532662374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25640690285603930548) 887574951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3104599663761481046) 1450729274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13252342428980364149) 420073963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4452667495559583469) 1935143403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18644520492635982633) 1888244834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5424229043243272718) 225231158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11406723739148549744) 1737532430 2147483647).mpr (by norm_num)
theorem First07Slot1Cell2 : (word 661459082 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 532662374 887574951 1450729274 420073963 1935143403 1888244834 225231158 1737532430) = (word 398351257 1617845479 29171371 669883979 2015608939 1074238118 1090795346 1489109102) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7587428359348009116) 398351257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18350273300960891956) 1617845479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (119706425049648627) 29171371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12782463214741143845) 669883979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3951693877847377481) 2015608939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14604703699233859934) 1074238118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2574862526970640299) 1090795346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11471227022305265670) 1489109102 2147483647).mpr (by norm_num)
theorem First07Slot1Cell1 : (word 812838778 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 398351257 1617845479 29171371 669883979 2015608939 1074238118 1090795346 1489109102) = (word 1991420233 1281306153 1504837251 1438495357 1601765067 281208195 818258593 478591885) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7737586824591866435) 1991420233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18059502045578048331) 1281306153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-230946205279258825) 1504837251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12599186275196147751) 1438495357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3491191402008713481) 1601765067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15183213147727572396) 281208195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1128485606296601413) 818258593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9377238534118797828) 478591885 2147483647).mpr (by norm_num)
theorem First07Slot1Cell0 : (word 1390674549 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1991420233 1281306153 1504837251 1438495357 1601765067 281208195 818258593 478591885) = (word 1129942233 2083294924 883923051 1278660805 699718488 253398453 453670332 869128646) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (987389909456238865) 1129942233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20445265062897399368) 2083294924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5829382154230126604) 883923051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12094639023000468618) 1278660805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3505317933992252202) 699718488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15376466322079756388) 253398453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4807161772263703912) 453670332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10418586359615805332) 869128646 2147483647).mpr (by norm_num)
def First07Slot1Tail29 : List WideExact := []
theorem First07Slot1Horner29 : horner PinnedGamma First07Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First07Slot1Tail28 : List WideExact := (word 1733085906 1302329632 2047323268 680812236 0 0 0 0) :: First07Slot1Tail29
theorem First07Slot1Horner28 : horner PinnedGamma First07Slot1Tail28 = (word 1733085906 1302329632 2047323268 680812236 0 0 0 0) := by
  rw [First07Slot1Tail28]
  exact horner_step _ _ _ _ _ First07Slot1Horner29 First07Slot1Cell28
def First07Slot1Tail27 : List WideExact := (word 1331148002 1021013457 766546632 1682930582 0 0 0 0) :: First07Slot1Tail28
theorem First07Slot1Horner27 : horner PinnedGamma First07Slot1Tail27 = (word 963150442 761905091 619692279 1563256128 756538140 1729972498 1062353950 371647344) := by
  rw [First07Slot1Tail27]
  exact horner_step _ _ _ _ _ First07Slot1Horner28 First07Slot1Cell27
def First07Slot1Tail26 : List WideExact := (word 2012008267 1163804085 1835487455 1433745306 0 0 0 0) :: First07Slot1Tail27
theorem First07Slot1Horner26 : horner PinnedGamma First07Slot1Tail26 = (word 942857029 1302813346 594802280 1305498571 450829305 753770415 352659307 1424197232) := by
  rw [First07Slot1Tail26]
  exact horner_step _ _ _ _ _ First07Slot1Horner27 First07Slot1Cell26
def First07Slot1Tail25 : List WideExact := (word 694029352 0 0 0 0 0 0 0) :: First07Slot1Tail26
theorem First07Slot1Horner25 : horner PinnedGamma First07Slot1Tail25 = (word 1502929436 624732000 678657563 658250956 1250643268 1126838648 1474303132 882306431) := by
  rw [First07Slot1Tail25]
  exact horner_step _ _ _ _ _ First07Slot1Horner26 First07Slot1Cell25
def First07Slot1Tail24 : List WideExact := (word 1478928886 0 0 0 0 0 0 0) :: First07Slot1Tail25
theorem First07Slot1Horner24 : horner PinnedGamma First07Slot1Tail24 = (word 1110227217 696581714 1169267364 448367304 246085995 1846076845 1959812700 1303119714) := by
  rw [First07Slot1Tail24]
  exact horner_step _ _ _ _ _ First07Slot1Horner25 First07Slot1Cell24
def First07Slot1Tail23 : List WideExact := (word 1789599530 0 0 0 0 0 0 0) :: First07Slot1Tail24
theorem First07Slot1Horner23 : horner PinnedGamma First07Slot1Tail23 = (word 435005332 1603920989 611027393 215129686 1766446287 1059197586 45436807 840605726) := by
  rw [First07Slot1Tail23]
  exact horner_step _ _ _ _ _ First07Slot1Horner24 First07Slot1Cell23
def First07Slot1Tail22 : List WideExact := (word 1670196266 0 0 0 0 0 0 0) :: First07Slot1Tail23
theorem First07Slot1Horner22 : horner PinnedGamma First07Slot1Tail22 = (word 574159090 667403642 1209331070 978568421 1962751967 275246650 1417388135 972495157) := by
  rw [First07Slot1Tail22]
  exact horner_step _ _ _ _ _ First07Slot1Horner23 First07Slot1Cell22
def First07Slot1Tail21 : List WideExact := (word 1796405441 0 0 0 0 0 0 0) :: First07Slot1Tail22
theorem First07Slot1Horner21 : horner PinnedGamma First07Slot1Tail21 = (word 1699557597 1467369889 1020428604 889127706 962852439 1259294530 385592805 2059422840) := by
  rw [First07Slot1Tail21]
  exact horner_step _ _ _ _ _ First07Slot1Horner22 First07Slot1Cell21
def First07Slot1Tail20 : List WideExact := (word 2101709402 0 0 0 0 0 0 0) :: First07Slot1Tail21
theorem First07Slot1Horner20 : horner PinnedGamma First07Slot1Tail20 = (word 138569343 623997993 421627726 121466263 703647645 98741755 1273269179 369557939) := by
  rw [First07Slot1Tail20]
  exact horner_step _ _ _ _ _ First07Slot1Horner21 First07Slot1Cell20
def First07Slot1Tail19 : List WideExact := (word 2003607651 0 0 0 0 0 0 0) :: First07Slot1Tail20
theorem First07Slot1Horner19 : horner PinnedGamma First07Slot1Tail19 = (word 2097962925 67695750 1552809177 1747655724 1209106305 1763617424 164695319 1369866569) := by
  rw [First07Slot1Tail19]
  exact horner_step _ _ _ _ _ First07Slot1Horner20 First07Slot1Cell19
def First07Slot1Tail18 : List WideExact := (word 1381729662 0 0 0 0 0 0 0) :: First07Slot1Tail19
theorem First07Slot1Horner18 : horner PinnedGamma First07Slot1Tail18 = (word 1033476590 993528424 2075506607 1565465608 237730141 634215813 1985176999 1742976999) := by
  rw [First07Slot1Tail18]
  exact horner_step _ _ _ _ _ First07Slot1Horner19 First07Slot1Cell18
def First07Slot1Tail17 : List WideExact := (word 1536173310 0 0 0 0 0 0 0) :: First07Slot1Tail18
theorem First07Slot1Horner17 : horner PinnedGamma First07Slot1Tail17 = (word 2090488087 1766505648 2109925244 1395231840 1447349206 2146753344 857792211 1480267327) := by
  rw [First07Slot1Tail17]
  exact horner_step _ _ _ _ _ First07Slot1Horner18 First07Slot1Cell17
def First07Slot1Tail16 : List WideExact := (word 391562152 0 0 0 0 0 0 0) :: First07Slot1Tail17
theorem First07Slot1Horner16 : horner PinnedGamma First07Slot1Tail16 = (word 947396004 1195630364 95973810 1104513122 178790125 950506869 34233875 212376320) := by
  rw [First07Slot1Tail16]
  exact horner_step _ _ _ _ _ First07Slot1Horner17 First07Slot1Cell16
def First07Slot1Tail15 : List WideExact := (word 202984801 0 0 0 0 0 0 0) :: First07Slot1Tail16
theorem First07Slot1Horner15 : horner PinnedGamma First07Slot1Tail15 = (word 869813667 1099092747 1566977340 1399649951 381455540 2053160002 2124740076 371156350) := by
  rw [First07Slot1Tail15]
  exact horner_step _ _ _ _ _ First07Slot1Horner16 First07Slot1Cell15
def First07Slot1Tail14 : List WideExact := (word 133433617 0 0 0 0 0 0 0) :: First07Slot1Tail15
theorem First07Slot1Horner14 : horner PinnedGamma First07Slot1Tail14 = (word 565405594 1470734905 1511085931 351580533 1839900769 1839607200 2049159212 2129263976) := by
  rw [First07Slot1Tail14]
  exact horner_step _ _ _ _ _ First07Slot1Horner15 First07Slot1Cell14
def First07Slot1Tail13 : List WideExact := (word 1784109150 0 0 0 0 0 0 0) :: First07Slot1Tail14
theorem First07Slot1Horner13 : horner PinnedGamma First07Slot1Tail13 = (word 417858167 1751761160 5803844 1158819561 1336795169 2136828577 416587187 491650409) := by
  rw [First07Slot1Tail13]
  exact horner_step _ _ _ _ _ First07Slot1Horner14 First07Slot1Cell13
def First07Slot1Tail12 : List WideExact := (word 1515648398 0 0 0 0 0 0 0) :: First07Slot1Tail13
theorem First07Slot1Horner12 : horner PinnedGamma First07Slot1Tail12 = (word 1150445103 1159517420 1367207090 905048172 733447013 2136654492 1321677688 1640233284) := by
  rw [First07Slot1Tail12]
  exact horner_step _ _ _ _ _ First07Slot1Horner13 First07Slot1Cell12
def First07Slot1Tail11 : List WideExact := (word 2064201175 0 0 0 0 0 0 0) :: First07Slot1Tail12
theorem First07Slot1Horner11 : horner PinnedGamma First07Slot1Tail11 = (word 1523180014 1258940459 871651295 1055549188 356121221 450531458 1741645428 1458858007) := by
  rw [First07Slot1Tail11]
  exact horner_step _ _ _ _ _ First07Slot1Horner12 First07Slot1Cell11
def First07Slot1Tail10 : List WideExact := (word 1223206883 0 0 0 0 0 0 0) :: First07Slot1Tail11
theorem First07Slot1Horner10 : horner PinnedGamma First07Slot1Tail10 = (word 1173600208 1597946400 426082293 272530215 1875534913 663749996 1074902708 597689250) := by
  rw [First07Slot1Tail10]
  exact horner_step _ _ _ _ _ First07Slot1Horner11 First07Slot1Cell10
def First07Slot1Tail9 : List WideExact := (word 1687826713 0 0 0 0 0 0 0) :: First07Slot1Tail10
theorem First07Slot1Horner9 : horner PinnedGamma First07Slot1Tail9 = (word 599642452 463969140 789106515 327319567 348948830 1602812368 2103697168 2091299724) := by
  rw [First07Slot1Tail9]
  exact horner_step _ _ _ _ _ First07Slot1Horner10 First07Slot1Cell9
def First07Slot1Tail8 : List WideExact := (word 1825886441 0 0 0 0 0 0 0) :: First07Slot1Tail9
theorem First07Slot1Horner8 : horner PinnedGamma First07Slot1Tail8 = (word 1757534184 1711289929 1270616582 423211840 97096063 233895678 470756075 1975934434) := by
  rw [First07Slot1Tail8]
  exact horner_step _ _ _ _ _ First07Slot1Horner9 First07Slot1Cell8
def First07Slot1Tail7 : List WideExact := (word 302676143 0 0 0 0 0 0 0) :: First07Slot1Tail8
theorem First07Slot1Horner7 : horner PinnedGamma First07Slot1Tail7 = (word 1157940027 1251512657 1943870660 1240074879 1751820072 1817274645 1004748156 1617838302) := by
  rw [First07Slot1Tail7]
  exact horner_step _ _ _ _ _ First07Slot1Horner8 First07Slot1Cell7
def First07Slot1Tail6 : List WideExact := (word 1094062268 0 0 0 0 0 0 0) :: First07Slot1Tail7
theorem First07Slot1Horner6 : horner PinnedGamma First07Slot1Tail6 = (word 1511317864 409983241 90909013 1593519811 1378962837 157608258 743717607 156129967) := by
  rw [First07Slot1Tail6]
  exact horner_step _ _ _ _ _ First07Slot1Horner7 First07Slot1Cell6
def First07Slot1Tail5 : List WideExact := (word 1057956610 0 0 0 0 0 0 0) :: First07Slot1Tail6
theorem First07Slot1Horner5 : horner PinnedGamma First07Slot1Tail5 = (word 1529158785 1939299182 1054692647 1794505437 1734931343 913341637 134823655 1136270923) := by
  rw [First07Slot1Tail5]
  exact horner_step _ _ _ _ _ First07Slot1Horner6 First07Slot1Cell5
def First07Slot1Tail4 : List WideExact := (word 1242654004 0 0 0 0 0 0 0) :: First07Slot1Tail5
theorem First07Slot1Horner4 : horner PinnedGamma First07Slot1Tail4 = (word 1011675185 822113347 2028325249 703722176 583357026 1640005431 2142638527 492422078) := by
  rw [First07Slot1Tail4]
  exact horner_step _ _ _ _ _ First07Slot1Horner5 First07Slot1Cell4
def First07Slot1Tail3 : List WideExact := (word 1593374012 0 0 0 0 0 0 0) :: First07Slot1Tail4
theorem First07Slot1Horner3 : horner PinnedGamma First07Slot1Tail3 = (word 532662374 887574951 1450729274 420073963 1935143403 1888244834 225231158 1737532430) := by
  rw [First07Slot1Tail3]
  exact horner_step _ _ _ _ _ First07Slot1Horner4 First07Slot1Cell3
def First07Slot1Tail2 : List WideExact := (word 661459082 0 0 0 0 0 0 0) :: First07Slot1Tail3
theorem First07Slot1Horner2 : horner PinnedGamma First07Slot1Tail2 = (word 398351257 1617845479 29171371 669883979 2015608939 1074238118 1090795346 1489109102) := by
  rw [First07Slot1Tail2]
  exact horner_step _ _ _ _ _ First07Slot1Horner3 First07Slot1Cell2
def First07Slot1Tail1 : List WideExact := (word 812838778 0 0 0 0 0 0 0) :: First07Slot1Tail2
theorem First07Slot1Horner1 : horner PinnedGamma First07Slot1Tail1 = (word 1991420233 1281306153 1504837251 1438495357 1601765067 281208195 818258593 478591885) := by
  rw [First07Slot1Tail1]
  exact horner_step _ _ _ _ _ First07Slot1Horner2 First07Slot1Cell1
def First07Slot1Tail0 : List WideExact := (word 1390674549 0 0 0 0 0 0 0) :: First07Slot1Tail1
theorem First07Slot1Horner0 : horner PinnedGamma First07Slot1Tail0 = (word 1129942233 2083294924 883923051 1278660805 699718488 253398453 453670332 869128646) := by
  rw [First07Slot1Tail0]
  exact horner_step _ _ _ _ _ First07Slot1Horner1 First07Slot1Cell0
theorem First07Slot1Spine : List.ofFn First07Slot1 = First07Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First07Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨202807,by omega⟩ : Fin 262144) 1) = (word 1129942233 2083294924 883923051 1278660805 699718488 253398453 453670332 869128646) := by
  rw [first_batched_horner,First07Word1,First07Slot1Spine,First07Slot1Horner0]
#print axioms First07Slot1Actual
end AspisRefine.PinnedArithmetic
