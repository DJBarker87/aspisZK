import AspisPinnedFirst20Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First20Slot2Cell28 : (word 4852534 1261885705 550436518 868325076 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 4852534 1261885705 550436518 868325076 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First20Slot2Cell27 : (word 444867110 2049251909 1877871082 898092741 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 4852534 1261885705 550436518 868325076 0 0 0 0) = (word 94470563 1775358976 1397946970 474442945 608023075 736450791 1961392409 1091772561) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2785296643083191624) 94470563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5710265057595880542) 1775358976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1130315118413719148) 1397946970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3746041519779230444) 474442945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2819321083562414767) 608023075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4370098612149546453) 736450791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-791312146744011389) 1961392409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3563033945399246739) 1091772561 2147483647).mpr (by norm_num)
theorem First20Slot2Cell26 : (word 1604080280 614714763 1594068083 1400940443 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 94470563 1775358976 1397946970 474442945 608023075 736450791 1961392409 1091772561) = (word 920691190 627150187 837417118 107644549 1175131306 2130469870 738776142 1732732364) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-982406748912153234) 920691190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23153839091085975921) 627150187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (355188156759160096) 837417118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11615549765374514322) 107644549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-874665252114795650) 1175131306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17470096606565491536) 2130469870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3490947398667347962) 738776142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9449521750451716572) 1732732364 2147483647).mpr (by norm_num)
theorem First20Slot2Cell25 : (word 984039413 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 920691190 627150187 837417118 107644549 1175131306 2130469870 738776142 1732732364) = (word 2049769109 50568850 952107366 1284539743 1176842052 2028746581 258003871 1771354683) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7029813797593623706) 2049769109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17106314616293028233) 50568850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-994145302517131988) 952107366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11895186054747530234) 1284539743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2886288457854779548) 1176842052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14810836027636639112) 2028746581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1451813743663321550) 258003871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9995637199236068372) 1771354683 2147483647).mpr (by norm_num)
theorem First20Slot2Cell24 : (word 860877907 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2049769109 50568850 952107366 1284539743 1176842052 2028746581 258003871 1771354683) = (word 1088431404 52410138 1533997522 2032638597 658673994 1638964213 1710498666 649333196) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10036774644373800984) 1088431404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17973955600899314767) 52410138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (144962955957038014) 1533997522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12754371361894717480) 2032638597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2657794168960101191) 658673994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15052598546520176306) 1638964213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (333568097580613269) 1710498666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12149803773421321592) 649333196 2147483647).mpr (by norm_num)
theorem First20Slot2Cell23 : (word 1396538791 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1088431404 52410138 1533997522 2032638597 658673994 1638964213 1710498666 649333196) = (word 891395389 2126255101 1300115915 348508867 177779715 187396278 1946694792 1856622124) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2980427746018405445) 891395389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24359622311080267037) 2126255101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1572585929352694951) 1300115915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13040504048431888402) 348508867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1681817267323186233) 177779715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16659268571209676722) 187396278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2132773293622947971) 1946694792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12744705054639733432) 1856622124 2147483647).mpr (by norm_num)
theorem First20Slot2Cell22 : (word 1383096867 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 891395389 2126255101 1300115915 348508867 177779715 187396278 1946694792 1856622124) = (word 1476433278 1361693162 2093643691 256785301 110594842 149151111 1902828661 1165968953) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3508953325277728150) 1476433278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24295672122061268929) 1361693162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26455102249139743) 2093643691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11613133479201076437) 256785301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2491120108169329617) 110594842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19776682111637526096) 149151111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3029852845157545533) 1902828661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9404601075651547268) 1165968953 2147483647).mpr (by norm_num)
theorem First20Slot2Cell21 : (word 1084476848 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1476433278 1361693162 2093643691 256785301 110594842 149151111 1902828661 1165968953) = (word 622790138 705718929 1653408945 491255045 1244774011 2124045765 1980686160 364208186) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3605730339353969842) 622790138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24146913219053242182) 705718929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3863691369609418504) 1653408945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10495935428110440880) 491255045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3083569068437646085) 1244774011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18427301577084928884) 2124045765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6028939826298400167) 1980686160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9043809062498680670) 364208186 2147483647).mpr (by norm_num)
theorem First20Slot2Cell20 : (word 191395318 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 622790138 705718929 1653408945 491255045 1244774011 2124045765 1980686160 364208186) = (word 385426005 1611223407 1987658605 1444879956 862827510 424878542 240816389 4852143) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3403117000778877073) 385426005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23748564495317966400) 1611223407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2883972837992654693) 1987658605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13721182313948659990) 1444879956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4364052668420537958) 862827510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17344684607847119944) 424878542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5284259905290609726) 240816389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11207727657040369620) 4852143 2147483647).mpr (by norm_num)
theorem First20Slot2Cell19 : (word 1116815168 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 385426005 1611223407 1987658605 1444879956 862827510 424878542 240816389 4852143) = (word 152907035 1386386018 288267266 2022088749 965018930 916499098 328846610 1873999718) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-392596229977883267) 152907035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15961316230852155720) 1386386018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2006209829252604310) 288267266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9312648998576473683) 2022088749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-692291844280939334) 965018930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10781997114505164824) 916499098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2731349077597513226) 328846610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9112708194899412928) 1873999718 2147483647).mpr (by norm_num)
theorem First20Slot2Cell18 : (word 1895979030 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 152907035 1386386018 288267266 2022088749 965018930 916499098 328846610 1873999718) = (word 1536986111 1047270678 1084263489 1958418311 1862084801 1068289616 1659345012 1937484520) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-16682679965905969640) 1536986111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16790902950194154120) 1047270678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4531146672534435829) 1084263489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11269255000363251735) 1958418311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10030482810719697226) 1862084801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13263767927393882366) 1068289616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3487147608639453950) 1659345012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10932721240293114576) 1937484520 2147483647).mpr (by norm_num)
theorem First20Slot2Cell17 : (word 362290835 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1536986111 1047270678 1084263489 1958418311 1862084801 1068289616 1659345012 1937484520) = (word 179285436 1749663072 1734265070 1539207522 536981262 2091823111 1540596000 1069113710) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8665336690036795044) 179285436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28778095405037064898) 1749663072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2045933186484375077) 1734265070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16519094287627925480) 1539207522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1718763077782586654) 536981262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21705699201891593003) 2091823111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2523785992528661798) 1540596000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14718889933782737049) 1069113710 2147483647).mpr (by norm_num)
theorem First20Slot2Cell16 : (word 461914291 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 179285436 1749663072 1734265070 1539207522 536981262 2091823111 1540596000 1069113710) = (word 1550372419 1691821925 518487559 27498204 2119754463 1878397217 698498896 859835891) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6973538031345678834) 1550372419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25897050847610505805) 1691821925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2580989620476279091) 518487559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15369032777144994581) 27498204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4237288657818181108) 2119754463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19473439067867641293) 1878397217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (675978598089171304) 698498896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13941451630886786343) 859835891 2147483647).mpr (by norm_num)
theorem First20Slot2Cell15 : (word 240923131 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1550372419 1691821925 518487559 27498204 2119754463 1878397217 698498896 859835891) = (word 1398587584 1110033121 846161083 438837056 952909218 1056977811 62953836 1358907387) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1774022566359731967) 1398587584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16683746166266436961) 1110033121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2407214394722163521) 846161083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13840892070857714490) 438837056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1004280742188705179) 952909218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15632849048264384716) 1056977811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3376907001199475550) 62953836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9604314136585209429) 1358907387 2147483647).mpr (by norm_num)
theorem First20Slot2Cell14 : (word 1043094103 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1398587584 1110033121 846161083 438837056 952909218 1056977811 62953836 1358907387) = (word 100019789 1924107661 1245882382 672746163 1344780365 424652124 975423364 1514216966) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6168681771300991723) 100019789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13106421915250643702) 1924107661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (222237081657119017) 1245882382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9560830937826820231) 672746163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2879420573055501359) 1344780365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11994016408123543705) 424652124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1088384265628833810) 975423364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8196020367064884178) 1514216966 2147483647).mpr (by norm_num)
theorem First20Slot2Cell13 : (word 24778841 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 100019789 1924107661 1245882382 672746163 1344780365 424652124 975423364 1514216966) = (word 18167519 615602209 127236250 1354492283 503303109 5002826 775589598 983444572) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5584981317250390858) 18167519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20167710756481868788) 615602209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (159200290093549814) 127236250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11336642452486633723) 1354492283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4084424305220427698) 503303109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15519300819312513673) 5002826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2574905289497297262) 775589598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9628456407214841901) 983444572 2147483647).mpr (by norm_num)
theorem First20Slot2Cell12 : (word 846167599 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 18167519 615602209 127236250 1354492283 503303109 5002826 775589598 983444572) = (word 1915326229 963016795 733123954 1377748642 1823569274 388302689 197054397 657964262) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7513384324273316464) 1915326229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11846181379544599026) 963016795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1316855835103631294) 733123954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6061385434563480257) 1377748642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3888002210308857778) 1823569274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8321930506143410167) 388302689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1069145677869904794) 197054397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5926014683281415931) 657964262 2147483647).mpr (by norm_num)
theorem First20Slot2Cell11 : (word 1016478435 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1915326229 963016795 733123954 1377748642 1823569274 388302689 197054397 657964262) = (word 429362703 1812745422 1436623023 66412578 1054504112 764075093 1271699222 1906289293) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2915383621466285574) 429362703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14834559171894864603) 1812745422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4348609027462031089) 1436623023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10489868386950865071) 66412578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1287865709599891100) 1054504112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11893978824820068064) 764075093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2661313166443467427) 1271699222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8915597671770261723) 1906289293 2147483647).mpr (by norm_num)
theorem First20Slot2Cell10 : (word 713726595 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 429362703 1812745422 1436623023 66412578 1054504112 764075093 1271699222 1906289293) = (word 529448310 1336959032 185114735 597430533 1829720926 1047298945 510967674 1798767484) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4602839512701214268) 529448310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21920640304641530821) 1336959032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (120405806942328716) 185114735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11903643003576096902) 597430533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3404374309436859349) 1829720926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17677678941806333137) 1047298945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3489212777113609832) 510967674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9837569112067989890) 1798767484 2147483647).mpr (by norm_num)
theorem First20Slot2Cell9 : (word 1526084850 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 529448310 1336959032 185114735 597430533 1829720926 1047298945 510967674 1798767484) = (word 1928420220 906772721 448723678 921733860 1002726596 2122288211 600539413 145767486) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9912755693393037040) 1928420220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15611155022283297630) 906772721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-911946208903250084) 448723678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11313937811828780516) 921733860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5187486051018493202) 1002726596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13518650533422285375) 2122288211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (436326829657110324) 600539413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9041620774296463323) 145767486 2147483647).mpr (by norm_num)
theorem First20Slot2Cell8 : (word 823421956 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1928420220 906772721 448723678 921733860 1002726596 2122288211 600539413 145767486) = (word 1434636463 647354848 1362756280 1382099514 574768138 1606447674 1647237800 41677179) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1926227131957150866) 1434636463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13901900795134797729) 647354848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1275333609524574310) 1362756280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11949930738766564565) 1382099514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1966085723240030961) 574768138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12751625335474402011) 1606447674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (891881506781112230) 1647237800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9234286178003215556) 41677179 2147483647).mpr (by norm_num)
theorem First20Slot2Cell7 : (word 188861962 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1434636463 647354848 1362756280 1382099514 574768138 1606447674 1647237800 41677179) = (word 1553456873 729678616 1148286482 1518584511 935402946 2027627982 585656969 2101381090) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1786650391631426760) 1553456873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21305830020959370249) 729678616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2725124158979459610) 1148286482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12371681131863584219) 1518584511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4220577052654050514) 935402946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15708221572011361589) 2027627982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3108367371415462713) 585656969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10710696020044969296) 2101381090 2147483647).mpr (by norm_num)
theorem First20Slot2Cell6 : (word 1375441282 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1553456873 729678616 1148286482 1518584511 935402946 2027627982 585656969 2101381090) = (word 2030304775 1673065694 1084906272 27459959 1633230524 1597383439 736970420 984517202) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12769479560270931443) 2030304775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21857089254476283675) 1673065694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1919827263819117420) 1084906272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14395471868936390314) 27459959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5619984845962378336) 1633230524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17934895355248970353) 1597383439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-523652489888264951) 736970420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13723220769390539046) 984517202 2147483647).mpr (by norm_num)
theorem First20Slot2Cell5 : (word 1711665587 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2030304775 1673065694 1084906272 27459959 1633230524 1597383439 736970420 984517202) = (word 1645224016 583784695 1225007466 1346872850 1341670687 2030723174 1204343526 408957971) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-334835841868544214) 1645224016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18471578777778086627) 583784695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3270413954026729750) 1225007466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13588611315028378130) 1346872850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1817971040979177232) 1341670687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16889568574090429983) 2030723174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4302195351497990948) 1204343526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9990508674064670375) 408957971 2147483647).mpr (by norm_num)
theorem First20Slot2Cell4 : (word 177775942 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1645224016 583784695 1225007466 1346872850 1341670687 2030723174 1204343526 408957971) = (word 1753919084 770691170 165804203 739158007 300533820 41440572 640131 1114063263) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1012664814139991810) 1753919084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21160676679267133879) 770691170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2831848930554706296) 165804203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14007886098970354579) 739158007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3043492570906785663) 300533820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16224488209405864215) 41440572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3006071529891584064) 640131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11995293916769784086) 1114063263 2147483647).mpr (by norm_num)
theorem First20Slot2Cell3 : (word 601322536 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1753919084 770691170 165804203 739158007 300533820 41440572 640131 1114063263) = (word 1082683441 1405361729 83134948 1062431571 1379138382 1450812599 72025054 1854280673) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5932075204662632925) 1082683441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8259880105346737117) 1405361729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (500722996060532753) 83134948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5710561255007416553) 1062431571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2126578620314272951) 1379138382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8287706129043157781) 1450812599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-380303125277754567) 72025054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5009205981590947655) 1854280673 2147483647).mpr (by norm_num)
theorem First20Slot2Cell2 : (word 775471745 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1082683441 1405361729 83134948 1062431571 1379138382 1450812599 72025054 1854280673) = (word 2062737861 867858931 355135299 2147088801 1498527879 473473173 1141929621 780607641) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13576235277461760539) 2062737861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14471563273441367473) 867858931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2695045822911323377) 355135299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11950482440965370034) 2147088801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7221827590992698266) 1498527879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13605646896052220170) 473473173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1886511713563644057) 1141929621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10084654258736552283) 780607641 2147483647).mpr (by norm_num)
theorem First20Slot2Cell1 : (word 881623164 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2062737861 867858931 355135299 2147088801 1498527879 473473173 1141929621 780607641) = (word 1543108720 556924976 1287328745 605484773 1739966187 367247877 264975741 29229258) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4893473755129695910) 1543108720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20092465504265204308) 556924976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3449902361734679570) 1287328745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12539550217546766826) 605484773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1389601637812932676) 1739966187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15494306351996606192) 367247877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1425705449238885986) 264975741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10723609687545752676) 29229258 2147483647).mpr (by norm_num)
theorem First20Slot2Cell0 : (word 720475959 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1543108720 556924976 1287328745 605484773 1739966187 367247877 264975741 29229258) = (word 1810666200 389217614 1954060416 1095649022 1884416590 1371090185 1225693886 1769132344) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4281274581447625151) 1810666200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12644740080246502676) 389217614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6494041982715406066) 1954060416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8194830390122938712) 1095649022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5221574051824428655) 1884416590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9251319628778608808) 1371090185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5429455577058902164) 1225693886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6811680366829693647) 1769132344 2147483647).mpr (by norm_num)
def First20Slot2Tail29 : List WideExact := []
theorem First20Slot2Horner29 : horner PinnedGamma First20Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First20Slot2Tail28 : List WideExact := (word 4852534 1261885705 550436518 868325076 0 0 0 0) :: First20Slot2Tail29
theorem First20Slot2Horner28 : horner PinnedGamma First20Slot2Tail28 = (word 4852534 1261885705 550436518 868325076 0 0 0 0) := by
  rw [First20Slot2Tail28]
  exact horner_step _ _ _ _ _ First20Slot2Horner29 First20Slot2Cell28
def First20Slot2Tail27 : List WideExact := (word 444867110 2049251909 1877871082 898092741 0 0 0 0) :: First20Slot2Tail28
theorem First20Slot2Horner27 : horner PinnedGamma First20Slot2Tail27 = (word 94470563 1775358976 1397946970 474442945 608023075 736450791 1961392409 1091772561) := by
  rw [First20Slot2Tail27]
  exact horner_step _ _ _ _ _ First20Slot2Horner28 First20Slot2Cell27
def First20Slot2Tail26 : List WideExact := (word 1604080280 614714763 1594068083 1400940443 0 0 0 0) :: First20Slot2Tail27
theorem First20Slot2Horner26 : horner PinnedGamma First20Slot2Tail26 = (word 920691190 627150187 837417118 107644549 1175131306 2130469870 738776142 1732732364) := by
  rw [First20Slot2Tail26]
  exact horner_step _ _ _ _ _ First20Slot2Horner27 First20Slot2Cell26
def First20Slot2Tail25 : List WideExact := (word 984039413 0 0 0 0 0 0 0) :: First20Slot2Tail26
theorem First20Slot2Horner25 : horner PinnedGamma First20Slot2Tail25 = (word 2049769109 50568850 952107366 1284539743 1176842052 2028746581 258003871 1771354683) := by
  rw [First20Slot2Tail25]
  exact horner_step _ _ _ _ _ First20Slot2Horner26 First20Slot2Cell25
def First20Slot2Tail24 : List WideExact := (word 860877907 0 0 0 0 0 0 0) :: First20Slot2Tail25
theorem First20Slot2Horner24 : horner PinnedGamma First20Slot2Tail24 = (word 1088431404 52410138 1533997522 2032638597 658673994 1638964213 1710498666 649333196) := by
  rw [First20Slot2Tail24]
  exact horner_step _ _ _ _ _ First20Slot2Horner25 First20Slot2Cell24
def First20Slot2Tail23 : List WideExact := (word 1396538791 0 0 0 0 0 0 0) :: First20Slot2Tail24
theorem First20Slot2Horner23 : horner PinnedGamma First20Slot2Tail23 = (word 891395389 2126255101 1300115915 348508867 177779715 187396278 1946694792 1856622124) := by
  rw [First20Slot2Tail23]
  exact horner_step _ _ _ _ _ First20Slot2Horner24 First20Slot2Cell23
def First20Slot2Tail22 : List WideExact := (word 1383096867 0 0 0 0 0 0 0) :: First20Slot2Tail23
theorem First20Slot2Horner22 : horner PinnedGamma First20Slot2Tail22 = (word 1476433278 1361693162 2093643691 256785301 110594842 149151111 1902828661 1165968953) := by
  rw [First20Slot2Tail22]
  exact horner_step _ _ _ _ _ First20Slot2Horner23 First20Slot2Cell22
def First20Slot2Tail21 : List WideExact := (word 1084476848 0 0 0 0 0 0 0) :: First20Slot2Tail22
theorem First20Slot2Horner21 : horner PinnedGamma First20Slot2Tail21 = (word 622790138 705718929 1653408945 491255045 1244774011 2124045765 1980686160 364208186) := by
  rw [First20Slot2Tail21]
  exact horner_step _ _ _ _ _ First20Slot2Horner22 First20Slot2Cell21
def First20Slot2Tail20 : List WideExact := (word 191395318 0 0 0 0 0 0 0) :: First20Slot2Tail21
theorem First20Slot2Horner20 : horner PinnedGamma First20Slot2Tail20 = (word 385426005 1611223407 1987658605 1444879956 862827510 424878542 240816389 4852143) := by
  rw [First20Slot2Tail20]
  exact horner_step _ _ _ _ _ First20Slot2Horner21 First20Slot2Cell20
def First20Slot2Tail19 : List WideExact := (word 1116815168 0 0 0 0 0 0 0) :: First20Slot2Tail20
theorem First20Slot2Horner19 : horner PinnedGamma First20Slot2Tail19 = (word 152907035 1386386018 288267266 2022088749 965018930 916499098 328846610 1873999718) := by
  rw [First20Slot2Tail19]
  exact horner_step _ _ _ _ _ First20Slot2Horner20 First20Slot2Cell19
def First20Slot2Tail18 : List WideExact := (word 1895979030 0 0 0 0 0 0 0) :: First20Slot2Tail19
theorem First20Slot2Horner18 : horner PinnedGamma First20Slot2Tail18 = (word 1536986111 1047270678 1084263489 1958418311 1862084801 1068289616 1659345012 1937484520) := by
  rw [First20Slot2Tail18]
  exact horner_step _ _ _ _ _ First20Slot2Horner19 First20Slot2Cell18
def First20Slot2Tail17 : List WideExact := (word 362290835 0 0 0 0 0 0 0) :: First20Slot2Tail18
theorem First20Slot2Horner17 : horner PinnedGamma First20Slot2Tail17 = (word 179285436 1749663072 1734265070 1539207522 536981262 2091823111 1540596000 1069113710) := by
  rw [First20Slot2Tail17]
  exact horner_step _ _ _ _ _ First20Slot2Horner18 First20Slot2Cell17
def First20Slot2Tail16 : List WideExact := (word 461914291 0 0 0 0 0 0 0) :: First20Slot2Tail17
theorem First20Slot2Horner16 : horner PinnedGamma First20Slot2Tail16 = (word 1550372419 1691821925 518487559 27498204 2119754463 1878397217 698498896 859835891) := by
  rw [First20Slot2Tail16]
  exact horner_step _ _ _ _ _ First20Slot2Horner17 First20Slot2Cell16
def First20Slot2Tail15 : List WideExact := (word 240923131 0 0 0 0 0 0 0) :: First20Slot2Tail16
theorem First20Slot2Horner15 : horner PinnedGamma First20Slot2Tail15 = (word 1398587584 1110033121 846161083 438837056 952909218 1056977811 62953836 1358907387) := by
  rw [First20Slot2Tail15]
  exact horner_step _ _ _ _ _ First20Slot2Horner16 First20Slot2Cell15
def First20Slot2Tail14 : List WideExact := (word 1043094103 0 0 0 0 0 0 0) :: First20Slot2Tail15
theorem First20Slot2Horner14 : horner PinnedGamma First20Slot2Tail14 = (word 100019789 1924107661 1245882382 672746163 1344780365 424652124 975423364 1514216966) := by
  rw [First20Slot2Tail14]
  exact horner_step _ _ _ _ _ First20Slot2Horner15 First20Slot2Cell14
def First20Slot2Tail13 : List WideExact := (word 24778841 0 0 0 0 0 0 0) :: First20Slot2Tail14
theorem First20Slot2Horner13 : horner PinnedGamma First20Slot2Tail13 = (word 18167519 615602209 127236250 1354492283 503303109 5002826 775589598 983444572) := by
  rw [First20Slot2Tail13]
  exact horner_step _ _ _ _ _ First20Slot2Horner14 First20Slot2Cell13
def First20Slot2Tail12 : List WideExact := (word 846167599 0 0 0 0 0 0 0) :: First20Slot2Tail13
theorem First20Slot2Horner12 : horner PinnedGamma First20Slot2Tail12 = (word 1915326229 963016795 733123954 1377748642 1823569274 388302689 197054397 657964262) := by
  rw [First20Slot2Tail12]
  exact horner_step _ _ _ _ _ First20Slot2Horner13 First20Slot2Cell12
def First20Slot2Tail11 : List WideExact := (word 1016478435 0 0 0 0 0 0 0) :: First20Slot2Tail12
theorem First20Slot2Horner11 : horner PinnedGamma First20Slot2Tail11 = (word 429362703 1812745422 1436623023 66412578 1054504112 764075093 1271699222 1906289293) := by
  rw [First20Slot2Tail11]
  exact horner_step _ _ _ _ _ First20Slot2Horner12 First20Slot2Cell11
def First20Slot2Tail10 : List WideExact := (word 713726595 0 0 0 0 0 0 0) :: First20Slot2Tail11
theorem First20Slot2Horner10 : horner PinnedGamma First20Slot2Tail10 = (word 529448310 1336959032 185114735 597430533 1829720926 1047298945 510967674 1798767484) := by
  rw [First20Slot2Tail10]
  exact horner_step _ _ _ _ _ First20Slot2Horner11 First20Slot2Cell10
def First20Slot2Tail9 : List WideExact := (word 1526084850 0 0 0 0 0 0 0) :: First20Slot2Tail10
theorem First20Slot2Horner9 : horner PinnedGamma First20Slot2Tail9 = (word 1928420220 906772721 448723678 921733860 1002726596 2122288211 600539413 145767486) := by
  rw [First20Slot2Tail9]
  exact horner_step _ _ _ _ _ First20Slot2Horner10 First20Slot2Cell9
def First20Slot2Tail8 : List WideExact := (word 823421956 0 0 0 0 0 0 0) :: First20Slot2Tail9
theorem First20Slot2Horner8 : horner PinnedGamma First20Slot2Tail8 = (word 1434636463 647354848 1362756280 1382099514 574768138 1606447674 1647237800 41677179) := by
  rw [First20Slot2Tail8]
  exact horner_step _ _ _ _ _ First20Slot2Horner9 First20Slot2Cell8
def First20Slot2Tail7 : List WideExact := (word 188861962 0 0 0 0 0 0 0) :: First20Slot2Tail8
theorem First20Slot2Horner7 : horner PinnedGamma First20Slot2Tail7 = (word 1553456873 729678616 1148286482 1518584511 935402946 2027627982 585656969 2101381090) := by
  rw [First20Slot2Tail7]
  exact horner_step _ _ _ _ _ First20Slot2Horner8 First20Slot2Cell7
def First20Slot2Tail6 : List WideExact := (word 1375441282 0 0 0 0 0 0 0) :: First20Slot2Tail7
theorem First20Slot2Horner6 : horner PinnedGamma First20Slot2Tail6 = (word 2030304775 1673065694 1084906272 27459959 1633230524 1597383439 736970420 984517202) := by
  rw [First20Slot2Tail6]
  exact horner_step _ _ _ _ _ First20Slot2Horner7 First20Slot2Cell6
def First20Slot2Tail5 : List WideExact := (word 1711665587 0 0 0 0 0 0 0) :: First20Slot2Tail6
theorem First20Slot2Horner5 : horner PinnedGamma First20Slot2Tail5 = (word 1645224016 583784695 1225007466 1346872850 1341670687 2030723174 1204343526 408957971) := by
  rw [First20Slot2Tail5]
  exact horner_step _ _ _ _ _ First20Slot2Horner6 First20Slot2Cell5
def First20Slot2Tail4 : List WideExact := (word 177775942 0 0 0 0 0 0 0) :: First20Slot2Tail5
theorem First20Slot2Horner4 : horner PinnedGamma First20Slot2Tail4 = (word 1753919084 770691170 165804203 739158007 300533820 41440572 640131 1114063263) := by
  rw [First20Slot2Tail4]
  exact horner_step _ _ _ _ _ First20Slot2Horner5 First20Slot2Cell4
def First20Slot2Tail3 : List WideExact := (word 601322536 0 0 0 0 0 0 0) :: First20Slot2Tail4
theorem First20Slot2Horner3 : horner PinnedGamma First20Slot2Tail3 = (word 1082683441 1405361729 83134948 1062431571 1379138382 1450812599 72025054 1854280673) := by
  rw [First20Slot2Tail3]
  exact horner_step _ _ _ _ _ First20Slot2Horner4 First20Slot2Cell3
def First20Slot2Tail2 : List WideExact := (word 775471745 0 0 0 0 0 0 0) :: First20Slot2Tail3
theorem First20Slot2Horner2 : horner PinnedGamma First20Slot2Tail2 = (word 2062737861 867858931 355135299 2147088801 1498527879 473473173 1141929621 780607641) := by
  rw [First20Slot2Tail2]
  exact horner_step _ _ _ _ _ First20Slot2Horner3 First20Slot2Cell2
def First20Slot2Tail1 : List WideExact := (word 881623164 0 0 0 0 0 0 0) :: First20Slot2Tail2
theorem First20Slot2Horner1 : horner PinnedGamma First20Slot2Tail1 = (word 1543108720 556924976 1287328745 605484773 1739966187 367247877 264975741 29229258) := by
  rw [First20Slot2Tail1]
  exact horner_step _ _ _ _ _ First20Slot2Horner2 First20Slot2Cell1
def First20Slot2Tail0 : List WideExact := (word 720475959 0 0 0 0 0 0 0) :: First20Slot2Tail1
theorem First20Slot2Horner0 : horner PinnedGamma First20Slot2Tail0 = (word 1810666200 389217614 1954060416 1095649022 1884416590 1371090185 1225693886 1769132344) := by
  rw [First20Slot2Tail0]
  exact horner_step _ _ _ _ _ First20Slot2Horner1 First20Slot2Cell0
theorem First20Slot2Spine : List.ofFn First20Slot2 = First20Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First20Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨71479,by omega⟩ : Fin 262144) 2) = (word 1810666200 389217614 1954060416 1095649022 1884416590 1371090185 1225693886 1769132344) := by
  rw [first_batched_horner,First20Word2,First20Slot2Spine,First20Slot2Horner0]
#print axioms First20Slot2Actual
end AspisRefine.PinnedArithmetic
