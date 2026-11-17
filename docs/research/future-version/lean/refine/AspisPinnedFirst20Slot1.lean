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
theorem First20Slot1Cell28 : (word 2122279915 2032211543 974554862 725133972 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 2122279915 2032211543 974554862 725133972 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First20Slot1Cell27 : (word 1775758589 1532043197 417518524 1193973684 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2122279915 2032211543 974554862 725133972 0 0 0 0) = (word 1762446629 1385952955 642131287 1271675863 274399571 240520958 1521672490 2116744233) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (978112340499555626) 1762446629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9724801612172564388) 1385952955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2347007233753196557) 642131287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7110163789205699391) 1271675863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (981804816883440836) 274399571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9800383743239791822) 240520958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1501488256465119728) 1521672490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5447801558663560922) 2116744233 2147483647).mpr (by norm_num)
theorem First20Slot1Cell26 : (word 825955677 1065429324 1168630567 1380513662 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1762446629 1385952955 642131287 1271675863 274399571 240520958 1521672490 2116744233) = (word 579158011 1896152329 1815545219 711762878 1648183829 406358003 761639948 975490444) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8840669933321454357) 579158011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22598490730942500312) 1896152329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-309530079085568653) 1815545219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11734271181052420300) 711762878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3541031261151308690) 1648183829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18775987691971747144) 406358003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (509655412019061313) 761639948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10291664804112113745) 975490444 2147483647).mpr (by norm_num)
theorem First20Slot1Cell25 : (word 416221675 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 579158011 1896152329 1815545219 711762878 1648183829 406358003 761639948 975490444) = (word 896817238 749656851 1254549772 1492199869 130541917 477227332 1192240670 542298021) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1107367873167185212) 896817238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20610815707634873264) 749656851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3037270845731491216) 1254549772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11814393491759749417) 1492199869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-749669178631872088) 130541917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15397911246473866204) 477227332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4726131622953547462) 1192240670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10112031477394342280) 542298021 2147483647).mpr (by norm_num)
theorem First20Slot1Cell24 : (word 1053014023 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 896817238 749656851 1254549772 1492199869 130541917 477227332 1192240670 542298021) = (word 1897062550 2090040175 420654764 29223082 1767304683 1616884948 244232466 2031845636) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2032782995873682606) 1897062550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17923365692134543143) 2090040175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1080359367793329262) 420654764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8862812998591305146) 29223082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (213475645251524604) 1767304683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12678994494343219248) 1616884948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1520384356787140105) 244232466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8643274319284492445) 2031845636 2147483647).mpr (by norm_num)
theorem First20Slot1Cell23 : (word 1554419663 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1897062550 2090040175 420654764 29223082 1767304683 1616884948 244232466 2031845636) = (word 1441310487 2068568634 1083885536 132403720 440259261 851120626 31098879 1112242515) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9017989523355381124) 1441310487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16985014543528628414) 2068568634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-210404324173296867) 1083885536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14086329986611604746) 132403720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4408454406222526824) 440259261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17366381269066678893) 851120626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1274278749193124980) 31098879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10380363672088120779) 1112242515 2147483647).mpr (by norm_num)
theorem First20Slot1Cell22 : (word 2122788582 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1441310487 2068568634 1083885536 132403720 440259261 851120626 31098879 1112242515) = (word 1055667016 91399284 279911085 569774667 1786520800 1390845125 220850372 1471536160) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4295869678457704266) 1055667016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12730852660217413211) 91399284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-351322274907855316) 279911085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9429362143473331319) 569774667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3298844716798584713) 1786520800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12685076586564794590) 1390845125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1168590801257271931) 220850372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7484216189006859822) 1471536160 2147483647).mpr (by norm_num)
theorem First20Slot1Cell21 : (word 120101042 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1055667016 91399284 279911085 569774667 1786520800 1390845125 220850372 1471536160) = (word 1746819862 748333992 1623562149 417795421 1307823256 750314628 1708409835 850340063) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7444727543522896996) 1746819862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12551202277127160756) 748333992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (859636994700574992) 1623562149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9628263682876776382) 417795421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1930997051893720122) 1307823256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10570382999874293207) 750314628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1114893051461007686) 1708409835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8282550518422444349) 850340063 2147483647).mpr (by norm_num)
theorem First20Slot1Cell20 : (word 439943088 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1746819862 748333992 1623562149 417795421 1307823256 750314628 1708409835 850340063) = (word 997817536 1044912593 612452443 418275438 1093931472 652567827 1488589810 1590279068) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4203120804542579851) 997817536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23036904668439579729) 1044912593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5914540512753742293) 612452443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12020117091866529485) 418275438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5628979547437777833) 1093931472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17425583761621069017) 652567827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6704379482110990517) 1488589810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9790652665108821543) 1590279068 2147483647).mpr (by norm_num)
theorem First20Slot1Cell19 : (word 584684470 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 997817536 1044912593 612452443 418275438 1093931472 652567827 1488589810 1590279068) = (word 1953286203 459786758 1274052669 1850949839 1525775705 1549839072 1039334274 109177920) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3921328742608961621) 1953286203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19593815250816818097) 459786758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1302831104596071492) 1274052669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10809435099532990694) 1850949839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-688937356151967974) 1525775705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15885666861089961773) 1549839072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2749344858125874776) 1039334274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8570953695265399371) 109177920 2147483647).mpr (by norm_num)
theorem First20Slot1Cell18 : (word 422722241 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1953286203 459786758 1274052669 1850949839 1525775705 1549839072 1039334274 109177920) = (word 1536632264 50092412 2003494897 1045482687 326300284 776608924 1022485761 1806380696) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10573778444466336) 1536632264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20816446751570827624) 50092412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4535143890013570371) 2003494897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13553729636917035558) 1045482687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4412003679914018442) 326300284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15252867433148446813) 776608924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3371771138250900744) 1022485761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11977148191746059505) 1806380696 2147483647).mpr (by norm_num)
theorem First20Slot1Cell17 : (word 1850930168 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1536632264 50092412 2003494897 1045482687 326300284 776608924 1022485761 1806380696) = (word 379011025 675308652 1813002565 33229180 1458108941 1769265202 767950674 1651317470) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4485126027817517942) 379011025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22000818338959928570) 675308652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1887321100957646896) 1813002565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10246175428022080754) 33229180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-668514554808430862) 1458108941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15997615458705404719) 1769265202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3262534782381738783) 767950674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10943456089851505714) 1651317470 2147483647).mpr (by norm_num)
theorem First20Slot1Cell16 : (word 402179090 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 379011025 675308652 1813002565 33229180 1458108941 1769265202 767950674 1651317470) = (word 1747634789 146435951 806496621 1735354455 1983524025 896291676 639366011 1382108533) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3882867531887658676) 1747634789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19954527382905355662) 146435951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (791282372503651117) 806496621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11880814422470239435) 1735354455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1912034109190046077) 1983524025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15233363610976437340) 896291676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4054758608633669769) 639366011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10735298753774381766) 1382108533 2147483647).mpr (by norm_num)
theorem First20Slot1Cell15 : (word 630312714 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1747634789 146435951 806496621 1735354455 1983524025 896291676 639366011 1382108533) = (word 1916793280 441595526 57641881 1547601834 1999663 219017250 1761579874 1259625585) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6799915618796814281) 1916793280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19563525938850496545) 441595526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3414757242286128219) 57641881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12299133445612760639) 1547601834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29527378309723442) 1999663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14525422405324937903) 219017250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2286313196615260136) 1761579874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11450534548258122605) 1259625585 2147483647).mpr (by norm_num)
theorem First20Slot1Cell14 : (word 1172422925 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1916793280 441595526 57641881 1547601834 1999663 219017250 1761579874 1259625585) = (word 1573256282 1361857146 894751035 160429299 990767327 1989076058 586677219 997700003) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5354870235236753261) 1573256282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18650362906054852087) 1361857146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (877800034848451653) 894751035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9261869501761088118) 160429299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (389412797068277535) 990767327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14946240953214006893) 1989076058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (59628558390152236) 586677219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8062815995341697222) 997700003 2147483647).mpr (by norm_num)
theorem First20Slot1Cell13 : (word 1701979119 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1573256282 1361857146 894751035 160429299 990767327 1989076058 586677219 997700003) = (word 2087823921 664528488 1787588718 619127582 385431477 683295125 1017889239 1188517686) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3348060379499523955) 2087823921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15908509272243119258) 664528488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (326698729115163368) 1787588718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12249761376153065720) 619127582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-667816456192108860) 385431477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14861990562083993145) 683295125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1880862573158952128) 1017889239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9477642827074151253) 1188517686 2147483647).mpr (by norm_num)
theorem First20Slot1Cell12 : (word 32300955 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2087823921 664528488 1787588718 619127582 385431477 683295125 1017889239 1188517686) = (word 338129649 1973546539 165521124 1024315093 496723871 583801465 1121408193 2035394647) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (110992473589992655) 338129649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19974923056982757575) 1973546539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3567967225511262288) 165521124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10251864031589691081) 1024315093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2273189877686430546) 496723871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15778188462540018903) 583801465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4317646380291103677) 1121408193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9473187679821798484) 2035394647 2147483647).mpr (by norm_num)
theorem First20Slot1Cell11 : (word 678172555 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 338129649 1973546539 165521124 1024315093 496723871 583801465 1121408193 2035394647) = (word 258944897 1423110052 2128354004 1942751831 1390432862 1218479510 1295107346 1224358823) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12514398748622236101) 258944897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18382561713831213737) 1423110052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3979582695954924137) 2128354004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10960889128313568552) 1942751831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8108652493800488105) 1390432862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15815629280066910081) 1218479510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1818804068723906969) 1295107346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9138434017548681473) 1224358823 2147483647).mpr (by norm_num)
theorem First20Slot1Cell10 : (word 226082487 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 258944897 1423110052 2128354004 1942751831 1390432862 1218479510 1295107346 1224358823) = (word 814460388 1662343413 1433779628 1086116138 1187359944 121112745 1979926252 846349798) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6188491710229672258) 814460388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27470098179675033455) 1662343413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (656704086984070118) 1433779628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15099964826117545252) 1086116138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3014429921604764449) 1187359944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19021850946947884886) 121112745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2784407434456391502) 1979926252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14532147096374028367) 846349798 2147483647).mpr (by norm_num)
theorem First20Slot1Cell9 : (word 110750103 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 814460388 1662343413 1433779628 1086116138 1187359944 121112745 1979926252 846349798) = (word 1460544118 1740313116 1672862719 44936548 66899231 1640238938 568017291 798732798) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (978915380970030530) 1460544118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24983384366466822826) 1740313116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3730119160243274949) 1672862719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12388456181718607580) 44936548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2039591032099742373) 66899231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18169608707954260386) 1640238938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4935476033410209519) 568017291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10198256543112935782) 798732798 2147483647).mpr (by norm_num)
theorem First20Slot1Cell8 : (word 1829249574 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1460544118 1740313116 1672862719 44936548 66899231 1640238938 568017291 798732798) = (word 1514720476 1598020732 728487947 1693629703 745775731 413155372 1394238680 538409245) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-970592367034153448) 1514720476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16297340953736792569) 1598020732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-73676130225792987) 728487947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10887989522901953396) 1693629703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-845555383712109892) 745775731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14803791358388403340) 413155372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2352263731159797259) 1394238680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8973740553921705505) 538409245 2147483647).mpr (by norm_num)
theorem First20Slot1Cell7 : (word 580728068 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1514720476 1598020732 728487947 1693629703 745775731 413155372 1394238680 538409245) = (word 108802326 1548427185 1122516096 1101797837 428425109 34403053 775323339 839931170) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2591437186810677793) 108802326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20252394775726863407) 1548427185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1990529619608513591) 1122516096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11799124070890358819) 1101797837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (692563938294909214) 428425109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15858704686990365474) 34403053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1546704739382099779) 775323339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9758635478478032537) 839931170 2147483647).mpr (by norm_num)
theorem First20Slot1Cell6 : (word 97414014 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 108802326 1548427185 1122516096 1101797837 428425109 34403053 775323339 839931170) = (word 71327424 960161277 779717635 754973476 2143231535 526472578 1203201789 1896658914) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4340710679884662404) 71327424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15607117559806797956) 960161277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-393966869378705005) 779717635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7977602770244187195) 754973476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3371312516330046481) 2143231535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11379864575848908908) 526472578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (984794170883441876) 1203201789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7464561076917359201) 1896658914 2147483647).mpr (by norm_num)
theorem First20Slot1Cell5 : (word 41581486 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 71327424 960161277 779717635 754973476 2143231535 526472578 1203201789 1896658914) = (word 1963213299 1777426172 880313543 1609014515 666423792 515137756 1695481113 631477764) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6942821537242679100) 1963213299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20944404381721062742) 1777426172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1362445428484195067) 880313543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11655634376655722885) 1609014515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3015879920264024177) 666423792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15342033943207652269) 515137756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3106650139374446954) 1695481113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9972914662889866218) 631477764 2147483647).mpr (by norm_num)
theorem First20Slot1Cell4 : (word 1355801220 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1963213299 1777426172 880313543 1609014515 666423792 515137756 1695481113 631477764) = (word 1930320455 423982218 981071334 1170760819 978253461 1490668771 282567039 18763142) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1436092303605602569) 1930320455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22979257105697473368) 423982218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2675311503946070687) 981071334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13187346502839871716) 1170760819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1816422445060751719) 978253461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18425799789597597262) 1490668771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2349742395267986682) 282567039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10637212161956404559) 18763142 2147483647).mpr (by norm_num)
theorem First20Slot1Cell3 : (word 1529798725 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1930320455 423982218 981071334 1170760819 978253461 1490668771 282567039 18763142) = (word 701341956 1359688829 144468792 41161322 258100700 1433356785 373631857 470590064) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-257887878788020138) 701341956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13026439107444525511) 1359688829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3062236106521963568) 144468792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9981104520684113676) 41161322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3051743928885599229) 258100700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10588545055739029166) 1433356785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2020246708020212758) 373631857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8716920315186983103) 470590064 2147483647).mpr (by norm_num)
theorem First20Slot1Cell2 : (word 1035337475 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 701341956 1359688829 144468792 41161322 258100700 1433356785 373631857 470590064) = (word 975903627 1733974884 1812658062 1221391340 842068376 1673228536 504781219 1173435798) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3561831288064741141) 975903627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8075889988190057747) 1733974884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2025406668803516204) 1812658062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7477669909128866199) 1221391340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2227022048838753509) 842068376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8769678015296905621) 1673228536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-642460944853938358) 504781219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5176313778111072684) 1173435798 2147483647).mpr (by norm_num)
theorem First20Slot1Cell1 : (word 534701151 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 975903627 1733974884 1812658062 1221391340 842068376 1673228536 504781219 1173435798) = (word 910568569 1882391335 785427519 155760744 95694410 1593725893 680589224 119503409) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6751114429734602217) 910568569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21063193573631198521) 1882391335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-817546458839273320) 785427519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13732819498625346367) 155760744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4013420181201535213) 95694410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16830398857943393940) 1593725893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1283786993535229112) 680589224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12606325334153504251) 119503409 2147483647).mpr (by norm_num)
theorem First20Slot1Cell0 : (word 1228789446 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 910568569 1882391335 785427519 155760744 95694410 1593725893 680589224 119503409) = (word 709210235 1612485647 649529171 2132862461 2379899 332379847 310661673 258998742) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-433351736715061581) 709210235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12063663401382385704) 1612485647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1072976212718060624) 649529171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9456122338193644455) 2132862461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-571467884765587838) 2379899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11644798492871389620) 332379847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (722912441217038359) 310661673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6780707784204496441) 258998742 2147483647).mpr (by norm_num)
def First20Slot1Tail29 : List WideExact := []
theorem First20Slot1Horner29 : horner PinnedGamma First20Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First20Slot1Tail28 : List WideExact := (word 2122279915 2032211543 974554862 725133972 0 0 0 0) :: First20Slot1Tail29
theorem First20Slot1Horner28 : horner PinnedGamma First20Slot1Tail28 = (word 2122279915 2032211543 974554862 725133972 0 0 0 0) := by
  rw [First20Slot1Tail28]
  exact horner_step _ _ _ _ _ First20Slot1Horner29 First20Slot1Cell28
def First20Slot1Tail27 : List WideExact := (word 1775758589 1532043197 417518524 1193973684 0 0 0 0) :: First20Slot1Tail28
theorem First20Slot1Horner27 : horner PinnedGamma First20Slot1Tail27 = (word 1762446629 1385952955 642131287 1271675863 274399571 240520958 1521672490 2116744233) := by
  rw [First20Slot1Tail27]
  exact horner_step _ _ _ _ _ First20Slot1Horner28 First20Slot1Cell27
def First20Slot1Tail26 : List WideExact := (word 825955677 1065429324 1168630567 1380513662 0 0 0 0) :: First20Slot1Tail27
theorem First20Slot1Horner26 : horner PinnedGamma First20Slot1Tail26 = (word 579158011 1896152329 1815545219 711762878 1648183829 406358003 761639948 975490444) := by
  rw [First20Slot1Tail26]
  exact horner_step _ _ _ _ _ First20Slot1Horner27 First20Slot1Cell26
def First20Slot1Tail25 : List WideExact := (word 416221675 0 0 0 0 0 0 0) :: First20Slot1Tail26
theorem First20Slot1Horner25 : horner PinnedGamma First20Slot1Tail25 = (word 896817238 749656851 1254549772 1492199869 130541917 477227332 1192240670 542298021) := by
  rw [First20Slot1Tail25]
  exact horner_step _ _ _ _ _ First20Slot1Horner26 First20Slot1Cell25
def First20Slot1Tail24 : List WideExact := (word 1053014023 0 0 0 0 0 0 0) :: First20Slot1Tail25
theorem First20Slot1Horner24 : horner PinnedGamma First20Slot1Tail24 = (word 1897062550 2090040175 420654764 29223082 1767304683 1616884948 244232466 2031845636) := by
  rw [First20Slot1Tail24]
  exact horner_step _ _ _ _ _ First20Slot1Horner25 First20Slot1Cell24
def First20Slot1Tail23 : List WideExact := (word 1554419663 0 0 0 0 0 0 0) :: First20Slot1Tail24
theorem First20Slot1Horner23 : horner PinnedGamma First20Slot1Tail23 = (word 1441310487 2068568634 1083885536 132403720 440259261 851120626 31098879 1112242515) := by
  rw [First20Slot1Tail23]
  exact horner_step _ _ _ _ _ First20Slot1Horner24 First20Slot1Cell23
def First20Slot1Tail22 : List WideExact := (word 2122788582 0 0 0 0 0 0 0) :: First20Slot1Tail23
theorem First20Slot1Horner22 : horner PinnedGamma First20Slot1Tail22 = (word 1055667016 91399284 279911085 569774667 1786520800 1390845125 220850372 1471536160) := by
  rw [First20Slot1Tail22]
  exact horner_step _ _ _ _ _ First20Slot1Horner23 First20Slot1Cell22
def First20Slot1Tail21 : List WideExact := (word 120101042 0 0 0 0 0 0 0) :: First20Slot1Tail22
theorem First20Slot1Horner21 : horner PinnedGamma First20Slot1Tail21 = (word 1746819862 748333992 1623562149 417795421 1307823256 750314628 1708409835 850340063) := by
  rw [First20Slot1Tail21]
  exact horner_step _ _ _ _ _ First20Slot1Horner22 First20Slot1Cell21
def First20Slot1Tail20 : List WideExact := (word 439943088 0 0 0 0 0 0 0) :: First20Slot1Tail21
theorem First20Slot1Horner20 : horner PinnedGamma First20Slot1Tail20 = (word 997817536 1044912593 612452443 418275438 1093931472 652567827 1488589810 1590279068) := by
  rw [First20Slot1Tail20]
  exact horner_step _ _ _ _ _ First20Slot1Horner21 First20Slot1Cell20
def First20Slot1Tail19 : List WideExact := (word 584684470 0 0 0 0 0 0 0) :: First20Slot1Tail20
theorem First20Slot1Horner19 : horner PinnedGamma First20Slot1Tail19 = (word 1953286203 459786758 1274052669 1850949839 1525775705 1549839072 1039334274 109177920) := by
  rw [First20Slot1Tail19]
  exact horner_step _ _ _ _ _ First20Slot1Horner20 First20Slot1Cell19
def First20Slot1Tail18 : List WideExact := (word 422722241 0 0 0 0 0 0 0) :: First20Slot1Tail19
theorem First20Slot1Horner18 : horner PinnedGamma First20Slot1Tail18 = (word 1536632264 50092412 2003494897 1045482687 326300284 776608924 1022485761 1806380696) := by
  rw [First20Slot1Tail18]
  exact horner_step _ _ _ _ _ First20Slot1Horner19 First20Slot1Cell18
def First20Slot1Tail17 : List WideExact := (word 1850930168 0 0 0 0 0 0 0) :: First20Slot1Tail18
theorem First20Slot1Horner17 : horner PinnedGamma First20Slot1Tail17 = (word 379011025 675308652 1813002565 33229180 1458108941 1769265202 767950674 1651317470) := by
  rw [First20Slot1Tail17]
  exact horner_step _ _ _ _ _ First20Slot1Horner18 First20Slot1Cell17
def First20Slot1Tail16 : List WideExact := (word 402179090 0 0 0 0 0 0 0) :: First20Slot1Tail17
theorem First20Slot1Horner16 : horner PinnedGamma First20Slot1Tail16 = (word 1747634789 146435951 806496621 1735354455 1983524025 896291676 639366011 1382108533) := by
  rw [First20Slot1Tail16]
  exact horner_step _ _ _ _ _ First20Slot1Horner17 First20Slot1Cell16
def First20Slot1Tail15 : List WideExact := (word 630312714 0 0 0 0 0 0 0) :: First20Slot1Tail16
theorem First20Slot1Horner15 : horner PinnedGamma First20Slot1Tail15 = (word 1916793280 441595526 57641881 1547601834 1999663 219017250 1761579874 1259625585) := by
  rw [First20Slot1Tail15]
  exact horner_step _ _ _ _ _ First20Slot1Horner16 First20Slot1Cell15
def First20Slot1Tail14 : List WideExact := (word 1172422925 0 0 0 0 0 0 0) :: First20Slot1Tail15
theorem First20Slot1Horner14 : horner PinnedGamma First20Slot1Tail14 = (word 1573256282 1361857146 894751035 160429299 990767327 1989076058 586677219 997700003) := by
  rw [First20Slot1Tail14]
  exact horner_step _ _ _ _ _ First20Slot1Horner15 First20Slot1Cell14
def First20Slot1Tail13 : List WideExact := (word 1701979119 0 0 0 0 0 0 0) :: First20Slot1Tail14
theorem First20Slot1Horner13 : horner PinnedGamma First20Slot1Tail13 = (word 2087823921 664528488 1787588718 619127582 385431477 683295125 1017889239 1188517686) := by
  rw [First20Slot1Tail13]
  exact horner_step _ _ _ _ _ First20Slot1Horner14 First20Slot1Cell13
def First20Slot1Tail12 : List WideExact := (word 32300955 0 0 0 0 0 0 0) :: First20Slot1Tail13
theorem First20Slot1Horner12 : horner PinnedGamma First20Slot1Tail12 = (word 338129649 1973546539 165521124 1024315093 496723871 583801465 1121408193 2035394647) := by
  rw [First20Slot1Tail12]
  exact horner_step _ _ _ _ _ First20Slot1Horner13 First20Slot1Cell12
def First20Slot1Tail11 : List WideExact := (word 678172555 0 0 0 0 0 0 0) :: First20Slot1Tail12
theorem First20Slot1Horner11 : horner PinnedGamma First20Slot1Tail11 = (word 258944897 1423110052 2128354004 1942751831 1390432862 1218479510 1295107346 1224358823) := by
  rw [First20Slot1Tail11]
  exact horner_step _ _ _ _ _ First20Slot1Horner12 First20Slot1Cell11
def First20Slot1Tail10 : List WideExact := (word 226082487 0 0 0 0 0 0 0) :: First20Slot1Tail11
theorem First20Slot1Horner10 : horner PinnedGamma First20Slot1Tail10 = (word 814460388 1662343413 1433779628 1086116138 1187359944 121112745 1979926252 846349798) := by
  rw [First20Slot1Tail10]
  exact horner_step _ _ _ _ _ First20Slot1Horner11 First20Slot1Cell10
def First20Slot1Tail9 : List WideExact := (word 110750103 0 0 0 0 0 0 0) :: First20Slot1Tail10
theorem First20Slot1Horner9 : horner PinnedGamma First20Slot1Tail9 = (word 1460544118 1740313116 1672862719 44936548 66899231 1640238938 568017291 798732798) := by
  rw [First20Slot1Tail9]
  exact horner_step _ _ _ _ _ First20Slot1Horner10 First20Slot1Cell9
def First20Slot1Tail8 : List WideExact := (word 1829249574 0 0 0 0 0 0 0) :: First20Slot1Tail9
theorem First20Slot1Horner8 : horner PinnedGamma First20Slot1Tail8 = (word 1514720476 1598020732 728487947 1693629703 745775731 413155372 1394238680 538409245) := by
  rw [First20Slot1Tail8]
  exact horner_step _ _ _ _ _ First20Slot1Horner9 First20Slot1Cell8
def First20Slot1Tail7 : List WideExact := (word 580728068 0 0 0 0 0 0 0) :: First20Slot1Tail8
theorem First20Slot1Horner7 : horner PinnedGamma First20Slot1Tail7 = (word 108802326 1548427185 1122516096 1101797837 428425109 34403053 775323339 839931170) := by
  rw [First20Slot1Tail7]
  exact horner_step _ _ _ _ _ First20Slot1Horner8 First20Slot1Cell7
def First20Slot1Tail6 : List WideExact := (word 97414014 0 0 0 0 0 0 0) :: First20Slot1Tail7
theorem First20Slot1Horner6 : horner PinnedGamma First20Slot1Tail6 = (word 71327424 960161277 779717635 754973476 2143231535 526472578 1203201789 1896658914) := by
  rw [First20Slot1Tail6]
  exact horner_step _ _ _ _ _ First20Slot1Horner7 First20Slot1Cell6
def First20Slot1Tail5 : List WideExact := (word 41581486 0 0 0 0 0 0 0) :: First20Slot1Tail6
theorem First20Slot1Horner5 : horner PinnedGamma First20Slot1Tail5 = (word 1963213299 1777426172 880313543 1609014515 666423792 515137756 1695481113 631477764) := by
  rw [First20Slot1Tail5]
  exact horner_step _ _ _ _ _ First20Slot1Horner6 First20Slot1Cell5
def First20Slot1Tail4 : List WideExact := (word 1355801220 0 0 0 0 0 0 0) :: First20Slot1Tail5
theorem First20Slot1Horner4 : horner PinnedGamma First20Slot1Tail4 = (word 1930320455 423982218 981071334 1170760819 978253461 1490668771 282567039 18763142) := by
  rw [First20Slot1Tail4]
  exact horner_step _ _ _ _ _ First20Slot1Horner5 First20Slot1Cell4
def First20Slot1Tail3 : List WideExact := (word 1529798725 0 0 0 0 0 0 0) :: First20Slot1Tail4
theorem First20Slot1Horner3 : horner PinnedGamma First20Slot1Tail3 = (word 701341956 1359688829 144468792 41161322 258100700 1433356785 373631857 470590064) := by
  rw [First20Slot1Tail3]
  exact horner_step _ _ _ _ _ First20Slot1Horner4 First20Slot1Cell3
def First20Slot1Tail2 : List WideExact := (word 1035337475 0 0 0 0 0 0 0) :: First20Slot1Tail3
theorem First20Slot1Horner2 : horner PinnedGamma First20Slot1Tail2 = (word 975903627 1733974884 1812658062 1221391340 842068376 1673228536 504781219 1173435798) := by
  rw [First20Slot1Tail2]
  exact horner_step _ _ _ _ _ First20Slot1Horner3 First20Slot1Cell2
def First20Slot1Tail1 : List WideExact := (word 534701151 0 0 0 0 0 0 0) :: First20Slot1Tail2
theorem First20Slot1Horner1 : horner PinnedGamma First20Slot1Tail1 = (word 910568569 1882391335 785427519 155760744 95694410 1593725893 680589224 119503409) := by
  rw [First20Slot1Tail1]
  exact horner_step _ _ _ _ _ First20Slot1Horner2 First20Slot1Cell1
def First20Slot1Tail0 : List WideExact := (word 1228789446 0 0 0 0 0 0 0) :: First20Slot1Tail1
theorem First20Slot1Horner0 : horner PinnedGamma First20Slot1Tail0 = (word 709210235 1612485647 649529171 2132862461 2379899 332379847 310661673 258998742) := by
  rw [First20Slot1Tail0]
  exact horner_step _ _ _ _ _ First20Slot1Horner1 First20Slot1Cell0
theorem First20Slot1Spine : List.ofFn First20Slot1 = First20Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First20Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨71479,by omega⟩ : Fin 262144) 1) = (word 709210235 1612485647 649529171 2132862461 2379899 332379847 310661673 258998742) := by
  rw [first_batched_horner,First20Word1,First20Slot1Spine,First20Slot1Horner0]
#print axioms First20Slot1Actual
end AspisRefine.PinnedArithmetic
