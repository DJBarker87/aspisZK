import AspisPinnedFirst01Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First01Slot0Cell28 : (word 824265753 951736784 686888365 2030971601 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 824265753 951736784 686888365 2030971601 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First01Slot0Cell27 : (word 818624039 1640421272 624640254 737238132 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 824265753 951736784 686888365 2030971601 0 0 0 0) = (word 223219121 1019271964 230878256 246014785 1628157777 1333209322 1103602583 348086694) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5094936404329774841) 223219121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9209576025252618727) 1019271964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-313422652478460756) 230878256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5709418685516613417) 246014785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2414443779981353223) 1628157777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6410492642601852601) 1333209322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1587348798985310659) 1103602583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6301945383439654341) 348086694 2147483647).mpr (by norm_num)
theorem First01Slot0Cell26 : (word 1592339683 1513263162 655619598 754984084 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 223219121 1019271964 230878256 246014785 1628157777 1333209322 1103602583 348086694) = (word 369331045 293164798 1567718706 1108308127 121731240 43870164 638240332 249940108) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-400269717113167419) 369331045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13576498290729845876) 293164798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1347540288491135921) 1567718706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9839386187485570407) 1108308127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1207648293131951413) 121731240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10953189465532289087) 43870164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2470870538570313464) 638240332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6812246697550404604) 249940108 2147483647).mpr (by norm_num)
theorem First01Slot0Cell25 : (word 1152152954 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 369331045 293164798 1567718706 1108308127 121731240 43870164 638240332 249940108) = (word 2051565542 1632048006 523689298 1605134884 574623138 1719430005 708565022 1880869700) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (505283220355557140) 2051565542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12957663839387735628) 1632048006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1969968261953578477) 523689298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5269555355979479241) 1605134884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (850058759171999170) 574623138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7824369569498197534) 1719430005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2448904718689457250) 708565022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6175415062228161716) 1880869700 2147483647).mpr (by norm_num)
theorem First01Slot0Cell24 : (word 681444713 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2051565542 1632048006 523689298 1605134884 574623138 1719430005 708565022 1880869700) = (word 1745775642 262384019 1367218751 1079476054 579552554 1209454991 916753053 1903063252) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13043794968389867278) 1745775642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20746227296406395377) 262384019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2639370233881561923) 1367218751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14696229639105315159) 1079476054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5957654544310144088) 579552554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18799211046937453531) 1209454991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1932572577284731992) 916753053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12775635680413226725) 1903063252 2147483647).mpr (by norm_num)
theorem First01Slot0Cell23 : (word 801308460 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1745775642 262384019 1367218751 1079476054 579552554 1209454991 916753053 1903063252) = (word 233106127 213697356 1532498817 2146113720 2121584260 687464204 1424435634 338356964) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7220522506316296002) 233106127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20897675359336913214) 213697356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (707345848877847783) 1532498817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11493529763770312669) 2146113720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1876821523339383556) 2121584260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16433128566471620686) 687464204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1752995676326682915) 1424435634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11253547137265412067) 338356964 2147483647).mpr (by norm_num)
theorem First01Slot0Cell22 : (word 1620452227 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 233106127 213697356 1532498817 2146113720 2121584260 687464204 1424435634 338356964) = (word 886473552 1908747961 1233080873 452196012 1363924033 580026577 280053381 1602889191) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-785256931129157286) 886473552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23267112021453858941) 1908747961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4625036191054460502) 1233080873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12230044284945974708) 452196012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2729607694880656584) 1363924033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13982102441630216352) 580026577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4395228162535148816) 280053381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11808447421037024554) 1602889191 2147483647).mpr (by norm_num)
theorem First01Slot0Cell21 : (word 599471560 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 886473552 1908747961 1233080873 452196012 1363924033 580026577 280053381 1602889191) = (word 15275932 1395973993 1625234057 1459691319 1653560847 1427462142 1264676498 586479888) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6209693628097126778) 15275932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17073721055737072056) 1395973993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (583982014486129009) 1625234057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11017823371046078271) 1459691319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4161019883207972572) 1653560847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14501197431638074244) 1427462142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2326910807529208952) 1264676498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9296868424014282728) 586479888 2147483647).mpr (by norm_num)
theorem First01Slot0Cell20 : (word 532591140 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 15275932 1395973993 1625234057 1459691319 1653560847 1427462142 1264676498 586479888) = (word 1915757349 1578799951 138986218 963527576 1711982062 19557689 282272664 1256783110) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2871460685976234058) 1915757349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23199138258116331681) 1578799951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1225058636712653372) 138986218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13878031798182406861) 963527576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-868505551218810796) 1711982062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16176951904363496733) 19557689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3087343510502915702) 282272664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12302973012938791801) 1256783110 2147483647).mpr (by norm_num)
theorem First01Slot0Cell19 : (word 1065500828 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1915757349 1578799951 138986218 963527576 1711982062 19557689 282272664 1256783110) = (word 70599843 561909433 33847160 1012046995 695953296 1443738279 1855309628 710607018) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5804425859266760250) 70599843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14052456119011727856) 561909433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2777541768377063532) 33847160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10231651148840197004) 1012046995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1308657451246159462) 695953296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12876115316663084371) 1443738279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1569832894527140310) 1855309628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7783263609044571809) 710607018 2147483647).mpr (by norm_num)
theorem First01Slot0Cell18 : (word 1314476831 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 70599843 561909433 33847160 1012046995 695953296 1443738279 1855309628 710607018) = (word 1719593195 2069683684 1032176070 493996648 1058601321 133475122 951763031 53487560) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4428054952045829642) 1719593195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17341366511034108916) 2069683684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1330285978489585184) 1032176070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10203785387633772775) 493996648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-701501761599213137) 1058601321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13046076869212551066) 133475122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (63664219546346445) 951763031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8148418882307500076) 53487560 2147483647).mpr (by norm_num)
theorem First01Slot0Cell17 : (word 1361991170 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1719593195 2069683684 1032176070 493996648 1058601321 133475122 951763031 53487560) = (word 991710979 1934747520 616895800 2020493449 121982336 1124785797 609177650 17569664) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4320147150638141727) 991710979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16002653556438480446) 1934747520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4767152741186563301) 616895800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10066109813119141234) 2020493449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3947374577406280952) 121982336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13629253694808732278) 1124785797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4552049345892388523) 609177650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6987249544201024157) 17569664 2147483647).mpr (by norm_num)
theorem First01Slot0Cell16 : (word 727629238 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 991710979 1934747520 616895800 2020493449 121982336 1124785797 609177650 17569664) = (word 300392410 75653199 1893483328 1694633882 995435844 880189242 470653014 446492612) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6092662583016122231) 300392410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14974229679050068783) 75653199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1942547339348089784) 1893483328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10907551851239128668) 1694633882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3075815954447064602) 995435844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12374410022447294083) 880189242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2036048048616860118) 470653014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9468223370350897607) 446492612 2147483647).mpr (by norm_num)
theorem First01Slot0Cell15 : (word 396323365 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 300392410 75653199 1893483328 1694633882 995435844 880189242 470653014 446492612) = (word 1101668161 1329691535 80905726 619640104 1805595370 1932256669 305963117 1642808067) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2588469000492921615) 1101668161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17017960614131767685) 1329691535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1998219922863051040) 80905726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8942691344228896859) 619640104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-168520661393957833) 1805595370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10184776252523328903) 1932256669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2517814079789890379) 305963117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9992946241036557231) 1642808067 2147483647).mpr (by norm_num)
theorem First01Slot0Cell14 : (word 1742512996 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1101668161 1329691535 80905726 619640104 1805595370 1932256669 305963117 1642808067) = (word 1585811044 743779015 1133423083 306085858 944180972 107588694 1321754717 1967801630) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10621969688645128010) 1585811044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15182797090413406142) 743779015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1513040846100007120) 1133423083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13050450383041034474) 306085858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4882415806231956085) 944180972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14371095075617302186) 107588694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-387941227291681447) 1321754717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10214582286197148716) 1967801630 2147483647).mpr (by norm_num)
theorem First01Slot0Cell13 : (word 447956880 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1585811044 743779015 1133423083 306085858 944180972 107588694 1321754717 1967801630) = (word 2006954700 417761416 1176818157 90969413 704540924 1186306814 2088467072 824096295) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2866803798877040503) 2006954700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20524679098839722681) 417761416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3117031448467536576) 1176818157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9903785916064428960) 90969413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (253529888549830862) 704540924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16355661545411159025) 1186306814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4255197004900105277) 2088467072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8546464629988552076) 824096295 2147483647).mpr (by norm_num)
theorem First01Slot0Cell12 : (word 1819247742 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2006954700 417761416 1176818157 90969413 704540924 1186306814 2088467072 824096295) = (word 608906311 762955863 426282718 409163948 1154790098 1398415401 1278446555 200805384) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4702457133432976532) 608906311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21836457471931345810) 762955863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4816563258074386774) 426282718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11426482103496036044) 409163948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6542071924707588943) 1154790098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17434318229046810632) 1398415401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5797425575027694634) 1278446555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8753239279909767815) 200805384 2147483647).mpr (by norm_num)
theorem First01Slot0Cell11 : (word 1704280739 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 608906311 762955863 426282718 409163948 1154790098 1398415401 1278446555 200805384) = (word 579625853 727931602 832486529 2143737971 893606648 177611508 767349073 142267436) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (870214643403269190) 579625853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14440799876420947163) 727931602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1688793119497069495) 832486529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9696125643169184421) 2143737971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2543942737248882198) 893606648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11454401731432658834) 177611508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2546357956145830701) 767349073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7059262152842658077) 142267436 2147483647).mpr (by norm_num)
theorem First01Slot0Cell10 : (word 1979460658 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 579625853 727931602 832486529 2143737971 893606648 177611508 767349073 142267436) = (word 305039133 1559184253 1499653996 958419655 1082893255 1884301912 1782228668 706403173) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3460481601174324613) 305039133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15428299302949526152) 1559184253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1692398356513009855) 1499653996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8553867440045781130) 958419655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-199313561127495415) 1082893255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9931386612492102484) 1884301912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (698221719392451796) 1782228668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8449882980923659209) 706403173 2147483647).mpr (by norm_num)
theorem First01Slot0Cell9 : (word 623959147 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 305039133 1559184253 1499653996 958419655 1082893255 1884301912 1782228668 706403173) = (word 2027971050 140490885 1666862641 1290502444 1449337801 1655385279 1244219695 538119272) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1798264318915391063) 2027971050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24563464145517268865) 140490885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (252898194312485647) 1666862641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14621717198773023876) 1290502444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-210235658294725575) 1449337801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18471195770846277467) 1655385279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3009037193166768746) 1244219695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12167146645084849556) 538119272 2147483647).mpr (by norm_num)
theorem First01Slot0Cell8 : (word 311997651 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2027971050 140490885 1666862641 1290502444 1449337801 1655385279 1244219695 538119272) = (word 251318407 1630334592 657137942 468683424 2059784737 100093974 1035680131 746366397) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1292315181096656104) 251318407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22606109255331929419) 1630334592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5159248133073958758) 657137942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13526422601504687932) 468683424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5176038179536100231) 2059784737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16594630515938516738) 100093974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4942754626904184632) 1035680131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12113285955835040495) 746366397 2147483647).mpr (by norm_num)
theorem First01Slot0Cell7 : (word 501904861 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 251318407 1630334592 657137942 468683424 2059784737 100093974 1035680131 746366397) = (word 228130638 584276285 534443479 280640674 1776423997 1710934518 1400192226 11091563) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-433651227413035445) 228130638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16567715296420996777) 584276285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3323456470852067772) 534443479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9978073023485821831) 280640674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (493244448230170065) 1776423997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12544303804701353538) 1710934518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4140980638314777851) 1400192226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7257022736352739060) 11091563 2147483647).mpr (by norm_num)
theorem First01Slot0Cell6 : (word 407627172 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 228130638 584276285 534443479 280640674 1776423997 1710934518 1400192226 11091563) = (word 1717172376 1894058529 1706902681 1889555712 186227062 1545348330 716542534 1231730010) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2607728418342105660) 1717172376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15415495357240925034) 1894058529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2706748137675729515) 1706902681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10588119429231359987) 1889555712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3897245952597950558) 186227062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11479431444980162752) 1545348330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3835927613457410711) 716542534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7585372690846934221) 1231730010 2147483647).mpr (by norm_num)
theorem First01Slot0Cell5 : (word 394204439 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1717172376 1894058529 1706902681 1889555712 186227062 1545348330 716542534 1231730010) = (word 1936771251 171705204 1171383217 1128111173 1879412880 775496958 80035537 1366712619) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8649122181722112433) 1936771251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23179089392330517874) 171705204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1494320790877000351) 1171383217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14623657042063804175) 1128111173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4437775250998830406) 1879412880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18950065106916005210) 775496958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-222296217735872184) 80035537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13715488868718344254) 1366712619 2147483647).mpr (by norm_num)
theorem First01Slot0Cell4 : (word 2101888908 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1936771251 171705204 1171383217 1128111173 1879412880 775496958 80035537 1366712619) = (word 1362501527 20051306 2115528567 1341097853 593609137 376049179 352243123 379509201) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4840812691019650410) 1362501527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16366021675372929381) 20051306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4162348462095016888) 2115528567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10649731320778367759) 1341097853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (427214279146878834) 593609137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12621994700095972220) 376049179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3288799593595566614) 352243123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10083757960938221806) 379509201 2147483647).mpr (by norm_num)
theorem First01Slot0Cell3 : (word 1432288001 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1362501527 20051306 2115528567 1341097853 593609137 376049179 352243123 379509201) = (word 1506477990 1961092570 1515249848 1746633063 769487020 577543039 1071474739 1354049394) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1139609535769058811) 1506477990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15839320410597540315) 1961092570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4353554609365254916) 1515249848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7602800184729689197) 1746633063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2726787739020063403) 769487020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10122363263920956409) 577543039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4021236432285781437) 1071474739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8664403938490506365) 1354049394 2147483647).mpr (by norm_num)
theorem First01Slot0Cell2 : (word 1285902168 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1506477990 1961092570 1515249848 1746633063 769487020 577543039 1071474739 1354049394) = (word 1365812385 259188984 493876129 1229803481 440983264 1885153049 1401129553 363801212) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6518333176244064355) 1365812385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24207440940698088036) 259188984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (821900058011107362) 493876129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13807736092370104883) 1229803481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2882087205335509769) 440983264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18985571594055224713) 1885153049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1649564205209792130) 1401129553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12497199870543738966) 363801212 2147483647).mpr (by norm_num)
theorem First01Slot0Cell1 : (word 790693278 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1365812385 259188984 493876129 1229803481 440983264 1885153049 1401129553 363801212) = (word 1034791234 1739486956 9252706 2044576129 763023159 854344370 779488402 1700237068) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2383383938609143964) 1034791234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16946730899105428219) 1739486956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (413975623846835740) 9252706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11002237412062406715) 2044576129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1932149840366145313) 763023159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13412631478557591591) 854344370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (598640711245001590) 779488402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9296580378851500504) 1700237068 2147483647).mpr (by norm_num)
theorem First01Slot0Cell0 : (word 1301448847 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1034791234 1739486956 9252706 2044576129 763023159 854344370 779488402 1700237068) = (word 1721220438 929828165 934664940 1526418954 1655759341 1186299533 1817894429 1393164954) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14565549690107055643) 1721220438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18618499954165393185) 929828165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3390558616022861537) 934664940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12562345274196785432) 1526418954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7649200579167668036) 1655759341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15823067937902155169) 1186299533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3111668830913914176) 1817894429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11059235318926764733) 1393164954 2147483647).mpr (by norm_num)
def First01Slot0Tail29 : List WideExact := []
theorem First01Slot0Horner29 : horner PinnedGamma First01Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First01Slot0Tail28 : List WideExact := (word 824265753 951736784 686888365 2030971601 0 0 0 0) :: First01Slot0Tail29
theorem First01Slot0Horner28 : horner PinnedGamma First01Slot0Tail28 = (word 824265753 951736784 686888365 2030971601 0 0 0 0) := by
  rw [First01Slot0Tail28]
  exact horner_step _ _ _ _ _ First01Slot0Horner29 First01Slot0Cell28
def First01Slot0Tail27 : List WideExact := (word 818624039 1640421272 624640254 737238132 0 0 0 0) :: First01Slot0Tail28
theorem First01Slot0Horner27 : horner PinnedGamma First01Slot0Tail27 = (word 223219121 1019271964 230878256 246014785 1628157777 1333209322 1103602583 348086694) := by
  rw [First01Slot0Tail27]
  exact horner_step _ _ _ _ _ First01Slot0Horner28 First01Slot0Cell27
def First01Slot0Tail26 : List WideExact := (word 1592339683 1513263162 655619598 754984084 0 0 0 0) :: First01Slot0Tail27
theorem First01Slot0Horner26 : horner PinnedGamma First01Slot0Tail26 = (word 369331045 293164798 1567718706 1108308127 121731240 43870164 638240332 249940108) := by
  rw [First01Slot0Tail26]
  exact horner_step _ _ _ _ _ First01Slot0Horner27 First01Slot0Cell26
def First01Slot0Tail25 : List WideExact := (word 1152152954 0 0 0 0 0 0 0) :: First01Slot0Tail26
theorem First01Slot0Horner25 : horner PinnedGamma First01Slot0Tail25 = (word 2051565542 1632048006 523689298 1605134884 574623138 1719430005 708565022 1880869700) := by
  rw [First01Slot0Tail25]
  exact horner_step _ _ _ _ _ First01Slot0Horner26 First01Slot0Cell25
def First01Slot0Tail24 : List WideExact := (word 681444713 0 0 0 0 0 0 0) :: First01Slot0Tail25
theorem First01Slot0Horner24 : horner PinnedGamma First01Slot0Tail24 = (word 1745775642 262384019 1367218751 1079476054 579552554 1209454991 916753053 1903063252) := by
  rw [First01Slot0Tail24]
  exact horner_step _ _ _ _ _ First01Slot0Horner25 First01Slot0Cell24
def First01Slot0Tail23 : List WideExact := (word 801308460 0 0 0 0 0 0 0) :: First01Slot0Tail24
theorem First01Slot0Horner23 : horner PinnedGamma First01Slot0Tail23 = (word 233106127 213697356 1532498817 2146113720 2121584260 687464204 1424435634 338356964) := by
  rw [First01Slot0Tail23]
  exact horner_step _ _ _ _ _ First01Slot0Horner24 First01Slot0Cell23
def First01Slot0Tail22 : List WideExact := (word 1620452227 0 0 0 0 0 0 0) :: First01Slot0Tail23
theorem First01Slot0Horner22 : horner PinnedGamma First01Slot0Tail22 = (word 886473552 1908747961 1233080873 452196012 1363924033 580026577 280053381 1602889191) := by
  rw [First01Slot0Tail22]
  exact horner_step _ _ _ _ _ First01Slot0Horner23 First01Slot0Cell22
def First01Slot0Tail21 : List WideExact := (word 599471560 0 0 0 0 0 0 0) :: First01Slot0Tail22
theorem First01Slot0Horner21 : horner PinnedGamma First01Slot0Tail21 = (word 15275932 1395973993 1625234057 1459691319 1653560847 1427462142 1264676498 586479888) := by
  rw [First01Slot0Tail21]
  exact horner_step _ _ _ _ _ First01Slot0Horner22 First01Slot0Cell21
def First01Slot0Tail20 : List WideExact := (word 532591140 0 0 0 0 0 0 0) :: First01Slot0Tail21
theorem First01Slot0Horner20 : horner PinnedGamma First01Slot0Tail20 = (word 1915757349 1578799951 138986218 963527576 1711982062 19557689 282272664 1256783110) := by
  rw [First01Slot0Tail20]
  exact horner_step _ _ _ _ _ First01Slot0Horner21 First01Slot0Cell20
def First01Slot0Tail19 : List WideExact := (word 1065500828 0 0 0 0 0 0 0) :: First01Slot0Tail20
theorem First01Slot0Horner19 : horner PinnedGamma First01Slot0Tail19 = (word 70599843 561909433 33847160 1012046995 695953296 1443738279 1855309628 710607018) := by
  rw [First01Slot0Tail19]
  exact horner_step _ _ _ _ _ First01Slot0Horner20 First01Slot0Cell19
def First01Slot0Tail18 : List WideExact := (word 1314476831 0 0 0 0 0 0 0) :: First01Slot0Tail19
theorem First01Slot0Horner18 : horner PinnedGamma First01Slot0Tail18 = (word 1719593195 2069683684 1032176070 493996648 1058601321 133475122 951763031 53487560) := by
  rw [First01Slot0Tail18]
  exact horner_step _ _ _ _ _ First01Slot0Horner19 First01Slot0Cell18
def First01Slot0Tail17 : List WideExact := (word 1361991170 0 0 0 0 0 0 0) :: First01Slot0Tail18
theorem First01Slot0Horner17 : horner PinnedGamma First01Slot0Tail17 = (word 991710979 1934747520 616895800 2020493449 121982336 1124785797 609177650 17569664) := by
  rw [First01Slot0Tail17]
  exact horner_step _ _ _ _ _ First01Slot0Horner18 First01Slot0Cell17
def First01Slot0Tail16 : List WideExact := (word 727629238 0 0 0 0 0 0 0) :: First01Slot0Tail17
theorem First01Slot0Horner16 : horner PinnedGamma First01Slot0Tail16 = (word 300392410 75653199 1893483328 1694633882 995435844 880189242 470653014 446492612) := by
  rw [First01Slot0Tail16]
  exact horner_step _ _ _ _ _ First01Slot0Horner17 First01Slot0Cell16
def First01Slot0Tail15 : List WideExact := (word 396323365 0 0 0 0 0 0 0) :: First01Slot0Tail16
theorem First01Slot0Horner15 : horner PinnedGamma First01Slot0Tail15 = (word 1101668161 1329691535 80905726 619640104 1805595370 1932256669 305963117 1642808067) := by
  rw [First01Slot0Tail15]
  exact horner_step _ _ _ _ _ First01Slot0Horner16 First01Slot0Cell15
def First01Slot0Tail14 : List WideExact := (word 1742512996 0 0 0 0 0 0 0) :: First01Slot0Tail15
theorem First01Slot0Horner14 : horner PinnedGamma First01Slot0Tail14 = (word 1585811044 743779015 1133423083 306085858 944180972 107588694 1321754717 1967801630) := by
  rw [First01Slot0Tail14]
  exact horner_step _ _ _ _ _ First01Slot0Horner15 First01Slot0Cell14
def First01Slot0Tail13 : List WideExact := (word 447956880 0 0 0 0 0 0 0) :: First01Slot0Tail14
theorem First01Slot0Horner13 : horner PinnedGamma First01Slot0Tail13 = (word 2006954700 417761416 1176818157 90969413 704540924 1186306814 2088467072 824096295) := by
  rw [First01Slot0Tail13]
  exact horner_step _ _ _ _ _ First01Slot0Horner14 First01Slot0Cell13
def First01Slot0Tail12 : List WideExact := (word 1819247742 0 0 0 0 0 0 0) :: First01Slot0Tail13
theorem First01Slot0Horner12 : horner PinnedGamma First01Slot0Tail12 = (word 608906311 762955863 426282718 409163948 1154790098 1398415401 1278446555 200805384) := by
  rw [First01Slot0Tail12]
  exact horner_step _ _ _ _ _ First01Slot0Horner13 First01Slot0Cell12
def First01Slot0Tail11 : List WideExact := (word 1704280739 0 0 0 0 0 0 0) :: First01Slot0Tail12
theorem First01Slot0Horner11 : horner PinnedGamma First01Slot0Tail11 = (word 579625853 727931602 832486529 2143737971 893606648 177611508 767349073 142267436) := by
  rw [First01Slot0Tail11]
  exact horner_step _ _ _ _ _ First01Slot0Horner12 First01Slot0Cell11
def First01Slot0Tail10 : List WideExact := (word 1979460658 0 0 0 0 0 0 0) :: First01Slot0Tail11
theorem First01Slot0Horner10 : horner PinnedGamma First01Slot0Tail10 = (word 305039133 1559184253 1499653996 958419655 1082893255 1884301912 1782228668 706403173) := by
  rw [First01Slot0Tail10]
  exact horner_step _ _ _ _ _ First01Slot0Horner11 First01Slot0Cell10
def First01Slot0Tail9 : List WideExact := (word 623959147 0 0 0 0 0 0 0) :: First01Slot0Tail10
theorem First01Slot0Horner9 : horner PinnedGamma First01Slot0Tail9 = (word 2027971050 140490885 1666862641 1290502444 1449337801 1655385279 1244219695 538119272) := by
  rw [First01Slot0Tail9]
  exact horner_step _ _ _ _ _ First01Slot0Horner10 First01Slot0Cell9
def First01Slot0Tail8 : List WideExact := (word 311997651 0 0 0 0 0 0 0) :: First01Slot0Tail9
theorem First01Slot0Horner8 : horner PinnedGamma First01Slot0Tail8 = (word 251318407 1630334592 657137942 468683424 2059784737 100093974 1035680131 746366397) := by
  rw [First01Slot0Tail8]
  exact horner_step _ _ _ _ _ First01Slot0Horner9 First01Slot0Cell8
def First01Slot0Tail7 : List WideExact := (word 501904861 0 0 0 0 0 0 0) :: First01Slot0Tail8
theorem First01Slot0Horner7 : horner PinnedGamma First01Slot0Tail7 = (word 228130638 584276285 534443479 280640674 1776423997 1710934518 1400192226 11091563) := by
  rw [First01Slot0Tail7]
  exact horner_step _ _ _ _ _ First01Slot0Horner8 First01Slot0Cell7
def First01Slot0Tail6 : List WideExact := (word 407627172 0 0 0 0 0 0 0) :: First01Slot0Tail7
theorem First01Slot0Horner6 : horner PinnedGamma First01Slot0Tail6 = (word 1717172376 1894058529 1706902681 1889555712 186227062 1545348330 716542534 1231730010) := by
  rw [First01Slot0Tail6]
  exact horner_step _ _ _ _ _ First01Slot0Horner7 First01Slot0Cell6
def First01Slot0Tail5 : List WideExact := (word 394204439 0 0 0 0 0 0 0) :: First01Slot0Tail6
theorem First01Slot0Horner5 : horner PinnedGamma First01Slot0Tail5 = (word 1936771251 171705204 1171383217 1128111173 1879412880 775496958 80035537 1366712619) := by
  rw [First01Slot0Tail5]
  exact horner_step _ _ _ _ _ First01Slot0Horner6 First01Slot0Cell5
def First01Slot0Tail4 : List WideExact := (word 2101888908 0 0 0 0 0 0 0) :: First01Slot0Tail5
theorem First01Slot0Horner4 : horner PinnedGamma First01Slot0Tail4 = (word 1362501527 20051306 2115528567 1341097853 593609137 376049179 352243123 379509201) := by
  rw [First01Slot0Tail4]
  exact horner_step _ _ _ _ _ First01Slot0Horner5 First01Slot0Cell4
def First01Slot0Tail3 : List WideExact := (word 1432288001 0 0 0 0 0 0 0) :: First01Slot0Tail4
theorem First01Slot0Horner3 : horner PinnedGamma First01Slot0Tail3 = (word 1506477990 1961092570 1515249848 1746633063 769487020 577543039 1071474739 1354049394) := by
  rw [First01Slot0Tail3]
  exact horner_step _ _ _ _ _ First01Slot0Horner4 First01Slot0Cell3
def First01Slot0Tail2 : List WideExact := (word 1285902168 0 0 0 0 0 0 0) :: First01Slot0Tail3
theorem First01Slot0Horner2 : horner PinnedGamma First01Slot0Tail2 = (word 1365812385 259188984 493876129 1229803481 440983264 1885153049 1401129553 363801212) := by
  rw [First01Slot0Tail2]
  exact horner_step _ _ _ _ _ First01Slot0Horner3 First01Slot0Cell2
def First01Slot0Tail1 : List WideExact := (word 790693278 0 0 0 0 0 0 0) :: First01Slot0Tail2
theorem First01Slot0Horner1 : horner PinnedGamma First01Slot0Tail1 = (word 1034791234 1739486956 9252706 2044576129 763023159 854344370 779488402 1700237068) := by
  rw [First01Slot0Tail1]
  exact horner_step _ _ _ _ _ First01Slot0Horner2 First01Slot0Cell1
def First01Slot0Tail0 : List WideExact := (word 1301448847 0 0 0 0 0 0 0) :: First01Slot0Tail1
theorem First01Slot0Horner0 : horner PinnedGamma First01Slot0Tail0 = (word 1721220438 929828165 934664940 1526418954 1655759341 1186299533 1817894429 1393164954) := by
  rw [First01Slot0Tail0]
  exact horner_step _ _ _ _ _ First01Slot0Horner1 First01Slot0Cell0
theorem First01Slot0Spine : List.ofFn First01Slot0 = First01Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First01Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨143612,by omega⟩ : Fin 262144) 0) = (word 1721220438 929828165 934664940 1526418954 1655759341 1186299533 1817894429 1393164954) := by
  rw [first_batched_horner,First01Word0,First01Slot0Spine,First01Slot0Horner0]
#print axioms First01Slot0Actual
end AspisRefine.PinnedArithmetic
