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
theorem First20Slot3Cell28 : (word 1014757821 1610837739 650432974 1481165409 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1014757821 1610837739 650432974 1481165409 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First20Slot3Cell27 : (word 1812764691 126300710 1011991439 1581155754 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1014757821 1610837739 650432974 1481165409 0 0 0 0) = (word 1660808877 616080998 33531701 169934140 989094530 1663844467 1276032823 1324234203) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3577990796880833017) 1660808877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8856468166401304741) 616080998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-181308567506653806) 33531701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6173401433820910960) 169934140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2192198660030405467) 989094530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7443763747682853137) 1663844467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-961933189222127233) 1276032823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5685251262113780237) 1324234203 2147483647).mpr (by norm_num)
theorem First20Slot3Cell26 : (word 1710894483 712763853 1782078699 2050565630 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1660808877 616080998 33531701 169934140 989094530 1663844467 1276032823 1324234203) = (word 155368441 997740808 1500287062 787569778 1719046410 1205972447 1461027213 225097912) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4065856378124869211) 155368441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16052442192910539461) 997740808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (621715011435955026) 1500287062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11165526730826417569) 787569778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (565403903768994133) 1719046410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14786139161714481000) 1205972447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1466615389719925683) 1461027213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8156316236411083752) 225097912 2147483647).mpr (by norm_num)
theorem First20Slot3Cell25 : (word 1469544933 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 155368441 997740808 1500287062 787569778 1719046410 1205972447 1461027213 225097912) = (word 1241186737 113691569 1021399012 1557830650 2114488778 977274750 1366611725 2132835498) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2493553268622704312) 1241186737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20726292946444460142) 113691569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3491173135988492531) 1021399012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11920369378853341794) 1557830650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3008508247339945259) 2114488778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14271975724639292127) 977274750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5053041776662991258) 1366611725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9868347178743343542) 2132835498 2147483647).mpr (by norm_num)
theorem First20Slot3Cell24 : (word 929065735 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1241186737 113691569 1021399012 1557830650 2114488778 977274750 1366611725 2132835498) = (word 599122696 1508211108 740968111 1864080661 685548081 1323693616 1853109077 414145723) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8381986704262988791) 599122696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25370870908135577672) 1508211108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2715909664872633288) 740968111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14037668586575362730) 1864080661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1221512197641601040) 685548081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18361223573185863439) 1323693616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3149235524083616073) 1853109077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13084077118760380182) 414145723 2147483647).mpr (by norm_num)
theorem First20Slot3Cell23 : (word 954847125 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 599122696 1508211108 740968111 1864080661 685548081 1323693616 1853109077 414145723) = (word 624168394 1503093805 1329745995 1911455677 723434078 1926050407 611142776 709165270) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4078995926001446871) 624168394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22667516786313854802) 1503093805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-435704005929587388) 1329745995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13457275422662905430) 1911455677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-658567928833760652) 723434078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16941621835979799499) 1926050407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (487918786404576606) 611142776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11310068254390231685) 709165270 2147483647).mpr (by norm_num)
theorem First20Slot3Cell22 : (word 1170522090 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 624168394 1503093805 1329745995 1911455677 723434078 1926050407 611142776 709165270) = (word 1408612994 1659970115 218767442 1252154852 1943607922 35659867 1805648922 1315496897) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8435374390310950106) 1408612994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19833383672215795587) 1659970115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2216005095428208100) 218767442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13608873113053397477) 1252154852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4507888481032760363) 1943607922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15235476877905857880) 35659867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-815690623926150987) 1805648922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12696565598231092598) 1315496897 2147483647).mpr (by norm_num)
theorem First20Slot3Cell21 : (word 443605945 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1408612994 1659970115 218767442 1252154852 1943607922 35659867 1805648922 1315496897) = (word 78527876 634814339 822486551 60323709 1910343657 121655897 1282993357 582079523) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3613379110615066667) 78527876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23108680662503223869) 634814339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3627626089260929196) 822486551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13307764690877357189) 60323709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (841731675770628842) 1910343657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18314715883712966710) 121655897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3295146089455517947) 1282993357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9957920468160646225) 582079523 2147483647).mpr (by norm_num)
theorem First20Slot3Cell20 : (word 51898351 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 78527876 634814339 822486551 60323709 1910343657 121655897 1282993357 582079523) = (word 2062105537 1749569709 733306198 1797805628 504519971 1530016871 1799053294 1707670297) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3281120112179378442) 2062105537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15290604885077264488) 1749569709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4706758457402971539) 733306198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7814103302811274016) 1797805628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3455444880953308035) 504519971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10461019279931748653) 1530016871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5657334110469069089) 1799053294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5757045355963135641) 1707670297 2147483647).mpr (by norm_num)
theorem First20Slot3Cell19 : (word 241225508 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2062105537 1749569709 733306198 1797805628 504519971 1530016871 1799053294 1707670297) = (word 931689638 1633521037 559926830 1370102854 1311056488 550935018 395124539 1388386750) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9398879582265310458) 931689638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26993128358554359572) 1633521037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1068847295391699946) 559926830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16451128912522366744) 1370102854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2975430705770997930) 1311056488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22642317400498979449) 550935018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-135385748192946055) 395124539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13911041703900689480) 1388386750 2147483647).mpr (by norm_num)
theorem First20Slot3Cell18 : (word 1318422628 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 931689638 1633521037 559926830 1370102854 1311056488 550935018 395124539 1388386750) = (word 801552725 199243951 366734888 381067801 1888397522 2056677760 467180137 1733854595) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9290493814988626139) 801552725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16504887769282506934) 199243951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-405533090012894579) 366734888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11126480555684936668) 381067801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4848844305103338179) 1888397522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13642833057326842042) 2056677760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-45214960630243342) 467180137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9654091227349652445) 1733854595 2147483647).mpr (by norm_num)
theorem First20Slot3Cell17 : (word 1441874025 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 801552725 199243951 366734888 381067801 1888397522 2056677760 467180137 1733854595) = (word 526927084 1878304445 1071841300 878459556 810808450 1610667487 1996993986 913083323) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8742792235095848099) 526927084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15115515383062885483) 1878304445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-382619687902401219) 1071841300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11577780169506760496) 878459556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2982399763152163308) 810808450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12827905608182470014) 1610667487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1026849363991167398) 1996993986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9754367359097739484) 913083323 2147483647).mpr (by norm_num)
theorem First20Slot3Cell16 : (word 1252836956 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 526927084 1878304445 1071841300 878459556 810808450 1610667487 1996993986 913083323) = (word 284609060 2010588329 825220860 1770777610 1938135218 787962792 1495450577 466108637) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2852631119346273300) 284609060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24437456494245483067) 2010588329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-448078960406844962) 825220860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14443561296620699413) 1770777610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-904465117417032406) 1938135218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19314737413923792116) 787962792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2198104510979656449) 1495450577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11441492352820547457) 466108637 2147483647).mpr (by norm_num)
theorem First20Slot3Cell15 : (word 1948703858 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 284609060 2010588329 825220860 1770777610 1938135218 787962792 1495450577 466108637) = (word 900510211 266464961 1300348574 1012792039 583172763 1470002657 407457232 1885798121) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3459258387451071394) 900510211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22947447555558376139) 266464961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1743650048561667496) 1300348574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14262398709965884101) 1012792039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-685660035056243982) 583172763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16742685760136316386) 1470002657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2354879298683068754) 407457232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11506024274339808940) 1885798121 2147483647).mpr (by norm_num)
theorem First20Slot3Cell14 : (word 2130552549 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 900510211 266464961 1300348574 1012792039 583172763 1470002657 407457232 1885798121) = (word 1159114135 926686001 1207627397 596971761 1037716779 802847931 2030270427 1196849147) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9944392794764618056) 1159114135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17379637032860146580) 926686001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1603240128476961964) 1207627397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10269883540674520985) 596971761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4938766290284291911) 1037716779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13502592235653614726) 802847931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (179762995524938976) 2030270427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10603988505908779327) 1196849147 2147483647).mpr (by norm_num)
theorem First20Slot3Cell13 : (word 1001993307 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1159114135 926686001 1207627397 596971761 1037716779 802847931 2030270427 1196849147) = (word 1564325128 842872166 4973418 1871244934 1284136393 49045282 181031936 413141870) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (299780126603453481) 1564325128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23917112688489522902) 842872166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3183654131704179272) 4973418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12227472056222450794) 1871244934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2575104690304918948) 1284136393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18153022693724873522) 49045282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4718519535443065590) 181031936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9969074940435857854) 413141870 2147483647).mpr (by norm_num)
theorem First20Slot3Cell12 : (word 2009940262 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1564325128 842872166 4973418 1871244934 1284136393 49045282 181031936 413141870) = (word 116328592 1573347472 803131567 1998042983 1922229022 376730644 1256715687 979024147) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5497357932745712539) 116328592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11082662471615140597) 1573347472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2259707260544917791) 803131567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8217735790906650899) 1998042983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-428193000893095513) 1922229022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8844000123068091792) 376730644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-190227411614327987) 1256715687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7144146710456992232) 979024147 2147483647).mpr (by norm_num)
theorem First20Slot3Cell11 : (word 769611854 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 116328592 1573347472 803131567 1998042983 1922229022 376730644 1256715687 979024147) = (word 1333674094 1841774003 681016570 1008742587 555359656 806589899 1701951721 1933904610) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6759991926992215521) 1333674094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22286702985396531485) 1841774003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1172404273113009671) 681016570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12947691165225930673) 1008742587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2753380955408953231) 555359656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15581523959069946575) 806589899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1608248589384838597) 1701951721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11356872060405914865) 1933904610 2147483647).mpr (by norm_num)
theorem First20Slot3Cell10 : (word 465278189 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1333674094 1841774003 681016570 1008742587 555359656 806589899 1701951721 1933904610) = (word 612971081 2131681472 117781076 669152831 221882977 15776580 558138704 254410364) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8057215523883374604) 612971081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23870883871586388971) 2131681472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-976278192163778044) 117781076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13468362630381960532) 669152831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3700633776231006206) 221882977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20054872157510847310) 15776580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (830733388459920917) 558138704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11040367998911870483) 254410364 2147483647).mpr (by norm_num)
theorem First20Slot3Cell9 : (word 1154762905 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 612971081 2131681472 117781076 669152831 221882977 15776580 558138704 254410364) = (word 1970355201 655931124 764399011 1165948750 496472335 862754102 2115438254 1378437726) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2724876729237461528) 1970355201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9372980121468776301) 655931124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-775079084977614264) 764399011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6627390799326512554) 1165948750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2310628979893497167) 496472335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8944313697500359006) 862754102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-413075871171208367) 2115438254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4448445993124441662) 1378437726 2147483647).mpr (by norm_num)
theorem First20Slot3Cell8 : (word 1998301092 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1970355201 655931124 764399011 1165948750 496472335 862754102 2115438254 1378437726) = (word 786339315 447447665 2025855287 1532847399 1602674884 2116379795 1329390481 1726920142) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2735673419205134614) 786339315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24128539803977772082) 447447665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2247047789834001689) 2025855287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12530706238718172999) 1532847399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2057218431961101885) 1602674884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19058485465182811508) 2116379795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2656124371416120699) 1329390481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10539318290539895170) 1726920142 2147483647).mpr (by norm_num)
theorem First20Slot3Cell7 : (word 660363807 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 786339315 447447665 2025855287 1532847399 1602674884 2116379795 1329390481 1726920142) = (word 1836231662 956268436 2059188571 1216989302 2114114076 2062311293 272064148 654560824) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7205156065217977735) 1836231662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27957446996832674744) 956268436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (872206629238952638) 2059188571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16063333240197410688) 1216989302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1985046070566360094) 2114114076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19993760390633498928) 2062311293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3182057492912111031) 272064148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15446684523727192765) 654560824 2147483647).mpr (by norm_num)
theorem First20Slot3Cell6 : (word 2041137592 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1836231662 956268436 2059188571 1216989302 2114114076 2062311293 272064148 654560824) = (word 269840737 2017986010 419940686 1149017062 1040549490 1221655713 1884723954 1878547768) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1553293334130048641) 269840737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21519470863058926686) 2017986010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4260067356556537836) 419940686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15327547371346187683) 1149017062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1891511755608524443) 1040549490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16571813999379425934) 1221655713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4629537854301127333) 1884723954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13684789944103736656) 1878547768 2147483647).mpr (by norm_num)
theorem First20Slot3Cell5 : (word 293671584 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 269840737 2017986010 419940686 1149017062 1040549490 1221655713 1884723954 1878547768) = (word 1588741412 670730991 1614564834 445567018 179335209 1322035380 206162515 1026035836) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10218623258453740396) 1588741412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24642817107072961465) 670730991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2740844543966499566) 1614564834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14605143638547564195) 445567018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5711080691405153427) 179335209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19964870492106111186) 1322035380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-63460752902802237) 206162515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11774518220367139994) 1026035836 2147483647).mpr (by norm_num)
theorem First20Slot3Cell4 : (word 1466342772 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1588741412 670730991 1614564834 445567018 179335209 1322035380 206162515 1026035836) = (word 76261144 261763166 1595987633 665563793 140695069 395517713 667177741 682930655) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2863276908957371020) 76261144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14243748120830821749) 261763166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (679495913059957460) 1595987633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8917060016698830049) 665563793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-841955162342733406) 140695069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12061170656982554992) 395517713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1963033717425840517) 667177741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8564568932751361467) 682930655 2147483647).mpr (by norm_num)
theorem First20Slot3Cell3 : (word 1344008108 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 76261144 261763166 1595987633 665563793 140695069 395517713 667177741 682930655) = (word 1395328944 1676264869 1454009110 1669469725 512191458 1695241161 913406999 1436222441) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-990633129076463909) 1395328944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13348674964638251859) 1676264869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (750456370412002023) 1454009110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5598268309215641441) 1669469725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-659417662554317408) 512191458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8528237880585653618) 1695241161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2375621596774772116) 913406999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6373900827030043096) 1436222441 2147483647).mpr (by norm_num)
theorem First20Slot3Cell2 : (word 1914556780 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1395328944 1676264869 1454009110 1669469725 512191458 1695241161 913406999 1436222441) = (word 761769963 1239930853 134432815 415009593 707734456 876871860 1308832593 272597193) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9214463696252148800) 761769963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23424838297303407420) 1239930853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1683725847397212247) 134432815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14794969255050213097) 415009593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4575898202742398447) 707734456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19019799149485503380) 876871860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-40461060206841457) 1308832593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13560808721497205096) 272597193 2147483647).mpr (by norm_num)
theorem First20Slot3Cell1 : (word 526559762 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 761769963 1239930853 134432815 415009593 707734456 876871860 1308832593 272597193) = (word 463869944 1556954670 157483526 670457564 1690717270 1187448260 620710556 366360559) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (65909700974200556) 463869944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13316010720340822982) 1556954670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (906377354916056888) 157483526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8730713802567510774) 670457564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1461961640415227803) 1690717270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11371232579159690801) 1187448260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1559454248707994587) 620710556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5894800314543449247) 366360559 2147483647).mpr (by norm_num)
theorem First20Slot3Cell0 : (word 1587595741 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 463869944 1556954670 157483526 670457564 1690717270 1187448260 620710556 366360559) = (word 1503296401 1375665078 299230279 416177514 582906389 1710890994 1720403746 80015331) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3194745357099170938) 1503296401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12780052830409408263) 1375665078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (622807302022141029) 299230279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10493701568301113715) 416177514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-898872504419790427) 582906389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10961617638286632348) 1710890994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1144709176136933702) 1720403746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7497666582071136209) 80015331 2147483647).mpr (by norm_num)
def First20Slot3Tail29 : List WideExact := []
theorem First20Slot3Horner29 : horner PinnedGamma First20Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First20Slot3Tail28 : List WideExact := (word 1014757821 1610837739 650432974 1481165409 0 0 0 0) :: First20Slot3Tail29
theorem First20Slot3Horner28 : horner PinnedGamma First20Slot3Tail28 = (word 1014757821 1610837739 650432974 1481165409 0 0 0 0) := by
  rw [First20Slot3Tail28]
  exact horner_step _ _ _ _ _ First20Slot3Horner29 First20Slot3Cell28
def First20Slot3Tail27 : List WideExact := (word 1812764691 126300710 1011991439 1581155754 0 0 0 0) :: First20Slot3Tail28
theorem First20Slot3Horner27 : horner PinnedGamma First20Slot3Tail27 = (word 1660808877 616080998 33531701 169934140 989094530 1663844467 1276032823 1324234203) := by
  rw [First20Slot3Tail27]
  exact horner_step _ _ _ _ _ First20Slot3Horner28 First20Slot3Cell27
def First20Slot3Tail26 : List WideExact := (word 1710894483 712763853 1782078699 2050565630 0 0 0 0) :: First20Slot3Tail27
theorem First20Slot3Horner26 : horner PinnedGamma First20Slot3Tail26 = (word 155368441 997740808 1500287062 787569778 1719046410 1205972447 1461027213 225097912) := by
  rw [First20Slot3Tail26]
  exact horner_step _ _ _ _ _ First20Slot3Horner27 First20Slot3Cell26
def First20Slot3Tail25 : List WideExact := (word 1469544933 0 0 0 0 0 0 0) :: First20Slot3Tail26
theorem First20Slot3Horner25 : horner PinnedGamma First20Slot3Tail25 = (word 1241186737 113691569 1021399012 1557830650 2114488778 977274750 1366611725 2132835498) := by
  rw [First20Slot3Tail25]
  exact horner_step _ _ _ _ _ First20Slot3Horner26 First20Slot3Cell25
def First20Slot3Tail24 : List WideExact := (word 929065735 0 0 0 0 0 0 0) :: First20Slot3Tail25
theorem First20Slot3Horner24 : horner PinnedGamma First20Slot3Tail24 = (word 599122696 1508211108 740968111 1864080661 685548081 1323693616 1853109077 414145723) := by
  rw [First20Slot3Tail24]
  exact horner_step _ _ _ _ _ First20Slot3Horner25 First20Slot3Cell24
def First20Slot3Tail23 : List WideExact := (word 954847125 0 0 0 0 0 0 0) :: First20Slot3Tail24
theorem First20Slot3Horner23 : horner PinnedGamma First20Slot3Tail23 = (word 624168394 1503093805 1329745995 1911455677 723434078 1926050407 611142776 709165270) := by
  rw [First20Slot3Tail23]
  exact horner_step _ _ _ _ _ First20Slot3Horner24 First20Slot3Cell23
def First20Slot3Tail22 : List WideExact := (word 1170522090 0 0 0 0 0 0 0) :: First20Slot3Tail23
theorem First20Slot3Horner22 : horner PinnedGamma First20Slot3Tail22 = (word 1408612994 1659970115 218767442 1252154852 1943607922 35659867 1805648922 1315496897) := by
  rw [First20Slot3Tail22]
  exact horner_step _ _ _ _ _ First20Slot3Horner23 First20Slot3Cell22
def First20Slot3Tail21 : List WideExact := (word 443605945 0 0 0 0 0 0 0) :: First20Slot3Tail22
theorem First20Slot3Horner21 : horner PinnedGamma First20Slot3Tail21 = (word 78527876 634814339 822486551 60323709 1910343657 121655897 1282993357 582079523) := by
  rw [First20Slot3Tail21]
  exact horner_step _ _ _ _ _ First20Slot3Horner22 First20Slot3Cell21
def First20Slot3Tail20 : List WideExact := (word 51898351 0 0 0 0 0 0 0) :: First20Slot3Tail21
theorem First20Slot3Horner20 : horner PinnedGamma First20Slot3Tail20 = (word 2062105537 1749569709 733306198 1797805628 504519971 1530016871 1799053294 1707670297) := by
  rw [First20Slot3Tail20]
  exact horner_step _ _ _ _ _ First20Slot3Horner21 First20Slot3Cell20
def First20Slot3Tail19 : List WideExact := (word 241225508 0 0 0 0 0 0 0) :: First20Slot3Tail20
theorem First20Slot3Horner19 : horner PinnedGamma First20Slot3Tail19 = (word 931689638 1633521037 559926830 1370102854 1311056488 550935018 395124539 1388386750) := by
  rw [First20Slot3Tail19]
  exact horner_step _ _ _ _ _ First20Slot3Horner20 First20Slot3Cell19
def First20Slot3Tail18 : List WideExact := (word 1318422628 0 0 0 0 0 0 0) :: First20Slot3Tail19
theorem First20Slot3Horner18 : horner PinnedGamma First20Slot3Tail18 = (word 801552725 199243951 366734888 381067801 1888397522 2056677760 467180137 1733854595) := by
  rw [First20Slot3Tail18]
  exact horner_step _ _ _ _ _ First20Slot3Horner19 First20Slot3Cell18
def First20Slot3Tail17 : List WideExact := (word 1441874025 0 0 0 0 0 0 0) :: First20Slot3Tail18
theorem First20Slot3Horner17 : horner PinnedGamma First20Slot3Tail17 = (word 526927084 1878304445 1071841300 878459556 810808450 1610667487 1996993986 913083323) := by
  rw [First20Slot3Tail17]
  exact horner_step _ _ _ _ _ First20Slot3Horner18 First20Slot3Cell17
def First20Slot3Tail16 : List WideExact := (word 1252836956 0 0 0 0 0 0 0) :: First20Slot3Tail17
theorem First20Slot3Horner16 : horner PinnedGamma First20Slot3Tail16 = (word 284609060 2010588329 825220860 1770777610 1938135218 787962792 1495450577 466108637) := by
  rw [First20Slot3Tail16]
  exact horner_step _ _ _ _ _ First20Slot3Horner17 First20Slot3Cell16
def First20Slot3Tail15 : List WideExact := (word 1948703858 0 0 0 0 0 0 0) :: First20Slot3Tail16
theorem First20Slot3Horner15 : horner PinnedGamma First20Slot3Tail15 = (word 900510211 266464961 1300348574 1012792039 583172763 1470002657 407457232 1885798121) := by
  rw [First20Slot3Tail15]
  exact horner_step _ _ _ _ _ First20Slot3Horner16 First20Slot3Cell15
def First20Slot3Tail14 : List WideExact := (word 2130552549 0 0 0 0 0 0 0) :: First20Slot3Tail15
theorem First20Slot3Horner14 : horner PinnedGamma First20Slot3Tail14 = (word 1159114135 926686001 1207627397 596971761 1037716779 802847931 2030270427 1196849147) := by
  rw [First20Slot3Tail14]
  exact horner_step _ _ _ _ _ First20Slot3Horner15 First20Slot3Cell14
def First20Slot3Tail13 : List WideExact := (word 1001993307 0 0 0 0 0 0 0) :: First20Slot3Tail14
theorem First20Slot3Horner13 : horner PinnedGamma First20Slot3Tail13 = (word 1564325128 842872166 4973418 1871244934 1284136393 49045282 181031936 413141870) := by
  rw [First20Slot3Tail13]
  exact horner_step _ _ _ _ _ First20Slot3Horner14 First20Slot3Cell13
def First20Slot3Tail12 : List WideExact := (word 2009940262 0 0 0 0 0 0 0) :: First20Slot3Tail13
theorem First20Slot3Horner12 : horner PinnedGamma First20Slot3Tail12 = (word 116328592 1573347472 803131567 1998042983 1922229022 376730644 1256715687 979024147) := by
  rw [First20Slot3Tail12]
  exact horner_step _ _ _ _ _ First20Slot3Horner13 First20Slot3Cell12
def First20Slot3Tail11 : List WideExact := (word 769611854 0 0 0 0 0 0 0) :: First20Slot3Tail12
theorem First20Slot3Horner11 : horner PinnedGamma First20Slot3Tail11 = (word 1333674094 1841774003 681016570 1008742587 555359656 806589899 1701951721 1933904610) := by
  rw [First20Slot3Tail11]
  exact horner_step _ _ _ _ _ First20Slot3Horner12 First20Slot3Cell11
def First20Slot3Tail10 : List WideExact := (word 465278189 0 0 0 0 0 0 0) :: First20Slot3Tail11
theorem First20Slot3Horner10 : horner PinnedGamma First20Slot3Tail10 = (word 612971081 2131681472 117781076 669152831 221882977 15776580 558138704 254410364) := by
  rw [First20Slot3Tail10]
  exact horner_step _ _ _ _ _ First20Slot3Horner11 First20Slot3Cell10
def First20Slot3Tail9 : List WideExact := (word 1154762905 0 0 0 0 0 0 0) :: First20Slot3Tail10
theorem First20Slot3Horner9 : horner PinnedGamma First20Slot3Tail9 = (word 1970355201 655931124 764399011 1165948750 496472335 862754102 2115438254 1378437726) := by
  rw [First20Slot3Tail9]
  exact horner_step _ _ _ _ _ First20Slot3Horner10 First20Slot3Cell9
def First20Slot3Tail8 : List WideExact := (word 1998301092 0 0 0 0 0 0 0) :: First20Slot3Tail9
theorem First20Slot3Horner8 : horner PinnedGamma First20Slot3Tail8 = (word 786339315 447447665 2025855287 1532847399 1602674884 2116379795 1329390481 1726920142) := by
  rw [First20Slot3Tail8]
  exact horner_step _ _ _ _ _ First20Slot3Horner9 First20Slot3Cell8
def First20Slot3Tail7 : List WideExact := (word 660363807 0 0 0 0 0 0 0) :: First20Slot3Tail8
theorem First20Slot3Horner7 : horner PinnedGamma First20Slot3Tail7 = (word 1836231662 956268436 2059188571 1216989302 2114114076 2062311293 272064148 654560824) := by
  rw [First20Slot3Tail7]
  exact horner_step _ _ _ _ _ First20Slot3Horner8 First20Slot3Cell7
def First20Slot3Tail6 : List WideExact := (word 2041137592 0 0 0 0 0 0 0) :: First20Slot3Tail7
theorem First20Slot3Horner6 : horner PinnedGamma First20Slot3Tail6 = (word 269840737 2017986010 419940686 1149017062 1040549490 1221655713 1884723954 1878547768) := by
  rw [First20Slot3Tail6]
  exact horner_step _ _ _ _ _ First20Slot3Horner7 First20Slot3Cell6
def First20Slot3Tail5 : List WideExact := (word 293671584 0 0 0 0 0 0 0) :: First20Slot3Tail6
theorem First20Slot3Horner5 : horner PinnedGamma First20Slot3Tail5 = (word 1588741412 670730991 1614564834 445567018 179335209 1322035380 206162515 1026035836) := by
  rw [First20Slot3Tail5]
  exact horner_step _ _ _ _ _ First20Slot3Horner6 First20Slot3Cell5
def First20Slot3Tail4 : List WideExact := (word 1466342772 0 0 0 0 0 0 0) :: First20Slot3Tail5
theorem First20Slot3Horner4 : horner PinnedGamma First20Slot3Tail4 = (word 76261144 261763166 1595987633 665563793 140695069 395517713 667177741 682930655) := by
  rw [First20Slot3Tail4]
  exact horner_step _ _ _ _ _ First20Slot3Horner5 First20Slot3Cell4
def First20Slot3Tail3 : List WideExact := (word 1344008108 0 0 0 0 0 0 0) :: First20Slot3Tail4
theorem First20Slot3Horner3 : horner PinnedGamma First20Slot3Tail3 = (word 1395328944 1676264869 1454009110 1669469725 512191458 1695241161 913406999 1436222441) := by
  rw [First20Slot3Tail3]
  exact horner_step _ _ _ _ _ First20Slot3Horner4 First20Slot3Cell3
def First20Slot3Tail2 : List WideExact := (word 1914556780 0 0 0 0 0 0 0) :: First20Slot3Tail3
theorem First20Slot3Horner2 : horner PinnedGamma First20Slot3Tail2 = (word 761769963 1239930853 134432815 415009593 707734456 876871860 1308832593 272597193) := by
  rw [First20Slot3Tail2]
  exact horner_step _ _ _ _ _ First20Slot3Horner3 First20Slot3Cell2
def First20Slot3Tail1 : List WideExact := (word 526559762 0 0 0 0 0 0 0) :: First20Slot3Tail2
theorem First20Slot3Horner1 : horner PinnedGamma First20Slot3Tail1 = (word 463869944 1556954670 157483526 670457564 1690717270 1187448260 620710556 366360559) := by
  rw [First20Slot3Tail1]
  exact horner_step _ _ _ _ _ First20Slot3Horner2 First20Slot3Cell1
def First20Slot3Tail0 : List WideExact := (word 1587595741 0 0 0 0 0 0 0) :: First20Slot3Tail1
theorem First20Slot3Horner0 : horner PinnedGamma First20Slot3Tail0 = (word 1503296401 1375665078 299230279 416177514 582906389 1710890994 1720403746 80015331) := by
  rw [First20Slot3Tail0]
  exact horner_step _ _ _ _ _ First20Slot3Horner1 First20Slot3Cell0
theorem First20Slot3Spine : List.ofFn First20Slot3 = First20Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First20Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨71479,by omega⟩ : Fin 262144) 3) = (word 1503296401 1375665078 299230279 416177514 582906389 1710890994 1720403746 80015331) := by
  rw [first_batched_horner,First20Word3,First20Slot3Spine,First20Slot3Horner0]
#print axioms First20Slot3Actual
end AspisRefine.PinnedArithmetic
