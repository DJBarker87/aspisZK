import AspisPinnedFirst16Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First16Slot0Cell28 : (word 581464941 376100025 353126462 719367340 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 581464941 376100025 353126462 719367340 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First16Slot0Cell27 : (word 1613060480 484390464 741020355 1915363978 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 581464941 376100025 353126462 719367340 0 0 0 0) = (word 898749674 1932856038 1094205938 927074581 1283567792 702467829 784624366 78717436) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1178299745504450645) 898749674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3945348009636898989) 1932856038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (479832243941333038) 1094205938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2445046828960640719) 927074581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-211523805051312064) 1283567792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2981447271916132854) 702467829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-143137734272386828) 784624366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2562411216057277218) 78717436 2147483647).mpr (by norm_num)
theorem First16Slot0Cell26 : (word 540538034 1544160479 1674795230 1406776296 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 898749674 1932856038 1094205938 927074581 1283567792 702467829 784624366 78717436) = (word 1321160172 2101937888 1390934916 1052907542 317597978 1009445534 285538452 1861667708) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (693130400276566290) 1321160172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16490252440350145642) 2101937888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2623127900841937321) 1390934916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11013691934225013544) 1052907542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1173371211621391181) 317597978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13066369804573656676) 1009445534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3061943973725113583) 285538452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8532020885797151718) 1861667708 2147483647).mpr (by norm_num)
theorem First16Slot0Cell25 : (word 1613164282 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1321160172 2101937888 1390934916 1052907542 317597978 1009445534 285538452 1861667708) = (word 426769610 777518666 293340868 1686275395 1488890920 35781093 1381098395 129244610) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10566496948796819768) 426769610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19095132922967550420) 777518666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2409306957482873192) 293340868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12215402925210918086) 1686275395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7090333037685472044) 1488890920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16765942203440220844) 35781093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-379030641123585964) 1381098395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11222061163468198760) 129244610 2147483647).mpr (by norm_num)
theorem First16Slot0Cell24 : (word 460690267 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 426769610 777518666 293340868 1686275395 1488890920 35781093 1381098395 129244610) = (word 240486251 2013688517 517760452 1079883653 227779669 152317845 1539619293 137942404) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-944715325653507434) 240486251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16382191176961489562) 2013688517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3127769851738472844) 517760452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9026687863291592177) 1079883653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2052874069020842023) 227779669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10865032206062157087) 152317845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2137517002987716886) 1539619293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7458645099161057564) 137942404 2147483647).mpr (by norm_num)
theorem First16Slot0Cell23 : (word 64357049 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 240486251 2013688517 517760452 1079883653 227779669 152317845 1539619293 137942404) = (word 1558939582 333317127 2030327767 809188716 705598712 1747852310 849250792 70709255) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-737573469119295982) 1558939582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16175315485631020172) 333317127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-97319548067784942) 2030327767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8777218748640483717) 809188716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-539094376957799442) 705598712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12509788960084899461) 1747852310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (887903131465784197) 849250792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6572001746809130620) 70709255 2147483647).mpr (by norm_num)
theorem First16Slot0Cell22 : (word 1438300743 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1558939582 333317127 2030327767 809188716 705598712 1747852310 849250792 70709255) = (word 238410350 1412867541 1210075958 1873989982 1560051780 545075578 150010045 2142534) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3518592204262916222) 238410350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18241643392375716297) 1412867541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3823887521398255700) 1210075958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10973717476144962958) 1873989982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4645331531048251247) 1560051780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13378270376244206954) 545075578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4561140245006393078) 150010045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10110483162619536263) 2142534 2147483647).mpr (by norm_num)
theorem First16Slot0Cell21 : (word 1465183491 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 238410350 1412867541 1210075958 1873989982 1560051780 545075578 150010045 2142534) = (word 924637164 1066493376 2022169332 149444558 2125214327 2039305344 932776734 579551127) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3460876608696755762) 924637164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14662992658878075256) 1066493376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1658007995566718971) 2022169332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9961394653887225978) 149444558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1515641441362281935) 2125214327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9754752809916277888) 2039305344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1360050206881173044) 932776734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9320326904006989749) 579551127 2147483647).mpr (by norm_num)
theorem First16Slot0Cell20 : (word 1776478445 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 924637164 1066493376 2022169332 149444558 2125214327 2039305344 932776734 579551127) = (word 1857215930 855844385 1451331384 344400726 55636218 1879794301 979206323 441757277) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2820934535588801459) 1857215930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21455233275905870882) 855844385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4379127853887126542) 1451331384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14141169495032993244) 344400726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3413368743782481766) 55636218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16327027308393193680) 1879794301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6520137893781250805) 979206323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11544714667572497589) 441757277 2147483647).mpr (by norm_num)
theorem First16Slot0Cell19 : (word 1023317041 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1857215930 855844385 1451331384 344400726 55636218 1879794301 979206323 441757277) = (word 6262635 1665388206 861526809 1519368581 1542041981 1195736078 493411477 1409815802) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1262644189574983428) 6262635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16799925547520567326) 1665388206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1422661539942186197) 861526809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10807013957418304932) 1519368581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2624437707103924508) 1542041981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14452996316988359909) 1195736078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2756389761435797712) 493411477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9017094231684138525) 1409815802 2147483647).mpr (by norm_num)
theorem First16Slot0Cell18 : (word 1737713353 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 6262635 1665388206 861526809 1519368581 1542041981 1195736078 493411477 1409815802) = (word 665975612 42867787 962933995 48978554 269032259 1690941135 1785231509 2030684161) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11079902214155047945) 665975612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18743995422980571961) 42867787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2131925373975170410) 962933995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12662834229507555631) 48978554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6810930527926506054) 269032259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14387734847796983186) 1690941135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-443190204334504225) 1785231509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11419516634534329407) 2030684161 2147483647).mpr (by norm_num)
theorem First16Slot0Cell17 : (word 945380166 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 665975612 42867787 962933995 48978554 269032259 1690941135 1785231509 2030684161) = (word 1217266217 440149333 1047021881 988745921 249130258 244288063 2095893619 1237965274) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5461011869703547676) 1217266217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20621881312601234874) 440149333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1254465293041152947) 1047021881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10424642233555191549) 988745921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1705487024927038490) 249130258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16308606874933521188) 244288063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1983203415695641204) 2095893619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9291534985819686442) 1237965274 2147483647).mpr (by norm_num)
theorem First16Slot0Cell16 : (word 683855903 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1217266217 440149333 1047021881 988745921 249130258 244288063 2095893619 1237965274) = (word 831365558 530405467 456461528 561811404 1280744295 1094510314 411678084 1698918794) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-871921934441315719) 831365558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22257748923781646054) 530405467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2419261846311610670) 456461528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9659132529938287634) 561811404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2055077540766967586) 1280744295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16256087145981834404) 1094510314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3312116537302430881) 411678084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8669177060543249491) 1698918794 2147483647).mpr (by norm_num)
theorem First16Slot0Cell15 : (word 1541543135 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 831365558 530405467 456461528 561811404 1280744295 1094510314 411678084 1698918794) = (word 1799868344 525718630 1220219298 1026350078 435637941 2137617126 24324863 163531007) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8405121765582189784) 1799868344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13997835656245623208) 525718630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-411096102597290729) 1220219298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9428337201524801158) 1026350078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3665396614501792688) 435637941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11756155546227241095) 2137617126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (637303832124250644) 24324863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8291410872054400121) 163531007 2147483647).mpr (by norm_num)
theorem First16Slot0Cell14 : (word 963650250 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1799868344 525718630 1220219298 1026350078 435637941 2137617126 24324863 163531007) = (word 327728859 1104668683 1212606867 2118073594 120448647 1191847935 1709526548 1307597657) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2467281302156225177) 327728859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12343361951064066929) 1104668683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (590772739617404985) 1212606867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10239293039223549807) 2118073594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (684654661225751284) 120448647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10712635282768023021) 1191847935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (632779057847935918) 1709526548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9352907066338440319) 1307597657 2147483647).mpr (by norm_num)
theorem First16Slot0Cell13 : (word 2074066396 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 327728859 1104668683 1212606867 2118073594 120448647 1191847935 1709526548 1307597657) = (word 2103145167 293934214 1516821840 1741701148 799980570 1827718556 2093139122 1631635423) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9212435783153238556) 2103145167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24584610707053013539) 293934214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2634177547406552483) 1516821840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12820299901988145774) 1741701148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4627712898538365739) 799980570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17665653536674726146) 1827718556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-729984544844439846) 2093139122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12528089113381264005) 1631635423 2147483647).mpr (by norm_num)
theorem First16Slot0Cell12 : (word 1762908735 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2103145167 293934214 1516821840 1741701148 799980570 1827718556 2093139122 1631635423) = (word 771089823 1197861784 1426050162 386766054 14017158 796063419 1327803414 488197564) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5090546934322534257) 771089823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29711586846968669679) 1197861784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2021356960265613710) 1426050162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16171395846992357171) 386766054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1375261489764110450) 14017158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22448529028342125129) 796063419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2928170694340428959) 1327803414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14879288787478616342) 488197564 2147483647).mpr (by norm_num)
theorem First16Slot0Cell11 : (word 1046957768 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 771089823 1197861784 1426050162 386766054 14017158 796063419 1327803414 488197564) = (word 1098944456 884868704 1290698823 930944532 1770598527 389088258 282387493 1489533541) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1632951153302814448) 1098944456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17109326063510287245) 884868704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1140041115341817234) 1290698823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8741413285764373487) 930944532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1306651154230599653) 1770598527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13246590995296310104) 389088258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3054439602854939359) 282387493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7373561207860505776) 1489533541 2147483647).mpr (by norm_num)
theorem First16Slot0Cell10 : (word 114550044 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1098944456 884868704 1290698823 930944532 1770598527 389088258 282387493 1489533541) = (word 1586127103 1704195117 586771277 678863794 606357053 1882306509 1596933289 883670378) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5245634976973399183) 1586127103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17368931535599584704) 1704195117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2855099229615601678) 586771277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10376181165931851801) 678863794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1726347981364480275) 606357053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13136997817439599608) 1882306509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3256352124103917223) 1596933289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9619770134263179640) 883670378 2147483647).mpr (by norm_num)
theorem First16Slot0Cell9 : (word 1425566910 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1586127103 1704195117 586771277 678863794 606357053 1882306509 1596933289 883670378) = (word 1032033347 1521314706 1485209581 1098337748 1871575981 597222276 2039786335 878930230) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3209311210867057830) 1032033347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20750427996869673705) 1521314706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-250114468238349441) 1485209581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13988802464425632350) 1098337748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13650105864093256) 1871575981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18360456671689310047) 597222276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1256521228252122259) 2039786335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10499753489066241246) 878930230 2147483647).mpr (by norm_num)
theorem First16Slot0Cell8 : (word 1253847952 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1032033347 1521314706 1485209581 1098337748 1871575981 597222276 2039786335 878930230) = (word 426684678 1640147250 1213301966 1810459741 1849515780 1285970091 794430397 1171443272) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1378267634422612685) 426684678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27172383053413827669) 1640147250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4943428458058111186) 1213301966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14591258745090362192) 1810459741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3302662323588729663) 1849515780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19846283601814357269) 1285970091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5986044775566189496) 794430397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11800780180283799596) 1171443272 2147483647).mpr (by norm_num)
theorem First16Slot0Cell7 : (word 676660111 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 426684678 1640147250 1213301966 1810459741 1849515780 1285970091 794430397 1171443272) = (word 832914311 813934131 537155610 798445249 1046873035 1508663467 1012579503 451232572) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8493704854955054422) 832914311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22522465032752851186) 813934131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-851249095613308) 537155610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14624745562540096905) 798445249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4143117749316181227) 1046873035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16728470477141275167) 1508663467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1184639724732112276) 1012579503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13094213007535589508) 451232572 2147483647).mpr (by norm_num)
theorem First16Slot0Cell6 : (word 262884025 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 832914311 813934131 537155610 798445249 1046873035 1508663467 1012579503 451232572) = (word 1205787625 772823062 384513766 3257751 491203705 132850430 1598330173 644177602) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2210474733492159992) 1205787625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15205758060758101834) 772823062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (757828021425178050) 384513766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10494361126688180709) 3257751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (659530773668883708) 491203705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12213125422760569153) 132850430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1446863578301464505) 1598330173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8368238676259468614) 644177602 2147483647).mpr (by norm_num)
theorem First16Slot0Cell5 : (word 1623990662 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1205787625 772823062 384513766 3257751 491203705 132850430 1598330173 644177602) = (word 922434439 1865349389 1415277814 2060072252 1839125249 950465111 806077443 169474804) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2908684118084536816) 922434439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14280324235708803732) 1865349389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3163760697159683527) 1415277814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7001084460531221193) 2060072252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3762198984092994283) 1839125249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11767331404273878835) 950465111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3654809272255695020) 806077443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4643763069878931234) 169474804 2147483647).mpr (by norm_num)
theorem First16Slot0Cell4 : (word 2046006200 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 922434439 1865349389 1415277814 2060072252 1839125249 950465111 806077443 169474804) = (word 1070865060 1640865646 494603747 1580968256 1187311461 392530603 1116665506 1227621726) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2642487457015391404) 1070865060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21709645374440689798) 1640865646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2819592460026029332) 494603747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14267589685315000010) 1580968256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (93898543263760113) 1187311461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15742735197406408230) 392530603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2636151192738331532) 1116665506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12375072744838125355) 1227621726 2147483647).mpr (by norm_num)
theorem First16Slot0Cell3 : (word 1725054993 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1070865060 1640865646 494603747 1580968256 1187311461 392530603 1116665506 1227621726) = (word 174773685 479379229 913624967 803199798 142872866 1048557182 1586074794 1509751155) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7192978277675301637) 174773685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19867601550912451175) 479379229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (529614526765706321) 913624967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11997726605261595044) 803199798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2755349345774731162) 142872866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15777668892221284852) 1048557182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (666886681496326364) 1586074794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10077370907615621772) 1509751155 2147483647).mpr (by norm_num)
theorem First16Slot0Cell2 : (word 1668452565 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 174773685 479379229 913624967 803199798 142872866 1048557182 1586074794 1509751155) = (word 1139363172 1615541086 1412271997 562461824 1869553288 68345370 1044162870 985166547) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6137784168538119741) 1139363172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19208664845862137227) 1615541086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1782396642320302055) 1412271997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9326086691354355616) 562461824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2961544281382049740) 1869553288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14200050934409687017) 68345370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (702130274183395759) 1044162870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8799063386265442242) 985166547 2147483647).mpr (by norm_num)
theorem First16Slot0Cell1 : (word 1168174994 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1139363172 1615541086 1412271997 562461824 1869553288 68345370 1044162870 985166547) = (word 846636167 128388532 2035169458 151044265 701569164 137195149 482654614 944488652) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (913722823419773029) 846636167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20457898110237340110) 128388532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5034376500159370032) 2035169458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11436564805248553589) 151044265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1903684351858219746) 701569164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15613518746026554723) 137195149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5721814496087165349) 482654614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9128060232439757812) 944488652 2147483647).mpr (by norm_num)
theorem First16Slot0Cell0 : (word 383646462 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 846636167 128388532 2035169458 151044265 701569164 137195149 482654614 944488652) = (word 1481220876 1245358638 1304716313 358542947 409182195 683454104 1081285115 1466877422) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2178341500282443505) 1481220876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14495537710387014829) 1245358638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4123907086663697614) 1304716313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6058682451712370484) 358542947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2064581198710432928) 409182195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9757352309597832737) 683454104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5377818054869608428) 1081285115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6545595743820940449) 1466877422 2147483647).mpr (by norm_num)
def First16Slot0Tail29 : List WideExact := []
theorem First16Slot0Horner29 : horner PinnedGamma First16Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First16Slot0Tail28 : List WideExact := (word 581464941 376100025 353126462 719367340 0 0 0 0) :: First16Slot0Tail29
theorem First16Slot0Horner28 : horner PinnedGamma First16Slot0Tail28 = (word 581464941 376100025 353126462 719367340 0 0 0 0) := by
  rw [First16Slot0Tail28]
  exact horner_step _ _ _ _ _ First16Slot0Horner29 First16Slot0Cell28
def First16Slot0Tail27 : List WideExact := (word 1613060480 484390464 741020355 1915363978 0 0 0 0) :: First16Slot0Tail28
theorem First16Slot0Horner27 : horner PinnedGamma First16Slot0Tail27 = (word 898749674 1932856038 1094205938 927074581 1283567792 702467829 784624366 78717436) := by
  rw [First16Slot0Tail27]
  exact horner_step _ _ _ _ _ First16Slot0Horner28 First16Slot0Cell27
def First16Slot0Tail26 : List WideExact := (word 540538034 1544160479 1674795230 1406776296 0 0 0 0) :: First16Slot0Tail27
theorem First16Slot0Horner26 : horner PinnedGamma First16Slot0Tail26 = (word 1321160172 2101937888 1390934916 1052907542 317597978 1009445534 285538452 1861667708) := by
  rw [First16Slot0Tail26]
  exact horner_step _ _ _ _ _ First16Slot0Horner27 First16Slot0Cell26
def First16Slot0Tail25 : List WideExact := (word 1613164282 0 0 0 0 0 0 0) :: First16Slot0Tail26
theorem First16Slot0Horner25 : horner PinnedGamma First16Slot0Tail25 = (word 426769610 777518666 293340868 1686275395 1488890920 35781093 1381098395 129244610) := by
  rw [First16Slot0Tail25]
  exact horner_step _ _ _ _ _ First16Slot0Horner26 First16Slot0Cell25
def First16Slot0Tail24 : List WideExact := (word 460690267 0 0 0 0 0 0 0) :: First16Slot0Tail25
theorem First16Slot0Horner24 : horner PinnedGamma First16Slot0Tail24 = (word 240486251 2013688517 517760452 1079883653 227779669 152317845 1539619293 137942404) := by
  rw [First16Slot0Tail24]
  exact horner_step _ _ _ _ _ First16Slot0Horner25 First16Slot0Cell24
def First16Slot0Tail23 : List WideExact := (word 64357049 0 0 0 0 0 0 0) :: First16Slot0Tail24
theorem First16Slot0Horner23 : horner PinnedGamma First16Slot0Tail23 = (word 1558939582 333317127 2030327767 809188716 705598712 1747852310 849250792 70709255) := by
  rw [First16Slot0Tail23]
  exact horner_step _ _ _ _ _ First16Slot0Horner24 First16Slot0Cell23
def First16Slot0Tail22 : List WideExact := (word 1438300743 0 0 0 0 0 0 0) :: First16Slot0Tail23
theorem First16Slot0Horner22 : horner PinnedGamma First16Slot0Tail22 = (word 238410350 1412867541 1210075958 1873989982 1560051780 545075578 150010045 2142534) := by
  rw [First16Slot0Tail22]
  exact horner_step _ _ _ _ _ First16Slot0Horner23 First16Slot0Cell22
def First16Slot0Tail21 : List WideExact := (word 1465183491 0 0 0 0 0 0 0) :: First16Slot0Tail22
theorem First16Slot0Horner21 : horner PinnedGamma First16Slot0Tail21 = (word 924637164 1066493376 2022169332 149444558 2125214327 2039305344 932776734 579551127) := by
  rw [First16Slot0Tail21]
  exact horner_step _ _ _ _ _ First16Slot0Horner22 First16Slot0Cell21
def First16Slot0Tail20 : List WideExact := (word 1776478445 0 0 0 0 0 0 0) :: First16Slot0Tail21
theorem First16Slot0Horner20 : horner PinnedGamma First16Slot0Tail20 = (word 1857215930 855844385 1451331384 344400726 55636218 1879794301 979206323 441757277) := by
  rw [First16Slot0Tail20]
  exact horner_step _ _ _ _ _ First16Slot0Horner21 First16Slot0Cell20
def First16Slot0Tail19 : List WideExact := (word 1023317041 0 0 0 0 0 0 0) :: First16Slot0Tail20
theorem First16Slot0Horner19 : horner PinnedGamma First16Slot0Tail19 = (word 6262635 1665388206 861526809 1519368581 1542041981 1195736078 493411477 1409815802) := by
  rw [First16Slot0Tail19]
  exact horner_step _ _ _ _ _ First16Slot0Horner20 First16Slot0Cell19
def First16Slot0Tail18 : List WideExact := (word 1737713353 0 0 0 0 0 0 0) :: First16Slot0Tail19
theorem First16Slot0Horner18 : horner PinnedGamma First16Slot0Tail18 = (word 665975612 42867787 962933995 48978554 269032259 1690941135 1785231509 2030684161) := by
  rw [First16Slot0Tail18]
  exact horner_step _ _ _ _ _ First16Slot0Horner19 First16Slot0Cell18
def First16Slot0Tail17 : List WideExact := (word 945380166 0 0 0 0 0 0 0) :: First16Slot0Tail18
theorem First16Slot0Horner17 : horner PinnedGamma First16Slot0Tail17 = (word 1217266217 440149333 1047021881 988745921 249130258 244288063 2095893619 1237965274) := by
  rw [First16Slot0Tail17]
  exact horner_step _ _ _ _ _ First16Slot0Horner18 First16Slot0Cell17
def First16Slot0Tail16 : List WideExact := (word 683855903 0 0 0 0 0 0 0) :: First16Slot0Tail17
theorem First16Slot0Horner16 : horner PinnedGamma First16Slot0Tail16 = (word 831365558 530405467 456461528 561811404 1280744295 1094510314 411678084 1698918794) := by
  rw [First16Slot0Tail16]
  exact horner_step _ _ _ _ _ First16Slot0Horner17 First16Slot0Cell16
def First16Slot0Tail15 : List WideExact := (word 1541543135 0 0 0 0 0 0 0) :: First16Slot0Tail16
theorem First16Slot0Horner15 : horner PinnedGamma First16Slot0Tail15 = (word 1799868344 525718630 1220219298 1026350078 435637941 2137617126 24324863 163531007) := by
  rw [First16Slot0Tail15]
  exact horner_step _ _ _ _ _ First16Slot0Horner16 First16Slot0Cell15
def First16Slot0Tail14 : List WideExact := (word 963650250 0 0 0 0 0 0 0) :: First16Slot0Tail15
theorem First16Slot0Horner14 : horner PinnedGamma First16Slot0Tail14 = (word 327728859 1104668683 1212606867 2118073594 120448647 1191847935 1709526548 1307597657) := by
  rw [First16Slot0Tail14]
  exact horner_step _ _ _ _ _ First16Slot0Horner15 First16Slot0Cell14
def First16Slot0Tail13 : List WideExact := (word 2074066396 0 0 0 0 0 0 0) :: First16Slot0Tail14
theorem First16Slot0Horner13 : horner PinnedGamma First16Slot0Tail13 = (word 2103145167 293934214 1516821840 1741701148 799980570 1827718556 2093139122 1631635423) := by
  rw [First16Slot0Tail13]
  exact horner_step _ _ _ _ _ First16Slot0Horner14 First16Slot0Cell13
def First16Slot0Tail12 : List WideExact := (word 1762908735 0 0 0 0 0 0 0) :: First16Slot0Tail13
theorem First16Slot0Horner12 : horner PinnedGamma First16Slot0Tail12 = (word 771089823 1197861784 1426050162 386766054 14017158 796063419 1327803414 488197564) := by
  rw [First16Slot0Tail12]
  exact horner_step _ _ _ _ _ First16Slot0Horner13 First16Slot0Cell12
def First16Slot0Tail11 : List WideExact := (word 1046957768 0 0 0 0 0 0 0) :: First16Slot0Tail12
theorem First16Slot0Horner11 : horner PinnedGamma First16Slot0Tail11 = (word 1098944456 884868704 1290698823 930944532 1770598527 389088258 282387493 1489533541) := by
  rw [First16Slot0Tail11]
  exact horner_step _ _ _ _ _ First16Slot0Horner12 First16Slot0Cell11
def First16Slot0Tail10 : List WideExact := (word 114550044 0 0 0 0 0 0 0) :: First16Slot0Tail11
theorem First16Slot0Horner10 : horner PinnedGamma First16Slot0Tail10 = (word 1586127103 1704195117 586771277 678863794 606357053 1882306509 1596933289 883670378) := by
  rw [First16Slot0Tail10]
  exact horner_step _ _ _ _ _ First16Slot0Horner11 First16Slot0Cell10
def First16Slot0Tail9 : List WideExact := (word 1425566910 0 0 0 0 0 0 0) :: First16Slot0Tail10
theorem First16Slot0Horner9 : horner PinnedGamma First16Slot0Tail9 = (word 1032033347 1521314706 1485209581 1098337748 1871575981 597222276 2039786335 878930230) := by
  rw [First16Slot0Tail9]
  exact horner_step _ _ _ _ _ First16Slot0Horner10 First16Slot0Cell9
def First16Slot0Tail8 : List WideExact := (word 1253847952 0 0 0 0 0 0 0) :: First16Slot0Tail9
theorem First16Slot0Horner8 : horner PinnedGamma First16Slot0Tail8 = (word 426684678 1640147250 1213301966 1810459741 1849515780 1285970091 794430397 1171443272) := by
  rw [First16Slot0Tail8]
  exact horner_step _ _ _ _ _ First16Slot0Horner9 First16Slot0Cell8
def First16Slot0Tail7 : List WideExact := (word 676660111 0 0 0 0 0 0 0) :: First16Slot0Tail8
theorem First16Slot0Horner7 : horner PinnedGamma First16Slot0Tail7 = (word 832914311 813934131 537155610 798445249 1046873035 1508663467 1012579503 451232572) := by
  rw [First16Slot0Tail7]
  exact horner_step _ _ _ _ _ First16Slot0Horner8 First16Slot0Cell7
def First16Slot0Tail6 : List WideExact := (word 262884025 0 0 0 0 0 0 0) :: First16Slot0Tail7
theorem First16Slot0Horner6 : horner PinnedGamma First16Slot0Tail6 = (word 1205787625 772823062 384513766 3257751 491203705 132850430 1598330173 644177602) := by
  rw [First16Slot0Tail6]
  exact horner_step _ _ _ _ _ First16Slot0Horner7 First16Slot0Cell6
def First16Slot0Tail5 : List WideExact := (word 1623990662 0 0 0 0 0 0 0) :: First16Slot0Tail6
theorem First16Slot0Horner5 : horner PinnedGamma First16Slot0Tail5 = (word 922434439 1865349389 1415277814 2060072252 1839125249 950465111 806077443 169474804) := by
  rw [First16Slot0Tail5]
  exact horner_step _ _ _ _ _ First16Slot0Horner6 First16Slot0Cell5
def First16Slot0Tail4 : List WideExact := (word 2046006200 0 0 0 0 0 0 0) :: First16Slot0Tail5
theorem First16Slot0Horner4 : horner PinnedGamma First16Slot0Tail4 = (word 1070865060 1640865646 494603747 1580968256 1187311461 392530603 1116665506 1227621726) := by
  rw [First16Slot0Tail4]
  exact horner_step _ _ _ _ _ First16Slot0Horner5 First16Slot0Cell4
def First16Slot0Tail3 : List WideExact := (word 1725054993 0 0 0 0 0 0 0) :: First16Slot0Tail4
theorem First16Slot0Horner3 : horner PinnedGamma First16Slot0Tail3 = (word 174773685 479379229 913624967 803199798 142872866 1048557182 1586074794 1509751155) := by
  rw [First16Slot0Tail3]
  exact horner_step _ _ _ _ _ First16Slot0Horner4 First16Slot0Cell3
def First16Slot0Tail2 : List WideExact := (word 1668452565 0 0 0 0 0 0 0) :: First16Slot0Tail3
theorem First16Slot0Horner2 : horner PinnedGamma First16Slot0Tail2 = (word 1139363172 1615541086 1412271997 562461824 1869553288 68345370 1044162870 985166547) := by
  rw [First16Slot0Tail2]
  exact horner_step _ _ _ _ _ First16Slot0Horner3 First16Slot0Cell2
def First16Slot0Tail1 : List WideExact := (word 1168174994 0 0 0 0 0 0 0) :: First16Slot0Tail2
theorem First16Slot0Horner1 : horner PinnedGamma First16Slot0Tail1 = (word 846636167 128388532 2035169458 151044265 701569164 137195149 482654614 944488652) := by
  rw [First16Slot0Tail1]
  exact horner_step _ _ _ _ _ First16Slot0Horner2 First16Slot0Cell1
def First16Slot0Tail0 : List WideExact := (word 383646462 0 0 0 0 0 0 0) :: First16Slot0Tail1
theorem First16Slot0Horner0 : horner PinnedGamma First16Slot0Tail0 = (word 1481220876 1245358638 1304716313 358542947 409182195 683454104 1081285115 1466877422) := by
  rw [First16Slot0Tail0]
  exact horner_step _ _ _ _ _ First16Slot0Horner1 First16Slot0Cell0
theorem First16Slot0Spine : List.ofFn First16Slot0 = First16Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First16Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨252307,by omega⟩ : Fin 262144) 0) = (word 1481220876 1245358638 1304716313 358542947 409182195 683454104 1081285115 1466877422) := by
  rw [first_batched_horner,First16Word0,First16Slot0Spine,First16Slot0Horner0]
#print axioms First16Slot0Actual
end AspisRefine.PinnedArithmetic
