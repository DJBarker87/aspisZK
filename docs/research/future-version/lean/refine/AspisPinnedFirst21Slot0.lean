import AspisPinnedFirst21Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First21Slot0Cell28 : (word 718499758 1588869328 1221076202 1284906481 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 718499758 1588869328 1221076202 1284906481 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First21Slot0Cell27 : (word 839931838 1703173667 962294262 2011903590 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 718499758 1588869328 1221076202 1284906481 0 0 0 0) = (word 1201231058 516972560 1887634784 1582218899 1626859552 1012347642 642263944 246073483) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1937799844254827979) 1201231058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10085707635708992701) 516972560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (309851427946718442) 1887634784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6085743364670812129) 1582218899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1868346176826028537) 1626859552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7669092520994473201) 1012347642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (307602712822711669) 642263944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6023800855394327197) 246073483 2147483647).mpr (by norm_num)
theorem First21Slot0Cell26 : (word 785632856 1898046048 381043500 2017725290 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1201231058 516972560 1887634784 1582218899 1626859552 1012347642 642263944 246073483) = (word 957233399 1656800452 1619101498 175231943 945481525 875515578 940228135 15921594) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (547553958803775006) 957233399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19657171465618860583) 1656800452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4749377165344058493) 1619101498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11662619119470898988) 175231943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3026792488877178814) 945481525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13217645821766551815) 875515578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4464452867639535025) 940228135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11145660017386472512) 15921594 2147483647).mpr (by norm_num)
theorem First21Slot0Cell25 : (word 912927897 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 957233399 1656800452 1619101498 175231943 945481525 875515578 940228135 15921594) = (word 876583152 244131005 1590401100 1241699656 93703921 728182432 1908831841 1642655861) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4955474812336395459) 876583152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16468457178134853536) 244131005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3638751270796047947) 1590401100 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10044278991801151545) 1241699656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3451276636258501455) 93703921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13027734883413233385) 728182432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5034603327993246790) 1908831841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7656181098319740970) 1642655861 2147483647).mpr (by norm_num)
theorem First21Slot0Cell24 : (word 1355377137 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 876583152 244131005 1590401100 1241699656 93703921 728182432 1908831841 1642655861) = (word 1194276435 643826875 1468571014 128465213 140063947 1419949406 866744230 1731505184) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4279686656019646718) 1194276435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24472787905303963350) 643826875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (650118761843342947) 1468571014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10695950448311463092) 128465213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-676996646233207163) 140063947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17308767386500367588) 1419949406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2567814790359813057) 866744230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10788821075320995048) 1731505184 2147483647).mpr (by norm_num)
theorem First21Slot0Cell23 : (word 2071700466 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1194276435 643826875 1468571014 128465213 140063947 1419949406 866744230 1731505184) = (word 1814880713 222094574 902300150 888871442 16595334 1652812019 1515926418 251732769) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4800616055155503225) 1814880713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17853615292563018722) 222094574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-588681715495544892) 902300150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9879254931989775879) 888871442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2260108474094959900) 16595334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14892785495731359215) 1652812019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2035223687465931072) 1515926418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9156020318507086639) 251732769 2147483647).mpr (by norm_num)
theorem First21Slot0Cell22 : (word 1377355777 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1814880713 222094574 902300150 888871442 16595334 1652812019 1515926418 251732769) = (word 557379260 1942623242 1992354552 1228544049 1444095820 2013017528 1723257401 1109521277) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1238370737934944124) 557379260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17272313736151099486) 1942623242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1832682494317751535) 1992354552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10167027104056149406) 1228544049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4153080400891985422) 1444095820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13806378020199988836) 2013017528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2083868057748376655) 1723257401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8585181859906359463) 1109521277 2147483647).mpr (by norm_num)
theorem First21Slot0Cell21 : (word 216698067 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 557379260 1942623242 1992354552 1228544049 1444095820 2013017528 1723257401 1109521277) = (word 153814626 187061971 1726482080 466368008 2015595238 805743381 921434843 2057023470) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3628896288354606520) 153814626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29095507404342580004) 187061971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (587389177781968880) 1726482080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17416063491833832211) 466368008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1382655591758698810) 2015595238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21965227493460694786) 805743381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3656237662528919882) 921434843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14930776663694386018) 2057023470 2147483647).mpr (by norm_num)
theorem First21Slot0Cell20 : (word 110835114 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 153814626 187061971 1726482080 466368008 2015595238 805743381 921434843 2057023470) = (word 928088910 514705764 1337179232 1013248497 103796120 697326910 2070192477 15988612) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5053585197252647620) 928088910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21571191521282441363) 514705764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2516004770013934172) 1337179232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10953522487528225945) 1013248497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1851636586616948499) 103796120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14817481088033346597) 697326910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4914950749139095048) 2070192477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10651741849478154740) 15988612 2147483647).mpr (by norm_num)
theorem First21Slot0Cell19 : (word 926720675 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 928088910 514705764 1337179232 1013248497 103796120 697326910 2070192477 15988612) = (word 1632618722 2136360523 1854130911 1902203008 307789316 724441462 1995782261 1296172960) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4633321973638106447) 1632618722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20160633375604104141) 2136360523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3219537219495107273) 1854130911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9225319102050171598) 1902203008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5185055463765341457) 307789316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13976536235028567588) 724441462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3985765022030931998) 1995782261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7996287497716956517) 1296172960 2147483647).mpr (by norm_num)
theorem First21Slot0Cell18 : (word 186778017 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1632618722 2136360523 1854130911 1902203008 307789316 724441462 1995782261 1296172960) = (word 204025748 354086691 980257612 364708491 657401476 189764697 662653693 188675082) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4291657866877124668) 204025748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30128442771666598135) 354086691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1056031440944102732) 980257612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15746595483917662260) 364708491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1184666027589323400) 657401476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23125785115903458881) 189764697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2550059814121637685) 662653693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14062807992691896654) 188675082 2147483647).mpr (by norm_num)
theorem First21Slot0Cell17 : (word 1331227780 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 204025748 354086691 980257612 364708491 657401476 189764697 662653693 188675082) = (word 2045701452 42029317 556844598 2048849057 1781322988 380690968 1561007593 732381670) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2094838166896391391) 2045701452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10095737661618309423) 42029317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2465524266280561586) 556844598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4799405181037519222) 2048849057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1920396680564283318) 1781322988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6582727699938921000) 380690968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3088089740874146661) 1561007593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4369371205747147257) 732381670 2147483647).mpr (by norm_num)
theorem First21Slot0Cell16 : (word 1304129286 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2045701452 42029317 556844598 2048849057 1781322988 380690968 1561007593 732381670) = (word 1111089260 166680237 556610267 1734873232 1382504828 516705929 1054740936 144385380) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1638915494864547240) 1111089260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21815897621812482062) 166680237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5766210454240218915) 556610267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12093329281770310333) 1734873232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4636490914074139044) 1382504828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15458085202886132055) 516705929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3520911055773793761) 1054740936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10625507338971275296) 144385380 2147483647).mpr (by norm_num)
theorem First21Slot0Cell15 : (word 139734823 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1111089260 166680237 556610267 1734873232 1382504828 516705929 1054740936 144385380) = (word 561184191 1515052054 1188281796 702656314 1080168957 631626493 654535289 1524405537) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-819550357658910934) 561184191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15817316498135388409) 1515052054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3806899005878311120) 1188281796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9246270260548402072) 702656314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3210939989131196460) 1080168957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10636518274095700211) 631626493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2298812948345609748) 654535289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8263083734455277407) 1524405537 2147483647).mpr (by norm_num)
theorem First21Slot0Cell14 : (word 372806464 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 561184191 1515052054 1188281796 702656314 1080168957 631626493 654535289 1524405537) = (word 2033943851 1996933713 343555165 138623445 288075018 190720221 905653487 900173630) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6309297194686364181) 2033943851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18013940296652032970) 1996933713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-22479845588338953) 343555165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10577238480028396828) 138623445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3945655037447946817) 288075018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14306773263253400547) 190720221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1856267621078768077) 905653487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9344894712102262471) 900173630 2147483647).mpr (by norm_num)
theorem First21Slot0Cell13 : (word 111589248 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2033943851 1996933713 343555165 138623445 288075018 190720221 905653487 900173630) = (word 1791825533 439587443 402317437 134927961 363176290 1079629547 1640998737 1706824164) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-947533797604607890) 1791825533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13656648833770667756) 439587443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1606165930527056302) 402317437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8847160550887258892) 134927961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (430957632823459332) 363176290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13748663371903776236) 1079629547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1850492479941582107) 1640998737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5792686121996816183) 1706824164 2147483647).mpr (by norm_num)
theorem First21Slot0Cell12 : (word 612167349 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1791825533 439587443 402317437 134927961 363176290 1079629547 1640998737 1706824164) = (word 1314058654 863978659 140872601 1940300989 457825053 1081553565 1203870192 427521110) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3470139690971839245) 1314058654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18364124432291221728) 863978659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (910416361470076386) 140872601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10072002211813573488) 1940300989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (713423967406042234) 457825053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16020879633696948304) 1081553565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2135389061106155485) 1203870192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7902238149880229087) 427521110 2147483647).mpr (by norm_num)
theorem First21Slot0Cell11 : (word 121934865 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1314058654 863978659 140872601 1940300989 457825053 1081553565 1203870192 427521110) = (word 1236932180 2066886352 1006187524 663270175 742445552 1011934999 730042841 2117971134) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5775279417621878170) 1236932180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16552149151019177700) 2066886352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-336273567776861677) 1006187524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10746457030840715174) 663270175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-607655833188271754) 742445552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13085088214788719174) 1011934999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1109336855992737322) 730042841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9237083752123612998) 2117971134 2147483647).mpr (by norm_num)
theorem First21Slot0Cell10 : (word 904775167 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1236932180 2066886352 1006187524 663270175 742445552 1011934999 730042841 2117971134) = (word 1883411916 2099210009 1734104010 793285928 936451709 1921720659 458139031 1934480560) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9983214253938993472) 1883411916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20363535926264841988) 2099210009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1814067636335145574) 1734104010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12864458252938189799) 793285928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6213603301543940849) 936451709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18057043276226895599) 1921720659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (482747690726753448) 458139031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10887501698610068086) 1934480560 2147483647).mpr (by norm_num)
theorem First21Slot0Cell9 : (word 672089433 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1883411916 2099210009 1734104010 793285928 936451709 1921720659 458139031 1934480560) = (word 1566738577 1229120607 480532639 1428494480 772519059 1907941729 1966629130 438434692) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8876368590232556292) 1566738577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23158823115617308290) 1229120607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-886863475320429597) 480532639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15851698361924845876) 1428494480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4935769092720528318) 772519059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20497631210935972709) 1907941729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1498824254053848987) 1966629130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13786728878262804932) 438434692 2147483647).mpr (by norm_num)
theorem First21Slot0Cell8 : (word 1816448493 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1566738577 1229120607 480532639 1428494480 772519059 1907941729 1966629130 438434692) = (word 1340923978 1065720489 1799350575 163563865 583447904 1457001077 2057545106 182159875) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2311124961872156644) 1340923978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22560583168386598124) 1065720489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (762122524130063460) 1799350575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14601365645447321587) 163563865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2010683424531542408) 583447904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18347006299568128102) 1457001077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1211098904004019584) 2057545106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11411273432954933388) 182159875 2147483647).mpr (by norm_num)
theorem First21Slot0Cell7 : (word 1150818946 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1340923978 1065720489 1799350575 163563865 583447904 1457001077 2057545106 182159875) = (word 1878953372 1182908004 128440858 852894575 1994503576 1565190787 2086805068 1568657425) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (7123767108726760633) 1878953372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22775344742375698336) 1182908004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4275501224599262893) 128440858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12182300782513991524) 852894575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6429017436350106368) 1994503576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17456333067626493344) 1565190787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6244726658361633453) 2086805068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9466660125784614299) 1568657425 2147483647).mpr (by norm_num)
theorem First21Slot0Cell6 : (word 1408804708 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1878953372 1182908004 128440858 852894575 1994503576 1565190787 2086805068 1568657425) = (word 1796590166 136058361 550434593 791622395 346462747 1356453568 738736863 1656439920) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4422197020306742307) 1796590166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25321430990633860940) 136058361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2641805188049653628) 550434593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16255600981151069449) 791622395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1654464710297971796) 346462747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21250175197587850042) 1356453568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3148506667019452059) 738736863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12007690906614595049) 1656439920 2147483647).mpr (by norm_num)
theorem First21Slot0Cell5 : (word 1615586636 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1796590166 136058361 550434593 791622395 346462747 1356453568 738736863 1656439920) = (word 1442874284 523974727 1870451083 666273563 1387226170 319913259 2004228136 374459361) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7628681574996930911) 1442874284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15475412309990690114) 523974727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-459800088315697911) 1870451083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9631554736174020376) 666273563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1945841854646751758) 1387226170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13432137114938534420) 319913259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (71110411838870291) 2004228136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8854083099954364553) 374459361 2147483647).mpr (by norm_num)
theorem First21Slot0Cell4 : (word 514253979 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1442874284 523974727 1870451083 666273563 1387226170 319913259 2004228136 374459361) = (word 1167893973 227314019 1666268702 796949373 419544558 954198083 725566968 2001802433) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (7692995074998051150) 1167893973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23925263438433833138) 227314019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7658433877408533515) 1666268702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11173060713354828912) 796949373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8029262943611151798) 419544558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16518563040390837534) 954198083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8042649895263588103) 725566968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9347894518078000045) 2001802433 2147483647).mpr (by norm_num)
theorem First21Slot0Cell3 : (word 433707374 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1167893973 227314019 1666268702 796949373 419544558 954198083 725566968 2001802433) = (word 1438599068 1186415932 1935667184 385399425 1883199738 332335382 659608961 1670735244) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7043038356837821502) 1438599068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19464379815068993687) 1186415932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (163512561471724627) 1935667184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9789570641383499068) 385399425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3040094195179027428) 1883199738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14742611370270686006) 332335382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2022405159152175091) 659608961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10262475227824791513) 1670735244 2147483647).mpr (by norm_num)
theorem First21Slot0Cell2 : (word 926909307 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1438599068 1186415932 1935667184 385399425 1883199738 332335382 659608961 1670735244) = (word 2048189444 1190569325 202994267 1107403037 731377602 2020876314 1608551330 129207698) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1390495992244275841) 2048189444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21559619851423602011) 1190569325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4901186143746288817) 202994267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11839205150212686948) 1107403037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (509928043627720205) 731377602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16540891088212854394) 2020876314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6144072108631148946) 1608551330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10465169473214876975) 129207698 2147483647).mpr (by norm_num)
theorem First21Slot0Cell1 : (word 1689837976 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2048189444 1190569325 202994267 1107403037 731377602 2020876314 1608551330 129207698) = (word 2026406824 1261369278 1285469548 725832256 85534868 2094152681 1788022795 199218465) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-692698209402589603) 2026406824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18609067626498725608) 1261369278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1361254574045161927) 1285469548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13566645876708245798) 725832256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3372199208114208243) 85534868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16389468700621409793) 2094152681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1112526677032965583) 1788022795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9921526662980117825) 199218465 2147483647).mpr (by norm_num)
theorem First21Slot0Cell0 : (word 119462292 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2026406824 1261369278 1285469548 725832256 85534868 2094152681 1788022795 199218465) = (word 1523242871 221357409 851553822 1754670509 2070078 1553134994 77994217 1928243903) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2422009535524859337) 1523242871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21664482164132167135) 221357409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1712823429313812083) 851553822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13571552405424076711) 1754670509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4160372869515598867) 2070078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18215349156065517174) 1553134994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2941015533665184977) 77994217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10651208929701086864) 1928243903 2147483647).mpr (by norm_num)
def First21Slot0Tail29 : List WideExact := []
theorem First21Slot0Horner29 : horner PinnedGamma First21Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First21Slot0Tail28 : List WideExact := (word 718499758 1588869328 1221076202 1284906481 0 0 0 0) :: First21Slot0Tail29
theorem First21Slot0Horner28 : horner PinnedGamma First21Slot0Tail28 = (word 718499758 1588869328 1221076202 1284906481 0 0 0 0) := by
  rw [First21Slot0Tail28]
  exact horner_step _ _ _ _ _ First21Slot0Horner29 First21Slot0Cell28
def First21Slot0Tail27 : List WideExact := (word 839931838 1703173667 962294262 2011903590 0 0 0 0) :: First21Slot0Tail28
theorem First21Slot0Horner27 : horner PinnedGamma First21Slot0Tail27 = (word 1201231058 516972560 1887634784 1582218899 1626859552 1012347642 642263944 246073483) := by
  rw [First21Slot0Tail27]
  exact horner_step _ _ _ _ _ First21Slot0Horner28 First21Slot0Cell27
def First21Slot0Tail26 : List WideExact := (word 785632856 1898046048 381043500 2017725290 0 0 0 0) :: First21Slot0Tail27
theorem First21Slot0Horner26 : horner PinnedGamma First21Slot0Tail26 = (word 957233399 1656800452 1619101498 175231943 945481525 875515578 940228135 15921594) := by
  rw [First21Slot0Tail26]
  exact horner_step _ _ _ _ _ First21Slot0Horner27 First21Slot0Cell26
def First21Slot0Tail25 : List WideExact := (word 912927897 0 0 0 0 0 0 0) :: First21Slot0Tail26
theorem First21Slot0Horner25 : horner PinnedGamma First21Slot0Tail25 = (word 876583152 244131005 1590401100 1241699656 93703921 728182432 1908831841 1642655861) := by
  rw [First21Slot0Tail25]
  exact horner_step _ _ _ _ _ First21Slot0Horner26 First21Slot0Cell25
def First21Slot0Tail24 : List WideExact := (word 1355377137 0 0 0 0 0 0 0) :: First21Slot0Tail25
theorem First21Slot0Horner24 : horner PinnedGamma First21Slot0Tail24 = (word 1194276435 643826875 1468571014 128465213 140063947 1419949406 866744230 1731505184) := by
  rw [First21Slot0Tail24]
  exact horner_step _ _ _ _ _ First21Slot0Horner25 First21Slot0Cell24
def First21Slot0Tail23 : List WideExact := (word 2071700466 0 0 0 0 0 0 0) :: First21Slot0Tail24
theorem First21Slot0Horner23 : horner PinnedGamma First21Slot0Tail23 = (word 1814880713 222094574 902300150 888871442 16595334 1652812019 1515926418 251732769) := by
  rw [First21Slot0Tail23]
  exact horner_step _ _ _ _ _ First21Slot0Horner24 First21Slot0Cell23
def First21Slot0Tail22 : List WideExact := (word 1377355777 0 0 0 0 0 0 0) :: First21Slot0Tail23
theorem First21Slot0Horner22 : horner PinnedGamma First21Slot0Tail22 = (word 557379260 1942623242 1992354552 1228544049 1444095820 2013017528 1723257401 1109521277) := by
  rw [First21Slot0Tail22]
  exact horner_step _ _ _ _ _ First21Slot0Horner23 First21Slot0Cell22
def First21Slot0Tail21 : List WideExact := (word 216698067 0 0 0 0 0 0 0) :: First21Slot0Tail22
theorem First21Slot0Horner21 : horner PinnedGamma First21Slot0Tail21 = (word 153814626 187061971 1726482080 466368008 2015595238 805743381 921434843 2057023470) := by
  rw [First21Slot0Tail21]
  exact horner_step _ _ _ _ _ First21Slot0Horner22 First21Slot0Cell21
def First21Slot0Tail20 : List WideExact := (word 110835114 0 0 0 0 0 0 0) :: First21Slot0Tail21
theorem First21Slot0Horner20 : horner PinnedGamma First21Slot0Tail20 = (word 928088910 514705764 1337179232 1013248497 103796120 697326910 2070192477 15988612) := by
  rw [First21Slot0Tail20]
  exact horner_step _ _ _ _ _ First21Slot0Horner21 First21Slot0Cell20
def First21Slot0Tail19 : List WideExact := (word 926720675 0 0 0 0 0 0 0) :: First21Slot0Tail20
theorem First21Slot0Horner19 : horner PinnedGamma First21Slot0Tail19 = (word 1632618722 2136360523 1854130911 1902203008 307789316 724441462 1995782261 1296172960) := by
  rw [First21Slot0Tail19]
  exact horner_step _ _ _ _ _ First21Slot0Horner20 First21Slot0Cell19
def First21Slot0Tail18 : List WideExact := (word 186778017 0 0 0 0 0 0 0) :: First21Slot0Tail19
theorem First21Slot0Horner18 : horner PinnedGamma First21Slot0Tail18 = (word 204025748 354086691 980257612 364708491 657401476 189764697 662653693 188675082) := by
  rw [First21Slot0Tail18]
  exact horner_step _ _ _ _ _ First21Slot0Horner19 First21Slot0Cell18
def First21Slot0Tail17 : List WideExact := (word 1331227780 0 0 0 0 0 0 0) :: First21Slot0Tail18
theorem First21Slot0Horner17 : horner PinnedGamma First21Slot0Tail17 = (word 2045701452 42029317 556844598 2048849057 1781322988 380690968 1561007593 732381670) := by
  rw [First21Slot0Tail17]
  exact horner_step _ _ _ _ _ First21Slot0Horner18 First21Slot0Cell17
def First21Slot0Tail16 : List WideExact := (word 1304129286 0 0 0 0 0 0 0) :: First21Slot0Tail17
theorem First21Slot0Horner16 : horner PinnedGamma First21Slot0Tail16 = (word 1111089260 166680237 556610267 1734873232 1382504828 516705929 1054740936 144385380) := by
  rw [First21Slot0Tail16]
  exact horner_step _ _ _ _ _ First21Slot0Horner17 First21Slot0Cell16
def First21Slot0Tail15 : List WideExact := (word 139734823 0 0 0 0 0 0 0) :: First21Slot0Tail16
theorem First21Slot0Horner15 : horner PinnedGamma First21Slot0Tail15 = (word 561184191 1515052054 1188281796 702656314 1080168957 631626493 654535289 1524405537) := by
  rw [First21Slot0Tail15]
  exact horner_step _ _ _ _ _ First21Slot0Horner16 First21Slot0Cell15
def First21Slot0Tail14 : List WideExact := (word 372806464 0 0 0 0 0 0 0) :: First21Slot0Tail15
theorem First21Slot0Horner14 : horner PinnedGamma First21Slot0Tail14 = (word 2033943851 1996933713 343555165 138623445 288075018 190720221 905653487 900173630) := by
  rw [First21Slot0Tail14]
  exact horner_step _ _ _ _ _ First21Slot0Horner15 First21Slot0Cell14
def First21Slot0Tail13 : List WideExact := (word 111589248 0 0 0 0 0 0 0) :: First21Slot0Tail14
theorem First21Slot0Horner13 : horner PinnedGamma First21Slot0Tail13 = (word 1791825533 439587443 402317437 134927961 363176290 1079629547 1640998737 1706824164) := by
  rw [First21Slot0Tail13]
  exact horner_step _ _ _ _ _ First21Slot0Horner14 First21Slot0Cell13
def First21Slot0Tail12 : List WideExact := (word 612167349 0 0 0 0 0 0 0) :: First21Slot0Tail13
theorem First21Slot0Horner12 : horner PinnedGamma First21Slot0Tail12 = (word 1314058654 863978659 140872601 1940300989 457825053 1081553565 1203870192 427521110) := by
  rw [First21Slot0Tail12]
  exact horner_step _ _ _ _ _ First21Slot0Horner13 First21Slot0Cell12
def First21Slot0Tail11 : List WideExact := (word 121934865 0 0 0 0 0 0 0) :: First21Slot0Tail12
theorem First21Slot0Horner11 : horner PinnedGamma First21Slot0Tail11 = (word 1236932180 2066886352 1006187524 663270175 742445552 1011934999 730042841 2117971134) := by
  rw [First21Slot0Tail11]
  exact horner_step _ _ _ _ _ First21Slot0Horner12 First21Slot0Cell11
def First21Slot0Tail10 : List WideExact := (word 904775167 0 0 0 0 0 0 0) :: First21Slot0Tail11
theorem First21Slot0Horner10 : horner PinnedGamma First21Slot0Tail10 = (word 1883411916 2099210009 1734104010 793285928 936451709 1921720659 458139031 1934480560) := by
  rw [First21Slot0Tail10]
  exact horner_step _ _ _ _ _ First21Slot0Horner11 First21Slot0Cell10
def First21Slot0Tail9 : List WideExact := (word 672089433 0 0 0 0 0 0 0) :: First21Slot0Tail10
theorem First21Slot0Horner9 : horner PinnedGamma First21Slot0Tail9 = (word 1566738577 1229120607 480532639 1428494480 772519059 1907941729 1966629130 438434692) := by
  rw [First21Slot0Tail9]
  exact horner_step _ _ _ _ _ First21Slot0Horner10 First21Slot0Cell9
def First21Slot0Tail8 : List WideExact := (word 1816448493 0 0 0 0 0 0 0) :: First21Slot0Tail9
theorem First21Slot0Horner8 : horner PinnedGamma First21Slot0Tail8 = (word 1340923978 1065720489 1799350575 163563865 583447904 1457001077 2057545106 182159875) := by
  rw [First21Slot0Tail8]
  exact horner_step _ _ _ _ _ First21Slot0Horner9 First21Slot0Cell8
def First21Slot0Tail7 : List WideExact := (word 1150818946 0 0 0 0 0 0 0) :: First21Slot0Tail8
theorem First21Slot0Horner7 : horner PinnedGamma First21Slot0Tail7 = (word 1878953372 1182908004 128440858 852894575 1994503576 1565190787 2086805068 1568657425) := by
  rw [First21Slot0Tail7]
  exact horner_step _ _ _ _ _ First21Slot0Horner8 First21Slot0Cell7
def First21Slot0Tail6 : List WideExact := (word 1408804708 0 0 0 0 0 0 0) :: First21Slot0Tail7
theorem First21Slot0Horner6 : horner PinnedGamma First21Slot0Tail6 = (word 1796590166 136058361 550434593 791622395 346462747 1356453568 738736863 1656439920) := by
  rw [First21Slot0Tail6]
  exact horner_step _ _ _ _ _ First21Slot0Horner7 First21Slot0Cell6
def First21Slot0Tail5 : List WideExact := (word 1615586636 0 0 0 0 0 0 0) :: First21Slot0Tail6
theorem First21Slot0Horner5 : horner PinnedGamma First21Slot0Tail5 = (word 1442874284 523974727 1870451083 666273563 1387226170 319913259 2004228136 374459361) := by
  rw [First21Slot0Tail5]
  exact horner_step _ _ _ _ _ First21Slot0Horner6 First21Slot0Cell5
def First21Slot0Tail4 : List WideExact := (word 514253979 0 0 0 0 0 0 0) :: First21Slot0Tail5
theorem First21Slot0Horner4 : horner PinnedGamma First21Slot0Tail4 = (word 1167893973 227314019 1666268702 796949373 419544558 954198083 725566968 2001802433) := by
  rw [First21Slot0Tail4]
  exact horner_step _ _ _ _ _ First21Slot0Horner5 First21Slot0Cell4
def First21Slot0Tail3 : List WideExact := (word 433707374 0 0 0 0 0 0 0) :: First21Slot0Tail4
theorem First21Slot0Horner3 : horner PinnedGamma First21Slot0Tail3 = (word 1438599068 1186415932 1935667184 385399425 1883199738 332335382 659608961 1670735244) := by
  rw [First21Slot0Tail3]
  exact horner_step _ _ _ _ _ First21Slot0Horner4 First21Slot0Cell3
def First21Slot0Tail2 : List WideExact := (word 926909307 0 0 0 0 0 0 0) :: First21Slot0Tail3
theorem First21Slot0Horner2 : horner PinnedGamma First21Slot0Tail2 = (word 2048189444 1190569325 202994267 1107403037 731377602 2020876314 1608551330 129207698) := by
  rw [First21Slot0Tail2]
  exact horner_step _ _ _ _ _ First21Slot0Horner3 First21Slot0Cell2
def First21Slot0Tail1 : List WideExact := (word 1689837976 0 0 0 0 0 0 0) :: First21Slot0Tail2
theorem First21Slot0Horner1 : horner PinnedGamma First21Slot0Tail1 = (word 2026406824 1261369278 1285469548 725832256 85534868 2094152681 1788022795 199218465) := by
  rw [First21Slot0Tail1]
  exact horner_step _ _ _ _ _ First21Slot0Horner2 First21Slot0Cell1
def First21Slot0Tail0 : List WideExact := (word 119462292 0 0 0 0 0 0 0) :: First21Slot0Tail1
theorem First21Slot0Horner0 : horner PinnedGamma First21Slot0Tail0 = (word 1523242871 221357409 851553822 1754670509 2070078 1553134994 77994217 1928243903) := by
  rw [First21Slot0Tail0]
  exact horner_step _ _ _ _ _ First21Slot0Horner1 First21Slot0Cell0
theorem First21Slot0Spine : List.ofFn First21Slot0 = First21Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First21Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨187875,by omega⟩ : Fin 262144) 0) = (word 1523242871 221357409 851553822 1754670509 2070078 1553134994 77994217 1928243903) := by
  rw [first_batched_horner,First21Word0,First21Slot0Spine,First21Slot0Horner0]
#print axioms First21Slot0Actual
end AspisRefine.PinnedArithmetic
