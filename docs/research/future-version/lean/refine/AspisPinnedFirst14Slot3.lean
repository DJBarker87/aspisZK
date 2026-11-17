import AspisPinnedFirst14Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First14Slot3Cell28 : (word 1511565977 1609901445 1717746555 2054666899 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1511565977 1609901445 1717746555 2054666899 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First14Slot3Cell27 : (word 1572340501 2007569991 873191737 1612902440 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1511565977 1609901445 1717746555 2054666899 0 0 0 0) = (word 956316788 280435121 703105777 616812240 1666896949 1096513745 344815951 435838165) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2353879705958641997) 956316788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14339191461729862747) 280435121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1616071609319008719) 703105777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8334773094236139230) 616812240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1029194844114013510) 1666896949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10537914881428886862) 1096513745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (694633545511325248) 344815951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8749412550185192476) 435838165 2147483647).mpr (by norm_num)
theorem First14Slot3Cell26 : (word 1707823838 1250851960 62528951 950708175 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 956316788 280435121 703105777 616812240 1666896949 1096513745 344815951 435838165) = (word 284032624 723441979 1290446273 1343484044 68384723 275745460 1220771715 1810329419) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-876720291776858276) 284032624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11823431139412169028) 723441979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3097241785478638532) 1290446273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8641411468874155174) 1343484044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1892958467124703342) 68384723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9010784745354039482) 275745460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2884930153223345698) 1220771715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7216413895401650914) 1810329419 2147483647).mpr (by norm_num)
theorem First14Slot3Cell25 : (word 632849087 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 284032624 723441979 1290446273 1343484044 68384723 275745460 1220771715 1810329419) = (word 364915309 1496980392 1392309304 655219788 6290355 618814176 2037629641 26154640) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8474531129285192510) 364915309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20196393609809500589) 1496980392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1576159081750840092) 1392309304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8903455321237684584) 655219788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4964506225729672212) 6290355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14344771459954286485) 618814176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (422549589627329936) 2037629641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9488299490171726419) 26154640 2147483647).mpr (by norm_num)
theorem First14Slot3Cell24 : (word 248644407 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 364915309 1496980392 1392309304 655219788 6290355 618814176 2037629641 26154640) = (word 1678006434 951302637 342633107 1666754404 2008353497 1246303574 2053735703 1836660128) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4277599517387926640) 1678006434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19996924375963863134) 951302637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1655448139692867571) 342633107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9518361898490830836) 1666754404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2958127370342123650) 2008353497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14558552557844977790) 1246303574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3661652421270563363) 2053735703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7580508967408923683) 1836660128 2147483647).mpr (by norm_num)
theorem First14Slot3Cell23 : (word 1782520021 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1678006434 951302637 342633107 1666754404 2008353497 1246303574 2053735703 1836660128) = (word 1507429379 1054481692 1029576643 936364952 1879821940 117999813 1933581501 768564176) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7751219008317340349) 1507429379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27707082229398336540) 1054481692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2176028464521968395) 1029576643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16585312432759115779) 936364952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-221768781067480699) 1879821940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21724636750099100853) 117999813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2313409834059978948) 1933581501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13582204962709175526) 768564176 2147483647).mpr (by norm_num)
theorem First14Slot3Cell22 : (word 833728871 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1507429379 1054481692 1029576643 936364952 1879821940 117999813 1933581501 768564176) = (word 1414142189 808597285 2057420285 1978270889 1462243823 400076223 377581260 2143766467) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3010597954386559782) 1414142189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23672559046031216913) 808597285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6496530802549005644) 2057420285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12390559783470615476) 1978270889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5363781565262863386) 1462243823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17439693706034426798) 400076223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6261704825574348817) 377581260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9608893349894552723) 2143766467 2147483647).mpr (by norm_num)
theorem First14Slot3Cell21 : (word 339080009 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1414142189 808597285 2057420285 1978270889 1462243823 400076223 377581260 2143766467) = (word 285689806 1713070632 884959511 747326729 1549387831 1215820030 492809249 2102193773) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10032299705868022100) 285689806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24332391734839301993) 1713070632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1980826959688813015) 884959511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13002392083169263515) 747326729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4373331648641749978) 1549387831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17410114159722210255) 1215820030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2512505723739651799) 492809249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13771307123400108208) 2102193773 2147483647).mpr (by norm_num)
theorem First14Slot3Cell20 : (word 783391535 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 285689806 1713070632 884959511 747326729 1549387831 1215820030 492809249 2102193773) = (word 2042518225 1484612849 13336916 711187035 1901716766 1664795669 2115405229 353230724) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11609685112085929721) 2042518225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19092090899272035812) 1484612849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2168237392807738836) 13336916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12701302104738475112) 711187035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7438252953186739090) 1901716766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15849593583373951307) 1664795669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (390296296587611354) 2115405229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11029680256367413247) 353230724 2147483647).mpr (by norm_num)
theorem First14Slot3Cell19 : (word 137979718 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2042518225 1484612849 13336916 711187035 1901716766 1664795669 2115405229 353230724) = (word 812010730 624295704 1600979933 1441741836 1761614491 1045891697 1011793369 309231374) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1864534445183597700) 812010730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22154630474293305601) 624295704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4263274147823001949) 1600979933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15482822832445139294) 1441741836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5701681032869132601) 1761614491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19074204367951014605) 1045891697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3957576742674528176) 1011793369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10255736124278774710) 309231374 2147483647).mpr (by norm_num)
theorem First14Slot3Cell18 : (word 1536971079 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 812010730 624295704 1600979933 1441741836 1761614491 1045891697 1011793369 309231374) = (word 870189657 440558725 1294712202 1648558968 1857902165 607614910 1668163963 1083082877) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (419890153301379740) 870189657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20469793741877265048) 440558725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4232085293323581244) 1294712202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11988468110467519233) 1648558968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2813581491452617578) 1857902165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13813388927984299941) 607614910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4409864976522031057) 1668163963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10896254065862245836) 1083082877 2147483647).mpr (by norm_num)
theorem First14Slot3Cell17 : (word 1416269817 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 870189657 440558725 1294712202 1648558968 1857902165 607614910 1668163963 1083082877) = (word 1525543329 1339797394 1859194772 2080085313 1495194828 67923432 1035629850 1268885529) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2305566333411263907) 1525543329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24766888147246144628) 1339797394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4176727043823870296) 1859194772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12867665164569498282) 2080085313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1952130333892682856) 1495194828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16820692569635567705) 67923432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4384924624799248812) 1035629850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11736444903211741997) 1268885529 2147483647).mpr (by norm_num)
theorem First14Slot3Cell16 : (word 202568075 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1525543329 1339797394 1859194772 2080085313 1495194828 67923432 1035629850 1268885529) = (word 1033683228 1566128588 1654594235 1687736689 181500739 1915734238 1924787254 2081110384) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4386439096917276838) 1033683228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25614192696015548591) 1566128588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3995123884272388792) 1654594235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13505467790156280482) 1687736689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-419254237244656057) 181500739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18233316220094662620) 1915734238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3807402466975986552) 1924787254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12951031008028040515) 2081110384 2147483647).mpr (by norm_num)
theorem First14Slot3Cell15 : (word 1183353521 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1033683228 1566128588 1654594235 1687736689 181500739 1915734238 1924787254 2081110384) = (word 1639558066 1120920989 1059066757 1845571408 222198465 1087750218 1045722796 1143910053) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10667985068383648895) 1639558066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30251452519076750852) 1120920989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2966631608675253508) 1059066757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16719319920809297288) 1845571408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5461597736449771733) 222198465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23628268411566739048) 1087750218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (227208677898456191) 1045722796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15486928530970079166) 1143910053 2147483647).mpr (by norm_num)
theorem First14Slot3Cell14 : (word 1515863506 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1639558066 1120920989 1059066757 1845571408 222198465 1087750218 1045722796 1143910053) = (word 2033570930 1893881489 307269845 111515056 214298498 755533287 1507188793 1399516448) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7399539376292186068) 2033570930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20769507616351722568) 1893881489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-508737767565468303) 307269845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12234046693759612001) 111515056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2447467557285511920) 214298498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16474845770697389058) 755533287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-182982115071489343) 1507188793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11458616562301308675) 1399516448 2147483647).mpr (by norm_num)
theorem First14Slot3Cell13 : (word 1687530735 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2033570930 1893881489 307269845 111515056 214298498 755533287 1507188793 1399516448) = (word 1724273091 74605606 1990533327 1280359456 1293142669 582730580 985620492 304896911) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2901614120383052005) 1724273091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18153075891215337330) 74605606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (433623151283014885) 1990533327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11138042157568110453) 1280359456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-296477014724025574) 1293142669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17434102850653717240) 582730580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1629659479517950649) 985620492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7670335503149258893) 304896911 2147483647).mpr (by norm_num)
theorem First14Slot3Cell12 : (word 1629442476 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1724273091 74605606 1990533327 1280359456 1293142669 582730580 985620492 304896911) = (word 1848905985 2059465894 207286468 1269107109 1841995143 1281778726 1735591991 1770006001) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3871601005195866061) 1848905985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20084002266272467285) 2059465894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6649896134930634280) 207286468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10304617944728097482) 1269107109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5902206997855005066) 1841995143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13439127701304878402) 1281778726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5996841209740454297) 1735591991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9966630100380089189) 1770006001 2147483647).mpr (by norm_num)
theorem First14Slot3Cell11 : (word 1095011701 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1848905985 2059465894 207286468 1269107109 1841995143 1281778726 1735591991 1770006001) = (word 202881242 668987880 553449507 1231115461 1125841837 572330119 1847689455 1136521192) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8097945289700469368) 202881242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25924806147159694903) 668987880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (989256503813202186) 553449507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17119786473880940178) 1231115461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1870498170689704952) 1125841837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22285792880557489001) 572330119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1594626119357628652) 1847689455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12983225695372218863) 1136521192 2147483647).mpr (by norm_num)
theorem First14Slot3Cell10 : (word 2103843757 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 202881242 668987880 553449507 1231115461 1125841837 572330119 1847689455 1136521192) = (word 1196341677 158567429 971060221 1734641435 706530850 245864917 1902774283 1870163271) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4232885915685801905) 1196341677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20785653337272391894) 158567429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (856862054334125310) 971060221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10551528528229656708) 1734641435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-581954093954378121) 706530850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14687845660250353204) 245864917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1960145247929523356) 1902774283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9091713943790938611) 1870163271 2147483647).mpr (by norm_num)
theorem First14Slot3Cell9 : (word 1055927601 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1196341677 158567429 971060221 1734641435 706530850 245864917 1902774283 1870163271) = (word 189259455 1742979501 1397339522 1581648052 2137793521 579771320 1809752234 1383454269) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6724378712169810848) 189259455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24707140823262754383) 1742979501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1605235255059141527) 1397339522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11184259566480725775) 1581648052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-860345374927404271) 2137793521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17497428466908784316) 579771320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2042908082180908163) 1809752234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10992579449443769522) 1383454269 2147483647).mpr (by norm_num)
theorem First14Slot3Cell8 : (word 1452092624 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 189259455 1742979501 1397339522 1581648052 2137793521 579771320 1809752234 1383454269) = (word 1584719525 1607489367 1107029102 1118729279 236110769 1411387789 601122729 50471105) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4755371663024858799) 1584719525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28102225379982443811) 1607489367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2339796999891233403) 1107029102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15291229069895777431) 1118729279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1558926877407077590) 236110769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19931574894267577858) 1411387789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4037594020913058539) 601122729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13150791916968747417) 50471105 2147483647).mpr (by norm_num)
theorem First14Slot3Cell7 : (word 1278301890 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1584719525 1607489367 1107029102 1118729279 236110769 1411387789 601122729 50471105) = (word 1703511206 763910440 1366068297 728672656 390180232 325416506 497153619 881256102) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1249080756312685232) 1703511206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15114936126152000639) 763910440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (505476411593911309) 1366068297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10873650994816792990) 728672656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (395418691900542751) 390180232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13060921944967350169) 325416506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (842357302915802961) 497153619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9025139482286321039) 881256102 2147483647).mpr (by norm_num)
theorem First14Slot3Cell6 : (word 363663504 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1703511206 763910440 1366068297 728672656 390180232 325416506 497153619 881256102) = (word 1032399020 836050285 344063 1646107011 498673055 448427225 248678628 2059607226) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1027545203645460861) 1032399020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14753006808681067100) 836050285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2713696149657831284) 344063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7966647527191554579) 1646107011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (872673982397050085) 498673055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11782604846487700346) 448427225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2836335962426517460) 248678628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7485277628484617225) 2059607226 2147483647).mpr (by norm_num)
theorem First14Slot3Cell5 : (word 2088276313 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1032399020 836050285 344063 1646107011 498673055 448427225 248678628 2059607226) = (word 1276994539 2133112783 1469594060 674245515 215977701 765333413 1817496502 1575376360) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15243716028317400612) 1276994539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13721242270232833410) 2133112783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3270496485571133375) 1469594060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8773162736011909500) 674245515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8121753094409415240) 215977701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11772144213441901070) 765333413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3207605727961271156) 1817496502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8700751948420728398) 1575376360 2147483647).mpr (by norm_num)
theorem First14Slot3Cell4 : (word 988303849 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1276994539 2133112783 1469594060 674245515 215977701 765333413 1817496502 1575376360) = (word 2126626653 945832308 1564227130 1728591021 291795926 674268306 765839112 1072887522) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3488653707173290113) 2126626653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25258711639883927709) 945832308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (111641463701566359) 1564227130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13321595713445466938) 1728591021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1845716968299098254) 291795926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20715949014346160336) 674268306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2745382780588435672) 765839112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10998620971319758816) 1072887522 2147483647).mpr (by norm_num)
theorem First14Slot3Cell3 : (word 1583450020 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2126626653 945832308 1564227130 1728591021 291795926 674268306 765839112 1072887522) = (word 1425167328 340078803 435208582 1262277741 1863379233 1035072152 205788460 2037662628) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4574172924400384010) 1425167328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20488672231862856480) 340078803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1869105709494302219) 435208582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11396750996415318815) 1262277741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-439039665975035486) 1863379233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15931979778521721904) 1035072152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1636081582271563292) 205788460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11145532110987230932) 2037662628 2147483647).mpr (by norm_num)
theorem First14Slot3Cell2 : (word 86342706 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1425167328 340078803 435208582 1262277741 1863379233 1035072152 205788460 2037662628) = (word 1879033365 2061437548 1152689553 1226172404 1239631229 483202109 1231059463 1891680279) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11488751926458170340) 1879033365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16514801979440910492) 2061437548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (631932042496081889) 1152689553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11401847213444229295) 1226172404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4120978618651994641) 1239631229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13471766889992710914) 483202109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (454643738367625699) 1231059463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10548606778100704290) 1891680279 2147483647).mpr (by norm_num)
theorem First14Slot3Cell1 : (word 1975882221 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1879033365 2061437548 1152689553 1226172404 1239631229 483202109 1231059463 1891680279) = (word 346411566 1159304966 73294214 2078648819 761551769 674370216 1537448879 1149676705) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6888796453085795856) 346411566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25039939784396119519) 1159304966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1682517870873632600) 73294214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14626124220404387064) 2078648819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2548078232899581208) 761551769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20753908369082330940) 674370216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2561162848764785562) 1537448879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12260250298848402238) 1149676705 2147483647).mpr (by norm_num)
theorem First14Slot3Cell0 : (word 673822466 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 346411566 1159304966 73294214 2078648819 761551769 674370216 1537448879 1149676705) = (word 518471487 1766136130 974251537 2120116989 529984762 723043943 982642171 984489665) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9920824175264337586) 518471487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19864958598977688589) 1766136130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1988060743609619585) 974251537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11393027692273473110) 2120116989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4291300982686321665) 529984762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14773787982050275994) 723043943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1593102698070566167) 982642171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10089071549050451074) 984489665 2147483647).mpr (by norm_num)
def First14Slot3Tail29 : List WideExact := []
theorem First14Slot3Horner29 : horner PinnedGamma First14Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First14Slot3Tail28 : List WideExact := (word 1511565977 1609901445 1717746555 2054666899 0 0 0 0) :: First14Slot3Tail29
theorem First14Slot3Horner28 : horner PinnedGamma First14Slot3Tail28 = (word 1511565977 1609901445 1717746555 2054666899 0 0 0 0) := by
  rw [First14Slot3Tail28]
  exact horner_step _ _ _ _ _ First14Slot3Horner29 First14Slot3Cell28
def First14Slot3Tail27 : List WideExact := (word 1572340501 2007569991 873191737 1612902440 0 0 0 0) :: First14Slot3Tail28
theorem First14Slot3Horner27 : horner PinnedGamma First14Slot3Tail27 = (word 956316788 280435121 703105777 616812240 1666896949 1096513745 344815951 435838165) := by
  rw [First14Slot3Tail27]
  exact horner_step _ _ _ _ _ First14Slot3Horner28 First14Slot3Cell27
def First14Slot3Tail26 : List WideExact := (word 1707823838 1250851960 62528951 950708175 0 0 0 0) :: First14Slot3Tail27
theorem First14Slot3Horner26 : horner PinnedGamma First14Slot3Tail26 = (word 284032624 723441979 1290446273 1343484044 68384723 275745460 1220771715 1810329419) := by
  rw [First14Slot3Tail26]
  exact horner_step _ _ _ _ _ First14Slot3Horner27 First14Slot3Cell26
def First14Slot3Tail25 : List WideExact := (word 632849087 0 0 0 0 0 0 0) :: First14Slot3Tail26
theorem First14Slot3Horner25 : horner PinnedGamma First14Slot3Tail25 = (word 364915309 1496980392 1392309304 655219788 6290355 618814176 2037629641 26154640) := by
  rw [First14Slot3Tail25]
  exact horner_step _ _ _ _ _ First14Slot3Horner26 First14Slot3Cell25
def First14Slot3Tail24 : List WideExact := (word 248644407 0 0 0 0 0 0 0) :: First14Slot3Tail25
theorem First14Slot3Horner24 : horner PinnedGamma First14Slot3Tail24 = (word 1678006434 951302637 342633107 1666754404 2008353497 1246303574 2053735703 1836660128) := by
  rw [First14Slot3Tail24]
  exact horner_step _ _ _ _ _ First14Slot3Horner25 First14Slot3Cell24
def First14Slot3Tail23 : List WideExact := (word 1782520021 0 0 0 0 0 0 0) :: First14Slot3Tail24
theorem First14Slot3Horner23 : horner PinnedGamma First14Slot3Tail23 = (word 1507429379 1054481692 1029576643 936364952 1879821940 117999813 1933581501 768564176) := by
  rw [First14Slot3Tail23]
  exact horner_step _ _ _ _ _ First14Slot3Horner24 First14Slot3Cell23
def First14Slot3Tail22 : List WideExact := (word 833728871 0 0 0 0 0 0 0) :: First14Slot3Tail23
theorem First14Slot3Horner22 : horner PinnedGamma First14Slot3Tail22 = (word 1414142189 808597285 2057420285 1978270889 1462243823 400076223 377581260 2143766467) := by
  rw [First14Slot3Tail22]
  exact horner_step _ _ _ _ _ First14Slot3Horner23 First14Slot3Cell22
def First14Slot3Tail21 : List WideExact := (word 339080009 0 0 0 0 0 0 0) :: First14Slot3Tail22
theorem First14Slot3Horner21 : horner PinnedGamma First14Slot3Tail21 = (word 285689806 1713070632 884959511 747326729 1549387831 1215820030 492809249 2102193773) := by
  rw [First14Slot3Tail21]
  exact horner_step _ _ _ _ _ First14Slot3Horner22 First14Slot3Cell21
def First14Slot3Tail20 : List WideExact := (word 783391535 0 0 0 0 0 0 0) :: First14Slot3Tail21
theorem First14Slot3Horner20 : horner PinnedGamma First14Slot3Tail20 = (word 2042518225 1484612849 13336916 711187035 1901716766 1664795669 2115405229 353230724) := by
  rw [First14Slot3Tail20]
  exact horner_step _ _ _ _ _ First14Slot3Horner21 First14Slot3Cell20
def First14Slot3Tail19 : List WideExact := (word 137979718 0 0 0 0 0 0 0) :: First14Slot3Tail20
theorem First14Slot3Horner19 : horner PinnedGamma First14Slot3Tail19 = (word 812010730 624295704 1600979933 1441741836 1761614491 1045891697 1011793369 309231374) := by
  rw [First14Slot3Tail19]
  exact horner_step _ _ _ _ _ First14Slot3Horner20 First14Slot3Cell19
def First14Slot3Tail18 : List WideExact := (word 1536971079 0 0 0 0 0 0 0) :: First14Slot3Tail19
theorem First14Slot3Horner18 : horner PinnedGamma First14Slot3Tail18 = (word 870189657 440558725 1294712202 1648558968 1857902165 607614910 1668163963 1083082877) := by
  rw [First14Slot3Tail18]
  exact horner_step _ _ _ _ _ First14Slot3Horner19 First14Slot3Cell18
def First14Slot3Tail17 : List WideExact := (word 1416269817 0 0 0 0 0 0 0) :: First14Slot3Tail18
theorem First14Slot3Horner17 : horner PinnedGamma First14Slot3Tail17 = (word 1525543329 1339797394 1859194772 2080085313 1495194828 67923432 1035629850 1268885529) := by
  rw [First14Slot3Tail17]
  exact horner_step _ _ _ _ _ First14Slot3Horner18 First14Slot3Cell17
def First14Slot3Tail16 : List WideExact := (word 202568075 0 0 0 0 0 0 0) :: First14Slot3Tail17
theorem First14Slot3Horner16 : horner PinnedGamma First14Slot3Tail16 = (word 1033683228 1566128588 1654594235 1687736689 181500739 1915734238 1924787254 2081110384) := by
  rw [First14Slot3Tail16]
  exact horner_step _ _ _ _ _ First14Slot3Horner17 First14Slot3Cell16
def First14Slot3Tail15 : List WideExact := (word 1183353521 0 0 0 0 0 0 0) :: First14Slot3Tail16
theorem First14Slot3Horner15 : horner PinnedGamma First14Slot3Tail15 = (word 1639558066 1120920989 1059066757 1845571408 222198465 1087750218 1045722796 1143910053) := by
  rw [First14Slot3Tail15]
  exact horner_step _ _ _ _ _ First14Slot3Horner16 First14Slot3Cell15
def First14Slot3Tail14 : List WideExact := (word 1515863506 0 0 0 0 0 0 0) :: First14Slot3Tail15
theorem First14Slot3Horner14 : horner PinnedGamma First14Slot3Tail14 = (word 2033570930 1893881489 307269845 111515056 214298498 755533287 1507188793 1399516448) := by
  rw [First14Slot3Tail14]
  exact horner_step _ _ _ _ _ First14Slot3Horner15 First14Slot3Cell14
def First14Slot3Tail13 : List WideExact := (word 1687530735 0 0 0 0 0 0 0) :: First14Slot3Tail14
theorem First14Slot3Horner13 : horner PinnedGamma First14Slot3Tail13 = (word 1724273091 74605606 1990533327 1280359456 1293142669 582730580 985620492 304896911) := by
  rw [First14Slot3Tail13]
  exact horner_step _ _ _ _ _ First14Slot3Horner14 First14Slot3Cell13
def First14Slot3Tail12 : List WideExact := (word 1629442476 0 0 0 0 0 0 0) :: First14Slot3Tail13
theorem First14Slot3Horner12 : horner PinnedGamma First14Slot3Tail12 = (word 1848905985 2059465894 207286468 1269107109 1841995143 1281778726 1735591991 1770006001) := by
  rw [First14Slot3Tail12]
  exact horner_step _ _ _ _ _ First14Slot3Horner13 First14Slot3Cell12
def First14Slot3Tail11 : List WideExact := (word 1095011701 0 0 0 0 0 0 0) :: First14Slot3Tail12
theorem First14Slot3Horner11 : horner PinnedGamma First14Slot3Tail11 = (word 202881242 668987880 553449507 1231115461 1125841837 572330119 1847689455 1136521192) := by
  rw [First14Slot3Tail11]
  exact horner_step _ _ _ _ _ First14Slot3Horner12 First14Slot3Cell11
def First14Slot3Tail10 : List WideExact := (word 2103843757 0 0 0 0 0 0 0) :: First14Slot3Tail11
theorem First14Slot3Horner10 : horner PinnedGamma First14Slot3Tail10 = (word 1196341677 158567429 971060221 1734641435 706530850 245864917 1902774283 1870163271) := by
  rw [First14Slot3Tail10]
  exact horner_step _ _ _ _ _ First14Slot3Horner11 First14Slot3Cell10
def First14Slot3Tail9 : List WideExact := (word 1055927601 0 0 0 0 0 0 0) :: First14Slot3Tail10
theorem First14Slot3Horner9 : horner PinnedGamma First14Slot3Tail9 = (word 189259455 1742979501 1397339522 1581648052 2137793521 579771320 1809752234 1383454269) := by
  rw [First14Slot3Tail9]
  exact horner_step _ _ _ _ _ First14Slot3Horner10 First14Slot3Cell9
def First14Slot3Tail8 : List WideExact := (word 1452092624 0 0 0 0 0 0 0) :: First14Slot3Tail9
theorem First14Slot3Horner8 : horner PinnedGamma First14Slot3Tail8 = (word 1584719525 1607489367 1107029102 1118729279 236110769 1411387789 601122729 50471105) := by
  rw [First14Slot3Tail8]
  exact horner_step _ _ _ _ _ First14Slot3Horner9 First14Slot3Cell8
def First14Slot3Tail7 : List WideExact := (word 1278301890 0 0 0 0 0 0 0) :: First14Slot3Tail8
theorem First14Slot3Horner7 : horner PinnedGamma First14Slot3Tail7 = (word 1703511206 763910440 1366068297 728672656 390180232 325416506 497153619 881256102) := by
  rw [First14Slot3Tail7]
  exact horner_step _ _ _ _ _ First14Slot3Horner8 First14Slot3Cell7
def First14Slot3Tail6 : List WideExact := (word 363663504 0 0 0 0 0 0 0) :: First14Slot3Tail7
theorem First14Slot3Horner6 : horner PinnedGamma First14Slot3Tail6 = (word 1032399020 836050285 344063 1646107011 498673055 448427225 248678628 2059607226) := by
  rw [First14Slot3Tail6]
  exact horner_step _ _ _ _ _ First14Slot3Horner7 First14Slot3Cell6
def First14Slot3Tail5 : List WideExact := (word 2088276313 0 0 0 0 0 0 0) :: First14Slot3Tail6
theorem First14Slot3Horner5 : horner PinnedGamma First14Slot3Tail5 = (word 1276994539 2133112783 1469594060 674245515 215977701 765333413 1817496502 1575376360) := by
  rw [First14Slot3Tail5]
  exact horner_step _ _ _ _ _ First14Slot3Horner6 First14Slot3Cell5
def First14Slot3Tail4 : List WideExact := (word 988303849 0 0 0 0 0 0 0) :: First14Slot3Tail5
theorem First14Slot3Horner4 : horner PinnedGamma First14Slot3Tail4 = (word 2126626653 945832308 1564227130 1728591021 291795926 674268306 765839112 1072887522) := by
  rw [First14Slot3Tail4]
  exact horner_step _ _ _ _ _ First14Slot3Horner5 First14Slot3Cell4
def First14Slot3Tail3 : List WideExact := (word 1583450020 0 0 0 0 0 0 0) :: First14Slot3Tail4
theorem First14Slot3Horner3 : horner PinnedGamma First14Slot3Tail3 = (word 1425167328 340078803 435208582 1262277741 1863379233 1035072152 205788460 2037662628) := by
  rw [First14Slot3Tail3]
  exact horner_step _ _ _ _ _ First14Slot3Horner4 First14Slot3Cell3
def First14Slot3Tail2 : List WideExact := (word 86342706 0 0 0 0 0 0 0) :: First14Slot3Tail3
theorem First14Slot3Horner2 : horner PinnedGamma First14Slot3Tail2 = (word 1879033365 2061437548 1152689553 1226172404 1239631229 483202109 1231059463 1891680279) := by
  rw [First14Slot3Tail2]
  exact horner_step _ _ _ _ _ First14Slot3Horner3 First14Slot3Cell2
def First14Slot3Tail1 : List WideExact := (word 1975882221 0 0 0 0 0 0 0) :: First14Slot3Tail2
theorem First14Slot3Horner1 : horner PinnedGamma First14Slot3Tail1 = (word 346411566 1159304966 73294214 2078648819 761551769 674370216 1537448879 1149676705) := by
  rw [First14Slot3Tail1]
  exact horner_step _ _ _ _ _ First14Slot3Horner2 First14Slot3Cell1
def First14Slot3Tail0 : List WideExact := (word 673822466 0 0 0 0 0 0 0) :: First14Slot3Tail1
theorem First14Slot3Horner0 : horner PinnedGamma First14Slot3Tail0 = (word 518471487 1766136130 974251537 2120116989 529984762 723043943 982642171 984489665) := by
  rw [First14Slot3Tail0]
  exact horner_step _ _ _ _ _ First14Slot3Horner1 First14Slot3Cell0
theorem First14Slot3Spine : List.ofFn First14Slot3 = First14Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First14Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨214913,by omega⟩ : Fin 262144) 3) = (word 518471487 1766136130 974251537 2120116989 529984762 723043943 982642171 984489665) := by
  rw [first_batched_horner,First14Word3,First14Slot3Spine,First14Slot3Horner0]
#print axioms First14Slot3Actual
end AspisRefine.PinnedArithmetic
