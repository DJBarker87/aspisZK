import AspisPinnedFirst11Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First11Slot1Cell28 : (word 1894133480 55139246 1040742727 136123578 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1894133480 55139246 1040742727 136123578 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First11Slot1Cell27 : (word 1101362855 1349754458 1859875488 978115330 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1894133480 55139246 1040742727 136123578 0 0 0 0) = (word 562097916 2072552882 460648092 83726791 797020074 1944162510 2133245143 1470388078) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4559815986742656517) 562097916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5633433639953674649) 2072552882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4376477061359612213) 460648092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2902858067125962166) 83726791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4626799549570493519) 797020074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4903993776344963095) 1944162510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3280113743431475379) 2133245143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2796442436963298373) 1470388078 2147483647).mpr (by norm_num)
theorem First11Slot1Cell26 : (word 268093878 475270519 564270804 1432810087 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 562097916 2072552882 460648092 83726791 797020074 1944162510 2133245143 1470388078) = (word 727883496 804525283 943419522 630135262 1171270678 1711457571 1675777898 1955350113) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4755292653663354404) 727883496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23171146248237559648) 804525283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2049719141641776663) 943419522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14619055724992165479) 630135262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2371893017618056101) 1171270678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20207344634162377564) 1711457571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1505611803178587008) 1675777898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10437545407194664417) 1955350113 2147483647).mpr (by norm_num)
theorem First11Slot1Cell25 : (word 1719134069 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 727883496 804525283 943419522 630135262 1171270678 1711457571 1675777898 1955350113) = (word 1193423086 952973728 734309253 1711988331 2059970640 454222597 1579712602 373230290) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7100805643564977367) 1193423086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23770052061412776137) 952973728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-545021876323923830) 734309253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13711398589173433771) 1711988331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2503857117345635870) 2059970640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18767752384291142730) 454222597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2112807111292623515) 1579712602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11696637644344225505) 373230290 2147483647).mpr (by norm_num)
theorem First11Slot1Cell24 : (word 1302578103 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1193423086 952973728 734309253 1711988331 2059970640 454222597 1579712602 373230290) = (word 2118222502 966688293 2005726671 1891074895 614160824 599657140 665290737 878879490) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (55252056968588223) 2118222502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21873990761820614840) 966688293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5132261396772949174) 2005726671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12748604809815210558) 1891074895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3808052912692232658) 614160824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15500813296398902159) 599657140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4101445798646055294) 665290737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10388478868675366405) 878879490 2147483647).mpr (by norm_num)
theorem First11Slot1Cell23 : (word 597038449 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2118222502 966688293 2005726671 1891074895 614160824 599657140 665290737 878879490) = (word 1544947358 1903520983 2102587715 969913300 1412302414 1922610492 447717178 394790242) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2927106368507453929) 1544947358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21863254746829269021) 1903520983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3298797424507851700) 2102587715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12016879185294697451) 969913300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (636458768632362637) 1412302414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16212313334070725392) 1922610492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2896634966971108074) 447717178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11996744451059746391) 394790242 2147483647).mpr (by norm_num)
theorem First11Slot1Cell22 : (word 2030436332 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1544947358 1903520983 2102587715 969913300 1412302414 1922610492 447717178 394790242) = (word 62806959 806924406 1261647901 1001754073 38607386 782912724 277686644 1621340017) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-502102663963475172) 62806959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21106070334130948648) 806924406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2569755937730462027) 1261647901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14953282424403662735) 1001754073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (729989232785504108) 38607386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17078875911377491586) 782912724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3907114623594885466) 277686644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12728566111354341518) 1621340017 2147483647).mpr (by norm_num)
theorem First11Slot1Cell21 : (word 2056554728 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 62806959 806924406 1261647901 1001754073 38607386 782912724 277686644 1621340017) = (word 990067284 351623728 1477439013 786873974 570549725 1489115477 470146748 914441163) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10010749111913029403) 990067284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14320914494769406582) 351623728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3258664561485405579) 1477439013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7605071547158590950) 786873974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7072794503151542240) 570549725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10736609236449617637) 1489115477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-955180185034369697) 470146748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8437459966474944900) 914441163 2147483647).mpr (by norm_num)
theorem First11Slot1Cell20 : (word 723821769 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 990067284 351623728 1477439013 786873974 570549725 1489115477 470146748 914441163) = (word 618897044 297717603 939542912 1138688943 1557155705 838221517 820244871 1865507755) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3553693214457847582) 618897044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15509486510100793282) 297717603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (496889985567665122) 939542912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9471398865849331073) 1138688943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-858339084615865043) 1557155705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11812131819310809134) 838221517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1805159049940534360) 820244871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9251478515145616967) 1865507755 2147483647).mpr (by norm_num)
theorem First11Slot1Cell19 : (word 219639584 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 618897044 297717603 939542912 1138688943 1557155705 838221517 820244871 1865507755) = (word 1811702374 1000332814 1462988296 1231673532 1135797939 897865605 392779891 403717250) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8482041170209740437) 1811702374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19261240497670489517) 1000332814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (732626898179181944) 1462988296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10805346829068221784) 1231673532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3199698429714227138) 1135797939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14012788613169118594) 897865605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1785857711306969138) 392779891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10375434431905552182) 403717250 2147483647).mpr (by norm_num)
theorem First11Slot1Cell18 : (word 1454813972 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1811702374 1000332814 1462988296 1231673532 1135797939 897865605 392779891 403717250) = (word 589395130 1933566560 1911328071 1966875376 794198638 46471050 668426934 1132784184) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-571963811167108905) 589395130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16741154518860223409) 1933566560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3685902510844715947) 1911328071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10915342804071085577) 1966875376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1949922245408684679) 794198638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13042103728025853708) 46471050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3188407587420267288) 668426934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9759677403476671599) 1132784184 2147483647).mpr (by norm_num)
theorem First11Slot1Cell17 : (word 447580154 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 589395130 1933566560 1911328071 1966875376 794198638 46471050 668426934 1132784184) = (word 170261285 545786670 295233280 545589853 1250830485 1403103294 1816456805 63598698) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6576210784451509022) 170261285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22133572163672968687) 545786670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (534135041501275397) 295233280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11637884076777596554) 545589853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4374419587778197641) 1250830485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15733656298982428197) 1403103294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1619271958066843613) 1816456805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11633365104982386829) 63598698 2147483647).mpr (by norm_num)
theorem First11Slot1Cell16 : (word 1675221239 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 170261285 545786670 295233280 545589853 1250830485 1403103294 1816456805 63598698) = (word 1190095508 1222273980 1864035422 209999361 1702346644 1834695866 79476843 465539486) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1833018815224416455) 1190095508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16227296829286681278) 1222273980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1826847660861449173) 1864035422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9913703401539714191) 209999361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3505829996028056567) 1702346644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11878453940757053151) 1834695866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2856498890229945140) 79476843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7146222555683527298) 465539486 2147483647).mpr (by norm_num)
theorem First11Slot1Cell15 : (word 1285545782 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1190095508 1222273980 1864035422 209999361 1702346644 1834695866 79476843 465539486) = (word 1696403881 1722813471 299664108 1042748336 1812146215 1936048113 1477312761 1680369283) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (798515856378381768) 1696403881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15895080942092596303) 1722813471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3177599226694225817) 299664108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12000352454015414714) 1042748336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1423796443050572163) 1812146215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12989785687482680682) 1936048113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4637862857719153044) 1477312761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10043212889015653551) 1680369283 2147483647).mpr (by norm_num)
theorem First11Slot1Cell14 : (word 592660747 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1696403881 1722813471 299664108 1042748336 1812146215 1936048113 1477312761 1680369283) = (word 1957221759 1148768957 636028015 710033129 1458980479 2060375558 242765320 103677266) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8306168173544884890) 1957221759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24162853726467484629) 1148768957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (171927472695371311) 636028015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16977803481062027845) 710033129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2098734901318209780) 1458980479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21050298836452079484) 2060375558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1250940427557656230) 242765320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13048613610010575724) 103677266 2147483647).mpr (by norm_num)
theorem First11Slot1Cell13 : (word 870075018 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1957221759 1148768957 636028015 710033129 1458980479 2060375558 242765320 103677266) = (word 250857230 656107507 473912745 834955896 1665667924 405619598 1284463083 1476366852) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1046067117738391537) 250857230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13134380091629766075) 656107507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2281094071331008439) 473912745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12200247475132723605) 834955896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2165116316916121521) 1665667924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12350667028307148568) 405619598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1864855408561930673) 1284463083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9232160039630872762) 1476366852 2147483647).mpr (by norm_num)
theorem First11Slot1Cell12 : (word 269792098 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 250857230 656107507 473912745 834955896 1665667924 405619598 1284463083 1476366852) = (word 627905250 944420966 1792180320 1887587464 1130615582 102344574 1882456551 1734204875) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5340393885708920121) 627905250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18259056527199457803) 944420966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1420816328434056840) 1792180320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9883773597211548950) 1887587464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1519485356480632094) 1130615582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13290915287264396649) 102344574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2423613233721979677) 1882456551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8373176040754175820) 1734204875 2147483647).mpr (by norm_num)
theorem First11Slot1Cell11 : (word 545853461 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 627905250 944420966 1792180320 1887587464 1130615582 102344574 1882456551 1734204875) = (word 1615605068 897052402 1842431385 771182822 1469205338 21149440 1455092394 790300522) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5457960767489224165) 1615605068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28609666140036400992) 897052402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2252744662186626798) 1842431385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13067107507917811404) 771182822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1539069666120824123) 1469205338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19489587947614821639) 21149440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3633588750038122299) 1455092394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12852218244687365787) 790300522 2147483647).mpr (by norm_num)
theorem First11Slot1Cell10 : (word 1707843327 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1615605068 897052402 1842431385 771182822 1469205338 21149440 1455092394 790300522) = (word 185371857 810119006 627450923 1741876841 698082765 351979330 1019929066 2132367181) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4206553558487347319) 185371857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22788621299804965551) 810119006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6872832816542104089) 627450923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11103327569479797558) 1741876841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5230654111861300581) 698082765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16350956360661614307) 351979330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7071237480313698269) 1019929066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9557378129179448769) 2132367181 2147483647).mpr (by norm_num)
theorem First11Slot1Cell9 : (word 297225137 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 185371857 810119006 627450923 1741876841 698082765 351979330 1019929066 2132367181) = (word 1392599966 709217863 1119223090 764796462 1213973095 1711649403 1397166378 1656753043) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13298382722065230621) 1392599966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19759184520668535551) 709217863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2631642591535239376) 1119223090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10072970850316917487) 764796462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7409313966758684159) 1213973095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14401342586252820713) 1711649403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1260492712352454642) 1397166378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10262083707182222860) 1656753043 2147483647).mpr (by norm_num)
theorem First11Slot1Cell8 : (word 1491155993 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1392599966 709217863 1119223090 764796462 1213973095 1711649403 1397166378 1656753043) = (word 46390824 280538709 1472275134 550281038 1749679207 836932027 2123295650 1684979819) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5272382102084885162) 46390824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23008337948997098340) 280538709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1052065853036413467) 1472275134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13810121645374688860) 550281038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-599605963960454835) 1749679207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18396961544580909980) 836932027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2733076553892314712) 2123295650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11864316825978385875) 1684979819 2147483647).mpr (by norm_num)
theorem First11Slot1Cell7 : (word 1147303110 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 46390824 280538709 1472275134 550281038 1749679207 836932027 2123295650 1684979819) = (word 1506375813 1744983922 349713310 948126428 946873195 327074255 639883292 1209117311) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1518122150665625439) 1506375813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25792505691550748898) 1744983922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3059045936017727353) 349713310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12140027032294600274) 948126428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1127843882476917593) 946873195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17612824546252168340) 327074255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5657641686950207956) 639883292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10773591455781532107) 1209117311 2147483647).mpr (by norm_num)
theorem First11Slot1Cell6 : (word 1765387255 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1506375813 1744983922 349713310 948126428 946873195 327074255 639883292 1209117311) = (word 342310730 419654562 495183541 1906727435 260038303 2007137995 1859337011 1647612825) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6080983622009013231) 342310730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15415142738951683667) 419654562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (649604313982447448) 495183541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10261739004094599047) 1906727435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2478839956860234179) 260038303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13800951387000198772) 2007137995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (651320592867217906) 1859337011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8064089150999086817) 1647612825 2147483647).mpr (by norm_num)
theorem First11Slot1Cell5 : (word 2066736046 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 342310730 419654562 495183541 1906727435 260038303 2007137995 1859337011 1647612825) = (word 1167436882 136068678 1804901031 1636917467 1567668810 314007539 986678208 10213889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12135279263810583367) 1167436882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23353371668219989671) 136068678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4183266346908221487) 1804901031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13279377011634977479) 1636917467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5241070431780682272) 1567668810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17470124854896405490) 314007539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2152786298533840072) 986678208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12544380513263987396) 10213889 2147483647).mpr (by norm_num)
theorem First11Slot1Cell4 : (word 1492360517 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1167436882 136068678 1804901031 1636917467 1567668810 314007539 986678208 10213889) = (word 1172698264 1574069895 15657862 321586908 1264800545 146482994 766268969 1325797002) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3616429365426236902) 1172698264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19323994331948853655) 1574069895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6581847375160022243) 15657862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9811165449111109853) 321586908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5529673055446016623) 1264800545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11924803740047004555) 146482994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5575702891599664558) 766268969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9605985110757698920) 1325797002 2147483647).mpr (by norm_num)
theorem First11Slot1Cell3 : (word 651165340 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1172698264 1574069895 15657862 321586908 1264800545 146482994 766268969 1325797002) = (word 87075144 1653633711 1148436065 1667566071 1576931243 2116413132 973678639 579833068) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4679705559256795108) 87075144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13537846133359920131) 1653633711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1206178633660060730) 1148436065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8974118086970972225) 1667566071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1722836833893642850) 1576931243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12489551617877494974) 2116413132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1538014839628687229) 973678639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6247316376104055457) 579833068 2147483647).mpr (by norm_num)
theorem First11Slot1Cell2 : (word 1215196068 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 87075144 1653633711 1148436065 1667566071 1576931243 2116413132 973678639 579833068) = (word 330352042 214514038 893989530 526691432 830441868 689355289 232380515 1980610550) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6748545668358335813) 330352042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21505286590033099012) 214514038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1245168744144525477) 893989530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15055121346919373362) 526691432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3307464697786368822) 830441868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16110745991366114776) 689355289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (570555558785175007) 232380515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13006355787311612057) 1980610550 2147483647).mpr (by norm_num)
theorem First11Slot1Cell1 : (word 1713621767 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 330352042 214514038 893989530 526691432 830441868 689355289 232380515 1980610550) = (word 416205715 2060843926 1198842521 2120677325 1187432808 1694806847 173746406 1882974217) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9374987512947927417) 416205715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13209127947177655248) 2060843926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1241221385428645082) 1198842521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7238885525371459516) 2120677325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5375033292444225020) 1187432808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10103512196170837406) 1694806847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (507412102768871337) 173746406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7605013999987918887) 1882974217 2147483647).mpr (by norm_num)
theorem First11Slot1Cell0 : (word 1999389388 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 416205715 2060843926 1198842521 2120677325 1187432808 1694806847 173746406 1882974217) = (word 256339390 2027285704 2108099227 1624273405 526569294 1121732022 1318347682 1134681216) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-16570917021899366342) 256339390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21709302694419107125) 2027285704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4472164648018792776) 2108099227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15232750298964770457) 1624273405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10542981775129103502) 526569294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17392217707371373052) 1121732022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2454014041967741651) 1318347682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14525606050452158721) 1134681216 2147483647).mpr (by norm_num)
def First11Slot1Tail29 : List WideExact := []
theorem First11Slot1Horner29 : horner PinnedGamma First11Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First11Slot1Tail28 : List WideExact := (word 1894133480 55139246 1040742727 136123578 0 0 0 0) :: First11Slot1Tail29
theorem First11Slot1Horner28 : horner PinnedGamma First11Slot1Tail28 = (word 1894133480 55139246 1040742727 136123578 0 0 0 0) := by
  rw [First11Slot1Tail28]
  exact horner_step _ _ _ _ _ First11Slot1Horner29 First11Slot1Cell28
def First11Slot1Tail27 : List WideExact := (word 1101362855 1349754458 1859875488 978115330 0 0 0 0) :: First11Slot1Tail28
theorem First11Slot1Horner27 : horner PinnedGamma First11Slot1Tail27 = (word 562097916 2072552882 460648092 83726791 797020074 1944162510 2133245143 1470388078) := by
  rw [First11Slot1Tail27]
  exact horner_step _ _ _ _ _ First11Slot1Horner28 First11Slot1Cell27
def First11Slot1Tail26 : List WideExact := (word 268093878 475270519 564270804 1432810087 0 0 0 0) :: First11Slot1Tail27
theorem First11Slot1Horner26 : horner PinnedGamma First11Slot1Tail26 = (word 727883496 804525283 943419522 630135262 1171270678 1711457571 1675777898 1955350113) := by
  rw [First11Slot1Tail26]
  exact horner_step _ _ _ _ _ First11Slot1Horner27 First11Slot1Cell26
def First11Slot1Tail25 : List WideExact := (word 1719134069 0 0 0 0 0 0 0) :: First11Slot1Tail26
theorem First11Slot1Horner25 : horner PinnedGamma First11Slot1Tail25 = (word 1193423086 952973728 734309253 1711988331 2059970640 454222597 1579712602 373230290) := by
  rw [First11Slot1Tail25]
  exact horner_step _ _ _ _ _ First11Slot1Horner26 First11Slot1Cell25
def First11Slot1Tail24 : List WideExact := (word 1302578103 0 0 0 0 0 0 0) :: First11Slot1Tail25
theorem First11Slot1Horner24 : horner PinnedGamma First11Slot1Tail24 = (word 2118222502 966688293 2005726671 1891074895 614160824 599657140 665290737 878879490) := by
  rw [First11Slot1Tail24]
  exact horner_step _ _ _ _ _ First11Slot1Horner25 First11Slot1Cell24
def First11Slot1Tail23 : List WideExact := (word 597038449 0 0 0 0 0 0 0) :: First11Slot1Tail24
theorem First11Slot1Horner23 : horner PinnedGamma First11Slot1Tail23 = (word 1544947358 1903520983 2102587715 969913300 1412302414 1922610492 447717178 394790242) := by
  rw [First11Slot1Tail23]
  exact horner_step _ _ _ _ _ First11Slot1Horner24 First11Slot1Cell23
def First11Slot1Tail22 : List WideExact := (word 2030436332 0 0 0 0 0 0 0) :: First11Slot1Tail23
theorem First11Slot1Horner22 : horner PinnedGamma First11Slot1Tail22 = (word 62806959 806924406 1261647901 1001754073 38607386 782912724 277686644 1621340017) := by
  rw [First11Slot1Tail22]
  exact horner_step _ _ _ _ _ First11Slot1Horner23 First11Slot1Cell22
def First11Slot1Tail21 : List WideExact := (word 2056554728 0 0 0 0 0 0 0) :: First11Slot1Tail22
theorem First11Slot1Horner21 : horner PinnedGamma First11Slot1Tail21 = (word 990067284 351623728 1477439013 786873974 570549725 1489115477 470146748 914441163) := by
  rw [First11Slot1Tail21]
  exact horner_step _ _ _ _ _ First11Slot1Horner22 First11Slot1Cell21
def First11Slot1Tail20 : List WideExact := (word 723821769 0 0 0 0 0 0 0) :: First11Slot1Tail21
theorem First11Slot1Horner20 : horner PinnedGamma First11Slot1Tail20 = (word 618897044 297717603 939542912 1138688943 1557155705 838221517 820244871 1865507755) := by
  rw [First11Slot1Tail20]
  exact horner_step _ _ _ _ _ First11Slot1Horner21 First11Slot1Cell20
def First11Slot1Tail19 : List WideExact := (word 219639584 0 0 0 0 0 0 0) :: First11Slot1Tail20
theorem First11Slot1Horner19 : horner PinnedGamma First11Slot1Tail19 = (word 1811702374 1000332814 1462988296 1231673532 1135797939 897865605 392779891 403717250) := by
  rw [First11Slot1Tail19]
  exact horner_step _ _ _ _ _ First11Slot1Horner20 First11Slot1Cell19
def First11Slot1Tail18 : List WideExact := (word 1454813972 0 0 0 0 0 0 0) :: First11Slot1Tail19
theorem First11Slot1Horner18 : horner PinnedGamma First11Slot1Tail18 = (word 589395130 1933566560 1911328071 1966875376 794198638 46471050 668426934 1132784184) := by
  rw [First11Slot1Tail18]
  exact horner_step _ _ _ _ _ First11Slot1Horner19 First11Slot1Cell18
def First11Slot1Tail17 : List WideExact := (word 447580154 0 0 0 0 0 0 0) :: First11Slot1Tail18
theorem First11Slot1Horner17 : horner PinnedGamma First11Slot1Tail17 = (word 170261285 545786670 295233280 545589853 1250830485 1403103294 1816456805 63598698) := by
  rw [First11Slot1Tail17]
  exact horner_step _ _ _ _ _ First11Slot1Horner18 First11Slot1Cell17
def First11Slot1Tail16 : List WideExact := (word 1675221239 0 0 0 0 0 0 0) :: First11Slot1Tail17
theorem First11Slot1Horner16 : horner PinnedGamma First11Slot1Tail16 = (word 1190095508 1222273980 1864035422 209999361 1702346644 1834695866 79476843 465539486) := by
  rw [First11Slot1Tail16]
  exact horner_step _ _ _ _ _ First11Slot1Horner17 First11Slot1Cell16
def First11Slot1Tail15 : List WideExact := (word 1285545782 0 0 0 0 0 0 0) :: First11Slot1Tail16
theorem First11Slot1Horner15 : horner PinnedGamma First11Slot1Tail15 = (word 1696403881 1722813471 299664108 1042748336 1812146215 1936048113 1477312761 1680369283) := by
  rw [First11Slot1Tail15]
  exact horner_step _ _ _ _ _ First11Slot1Horner16 First11Slot1Cell15
def First11Slot1Tail14 : List WideExact := (word 592660747 0 0 0 0 0 0 0) :: First11Slot1Tail15
theorem First11Slot1Horner14 : horner PinnedGamma First11Slot1Tail14 = (word 1957221759 1148768957 636028015 710033129 1458980479 2060375558 242765320 103677266) := by
  rw [First11Slot1Tail14]
  exact horner_step _ _ _ _ _ First11Slot1Horner15 First11Slot1Cell14
def First11Slot1Tail13 : List WideExact := (word 870075018 0 0 0 0 0 0 0) :: First11Slot1Tail14
theorem First11Slot1Horner13 : horner PinnedGamma First11Slot1Tail13 = (word 250857230 656107507 473912745 834955896 1665667924 405619598 1284463083 1476366852) := by
  rw [First11Slot1Tail13]
  exact horner_step _ _ _ _ _ First11Slot1Horner14 First11Slot1Cell13
def First11Slot1Tail12 : List WideExact := (word 269792098 0 0 0 0 0 0 0) :: First11Slot1Tail13
theorem First11Slot1Horner12 : horner PinnedGamma First11Slot1Tail12 = (word 627905250 944420966 1792180320 1887587464 1130615582 102344574 1882456551 1734204875) := by
  rw [First11Slot1Tail12]
  exact horner_step _ _ _ _ _ First11Slot1Horner13 First11Slot1Cell12
def First11Slot1Tail11 : List WideExact := (word 545853461 0 0 0 0 0 0 0) :: First11Slot1Tail12
theorem First11Slot1Horner11 : horner PinnedGamma First11Slot1Tail11 = (word 1615605068 897052402 1842431385 771182822 1469205338 21149440 1455092394 790300522) := by
  rw [First11Slot1Tail11]
  exact horner_step _ _ _ _ _ First11Slot1Horner12 First11Slot1Cell11
def First11Slot1Tail10 : List WideExact := (word 1707843327 0 0 0 0 0 0 0) :: First11Slot1Tail11
theorem First11Slot1Horner10 : horner PinnedGamma First11Slot1Tail10 = (word 185371857 810119006 627450923 1741876841 698082765 351979330 1019929066 2132367181) := by
  rw [First11Slot1Tail10]
  exact horner_step _ _ _ _ _ First11Slot1Horner11 First11Slot1Cell10
def First11Slot1Tail9 : List WideExact := (word 297225137 0 0 0 0 0 0 0) :: First11Slot1Tail10
theorem First11Slot1Horner9 : horner PinnedGamma First11Slot1Tail9 = (word 1392599966 709217863 1119223090 764796462 1213973095 1711649403 1397166378 1656753043) := by
  rw [First11Slot1Tail9]
  exact horner_step _ _ _ _ _ First11Slot1Horner10 First11Slot1Cell9
def First11Slot1Tail8 : List WideExact := (word 1491155993 0 0 0 0 0 0 0) :: First11Slot1Tail9
theorem First11Slot1Horner8 : horner PinnedGamma First11Slot1Tail8 = (word 46390824 280538709 1472275134 550281038 1749679207 836932027 2123295650 1684979819) := by
  rw [First11Slot1Tail8]
  exact horner_step _ _ _ _ _ First11Slot1Horner9 First11Slot1Cell8
def First11Slot1Tail7 : List WideExact := (word 1147303110 0 0 0 0 0 0 0) :: First11Slot1Tail8
theorem First11Slot1Horner7 : horner PinnedGamma First11Slot1Tail7 = (word 1506375813 1744983922 349713310 948126428 946873195 327074255 639883292 1209117311) := by
  rw [First11Slot1Tail7]
  exact horner_step _ _ _ _ _ First11Slot1Horner8 First11Slot1Cell7
def First11Slot1Tail6 : List WideExact := (word 1765387255 0 0 0 0 0 0 0) :: First11Slot1Tail7
theorem First11Slot1Horner6 : horner PinnedGamma First11Slot1Tail6 = (word 342310730 419654562 495183541 1906727435 260038303 2007137995 1859337011 1647612825) := by
  rw [First11Slot1Tail6]
  exact horner_step _ _ _ _ _ First11Slot1Horner7 First11Slot1Cell6
def First11Slot1Tail5 : List WideExact := (word 2066736046 0 0 0 0 0 0 0) :: First11Slot1Tail6
theorem First11Slot1Horner5 : horner PinnedGamma First11Slot1Tail5 = (word 1167436882 136068678 1804901031 1636917467 1567668810 314007539 986678208 10213889) := by
  rw [First11Slot1Tail5]
  exact horner_step _ _ _ _ _ First11Slot1Horner6 First11Slot1Cell5
def First11Slot1Tail4 : List WideExact := (word 1492360517 0 0 0 0 0 0 0) :: First11Slot1Tail5
theorem First11Slot1Horner4 : horner PinnedGamma First11Slot1Tail4 = (word 1172698264 1574069895 15657862 321586908 1264800545 146482994 766268969 1325797002) := by
  rw [First11Slot1Tail4]
  exact horner_step _ _ _ _ _ First11Slot1Horner5 First11Slot1Cell4
def First11Slot1Tail3 : List WideExact := (word 651165340 0 0 0 0 0 0 0) :: First11Slot1Tail4
theorem First11Slot1Horner3 : horner PinnedGamma First11Slot1Tail3 = (word 87075144 1653633711 1148436065 1667566071 1576931243 2116413132 973678639 579833068) := by
  rw [First11Slot1Tail3]
  exact horner_step _ _ _ _ _ First11Slot1Horner4 First11Slot1Cell3
def First11Slot1Tail2 : List WideExact := (word 1215196068 0 0 0 0 0 0 0) :: First11Slot1Tail3
theorem First11Slot1Horner2 : horner PinnedGamma First11Slot1Tail2 = (word 330352042 214514038 893989530 526691432 830441868 689355289 232380515 1980610550) := by
  rw [First11Slot1Tail2]
  exact horner_step _ _ _ _ _ First11Slot1Horner3 First11Slot1Cell2
def First11Slot1Tail1 : List WideExact := (word 1713621767 0 0 0 0 0 0 0) :: First11Slot1Tail2
theorem First11Slot1Horner1 : horner PinnedGamma First11Slot1Tail1 = (word 416205715 2060843926 1198842521 2120677325 1187432808 1694806847 173746406 1882974217) := by
  rw [First11Slot1Tail1]
  exact horner_step _ _ _ _ _ First11Slot1Horner2 First11Slot1Cell1
def First11Slot1Tail0 : List WideExact := (word 1999389388 0 0 0 0 0 0 0) :: First11Slot1Tail1
theorem First11Slot1Horner0 : horner PinnedGamma First11Slot1Tail0 = (word 256339390 2027285704 2108099227 1624273405 526569294 1121732022 1318347682 1134681216) := by
  rw [First11Slot1Tail0]
  exact horner_step _ _ _ _ _ First11Slot1Horner1 First11Slot1Cell0
theorem First11Slot1Spine : List.ofFn First11Slot1 = First11Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First11Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨126201,by omega⟩ : Fin 262144) 1) = (word 256339390 2027285704 2108099227 1624273405 526569294 1121732022 1318347682 1134681216) := by
  rw [first_batched_horner,First11Word1,First11Slot1Spine,First11Slot1Horner0]
#print axioms First11Slot1Actual
end AspisRefine.PinnedArithmetic
