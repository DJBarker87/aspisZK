import AspisPinnedFirst12Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First12Slot1Cell28 : (word 1900684609 1821233152 1185012972 1157560056 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1900684609 1821233152 1185012972 1157560056 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First12Slot1Cell27 : (word 1090938978 1460864010 386347362 63844313 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1900684609 1821233152 1185012972 1157560056 0 0 0 0) = (word 899558629 974709829 180788582 1527126620 982876289 518617653 1493684766 1467065259) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-148059023647034703) 899558629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10995798011625802802) 974709829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2095691841320768549) 180788582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7339904151965201019) 1527126620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (363939732586728957) 982876289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9802499191003842571) 518617653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1191359751300494171) 1493684766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6408730170694360933) 1467065259 2147483647).mpr (by norm_num)
theorem First12Slot1Cell26 : (word 1961043165 597277152 1901199902 1995440982 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 899558629 974709829 180788582 1527126620 982876289 518617653 1493684766 1467065259) = (word 1397160980 753786656 1472809208 1356274138 619753046 1050253781 1902958686 1555393832) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8106141329496173243) 1397160980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19936295747713366118) 753786656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-155419785266881558) 1472809208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11201510072610952632) 1356274138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2625267318677154874) 619753046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15450574070126652239) 1050253781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (147222862889403275) 1902958686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9588119709196598528) 1555393832 2147483647).mpr (by norm_num)
theorem First12Slot1Cell25 : (word 709093126 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1397160980 753786656 1472809208 1356274138 619753046 1050253781 1902958686 1555393832) = (word 729420843 1994887207 1542178540 1373705477 2050311460 2121032553 495822700 183297227) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4231238628691749273) 729420843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26419138563842001673) 1994887207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1489612098539582029) 1542178540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13447853232397244027) 1373705477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27935422813226728) 2050311460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19759754459945296747) 2121032553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2933933502382394744) 495822700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12330182525173476717) 183297227 2147483647).mpr (by norm_num)
theorem First12Slot1Cell24 : (word 1708093572 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 729420843 1994887207 1542178540 1373705477 2050311460 2121032553 495822700 183297227) = (word 1990037621 1343379972 213438977 17253277 1769627039 1723761650 1341018286 1634029587) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2896250090366654288) 1990037621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20497272127483312435) 1343379972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1419962306968641949) 213438977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15701525909263169114) 17253277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-751579264912545704) 1769627039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15976021769707457952) 1723761650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2604312890322554657) 1341018286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13038739438782349105) 1634029587 2147483647).mpr (by norm_num)
theorem First12Slot1Cell23 : (word 1240548126 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1990037621 1343379972 213438977 17253277 1769627039 1723761650 1341018286 1634029587) = (word 1341422721 942078853 1761273838 103752136 190720730 1895409844 589255152 2078778745) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4026435000303483108) 1341422721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20059241729313046363) 942078853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1943719963563389418) 1761273838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14362383350785393317) 103752136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (642950232518540081) 190720730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18641536405201851265) 1895409844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3035444393044553920) 589255152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10098787015271871206) 2078778745 2147483647).mpr (by norm_num)
theorem First12Slot1Cell22 : (word 1326774635 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1341422721 942078853 1761273838 103752136 190720730 1895409844 589255152 2078778745) = (word 575551401 255694275 2016663545 589798823 1272038991 1373503335 1758010102 613335955) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7300191308156685747) 575551401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19358716944326697154) 255694275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1679314933431396340) 2016663545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11672064337080523852) 589798823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4286630795570045361) 1272038991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16746320620925500322) 1373503335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1614056708072311530) 1758010102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10913585145334535125) 613335955 2147483647).mpr (by norm_num)
theorem First12Slot1Cell21 : (word 1083577124 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 575551401 255694275 2016663545 589798823 1272038991 1373503335 1758010102 613335955) = (word 553115321 2136189058 138229896 435077944 246706378 836589093 2062459712 1300243998) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3640544970507304447) 553115321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23346123513479526709) 2136189058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4230318215920812165) 138229896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11780611947290196713) 435077944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4467508989578764614) 246706378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15844634067847245993) 836589093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6252181183961380845) 2062459712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10573549630417964896) 1300243998 2147483647).mpr (by norm_num)
theorem First12Slot1Cell20 : (word 253912574 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 553115321 2136189058 138229896 435077944 246706378 836589093 2062459712 1300243998) = (word 1784986686 727272724 1066951519 757022828 1594206901 44196681 873807984 551601678) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4852595166716592272) 1784986686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20149495525421778487) 727272724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2063741896200542204) 1066951519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11506952789305421625) 757022828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2775164781524654581) 1594206901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17502137694000134212) 44196681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (418999123685152121) 873807984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8082378988951700560) 551601678 2147483647).mpr (by norm_num)
theorem First12Slot1Cell19 : (word 341594017 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1784986686 727272724 1066951519 757022828 1594206901 44196681 873807984 551601678) = (word 239158409 249283995 1634307637 1571646731 306919314 2081999327 1761415764 1973854097) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2647296979881105249) 239158409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16592825568967305141) 249283995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6268797619572249027) 1634307637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9346721967954262226) 1571646731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4687266334175801286) 306919314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12546853484489214036) 2081999327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5289707306171986122) 1761415764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7593564830601255322) 1973854097 2147483647).mpr (by norm_num)
theorem First12Slot1Cell18 : (word 1506996411 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 239158409 249283995 1634307637 1571646731 306919314 2081999327 1761415764 1973854097) = (word 779422804 512356811 1484009148 1231955789 251775480 1541916929 71547601 1785856383) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10284853211862183079) 779422804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26660325433608826960) 512356811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2987207252515122924) 1484009148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13817886699963296206) 1231955789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4851055884183888583) 251775480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19055768938597082935) 1541916929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (299679738840113292) 71547601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13996090322383916416) 1785856383 2147483647).mpr (by norm_num)
theorem First12Slot1Cell17 : (word 399875305 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 779422804 512356811 1484009148 1231955789 251775480 1541916929 71547601 1785856383) = (word 1644649684 1474678068 538184654 1184671606 1669270555 174084210 1106488525 1151754680) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11436791017232750973) 1644649684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16311927356181091886) 1474678068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2929005994893647187) 538184654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10004309703983612445) 1184671606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6710469057528738759) 1669270555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12752518964264581010) 174084210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-972245092331953069) 1106488525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10853523369750918582) 1151754680 2147483647).mpr (by norm_num)
theorem First12Slot1Cell16 : (word 919939271 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1644649684 1474678068 538184654 1184671606 1669270555 174084210 1106488525 1151754680) = (word 1553333563 180439450 355792068 988695860 461567578 1833189146 1104548189 648137813) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3570577339841480811) 1553333563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19664514653476913614) 180439450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3465315591819520108) 355792068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11950281888456667410) 988695860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (463220196726248889) 461567578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15900250667633224605) 1833189146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2909620313762560216) 1104548189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9438544236017936480) 648137813 2147483647).mpr (by norm_num)
theorem First12Slot1Cell15 : (word 1790595889 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1553333563 180439450 355792068 988695860 461567578 1833189146 1104548189 648137813) = (word 1590098007 1467933791 328600625 423687859 874363034 634954024 1203861891 971721620) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3665371968824999650) 1590098007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15119488435705378588) 1467933791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (169411094000062261) 328600625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10321834393295121230) 423687859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1078806093325162432) 874363034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12665229767429112424) 634954024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (291518224077036788) 1203861891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8685429153779522554) 971721620 2147483647).mpr (by norm_num)
theorem First12Slot1Cell14 : (word 1190762682 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1590098007 1467933791 328600625 423687859 874363034 634954024 1203861891 971721620) = (word 408514149 837064790 1900280890 1955177151 1313770755 82244053 884625453 536863525) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1874781888034206007) 408514149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16296377737840680423) 837064790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1789550933715744267) 1900280890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10339492476398542717) 1955177151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (752162670583356694) 1313770755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14555801896417083497) 82244053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2195138964301343145) 884625453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7386423779254874254) 536863525 2147483647).mpr (by norm_num)
theorem First12Slot1Cell13 : (word 2066218023 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 408514149 837064790 1900280890 1955177151 1313770755 82244053 884625453 536863525) = (word 1884389913 668761317 1490779276 59003736 33502650 371259481 391530388 814805618) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1772669859482233397) 1884389913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20885652082036244750) 668761317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3434111347746056293) 1490779276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10283401354841447741) 59003736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (238208485410644740) 33502650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13008980843942550024) 371259481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3606498648642064576) 391530388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10605404508998927364) 814805618 2147483647).mpr (by norm_num)
theorem First12Slot1Cell12 : (word 1242919195 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1884389913 668761317 1490779276 59003736 33502650 371259481 391530388 814805618) = (word 294091851 1850820701 306103698 721863975 673882019 1724416515 1839519386 1711994287) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1560925835172802749) 294091851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12374349314055224852) 1850820701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3043643408016237174) 306103698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6455834379785031378) 721863975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2058881300634625118) 673882019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10629966796502732043) 1724416515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3596297346852559830) 1839519386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5885772101363566745) 1711994287 2147483647).mpr (by norm_num)
theorem First12Slot1Cell11 : (word 795859493 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 294091851 1850820701 306103698 721863975 673882019 1724416515 1839519386 1711994287) = (word 2006454812 342652433 788244328 2065292913 1692174775 699231191 1798761545 19233653) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9274366379098478518) 2006454812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22280559765475266542) 342652433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3648838834478500202) 788244328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13881788776827442111) 2065292913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5286601676292613593) 1692174775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18871388180108813490) 699231191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-517290379543675390) 1798761545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10830546384517190231) 19233653 2147483647).mpr (by norm_num)
theorem First12Slot1Cell10 : (word 2010247659 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2006454812 342652433 788244328 2065292913 1692174775 699231191 1798761545 19233653) = (word 1893388066 767283751 1236140991 1293607311 284191969 36625759 1709743339 122615422) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2220670179345956764) 1893388066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22633268718523172395) 767283751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6456726698409342540) 1236140991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12952964932228777880) 1293607311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6932253175462743502) 284191969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15907708816413150102) 36625759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4309346848357538986) 1709743339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10882149982866285306) 122615422 2147483647).mpr (by norm_num)
theorem First12Slot1Cell9 : (word 1805323248 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1893388066 767283751 1236140991 1293607311 284191969 36625759 1709743339 122615422) = (word 1342288388 259059371 1985787029 439067431 2122388686 822042307 1323267221 155152021) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4332265474223184134) 1342288388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19685328653472776813) 259059371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5053779592533733646) 1985787029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9268619474786460297) 439067431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5804557581664204818) 2122388686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14363848096412211013) 822042307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4242505012856399083) 1323267221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7951800839525006620) 155152021 2147483647).mpr (by norm_num)
theorem First12Slot1Cell8 : (word 168274615 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1342288388 259059371 1985787029 439067431 2122388686 822042307 1323267221 155152021) = (word 1133149752 2109902738 703720302 1815671270 155896943 19456792 586895218 1826433242) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (8170486302937166389) 1133149752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20964019834840169887) 2109902738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8483202529733977066) 703720302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11275823484829263477) 1815671270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8457109741734161260) 155896943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14222423367455636911) 19456792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8673894795388359864) 586895218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9430390331982886083) 1826433242 2147483647).mpr (by norm_num)
theorem First12Slot1Cell7 : (word 340377044 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1133149752 2109902738 703720302 1815671270 155896943 19456792 586895218 1826433242) = (word 894022711 1455196284 841254773 1766582669 1813495169 1421442684 1344605543 643986031) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12704279518342870515) 894022711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18571189680914058043) 1455196284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2754153703491110947) 841254773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10694361722220177125) 1766582669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7965013503424950099) 1813495169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15593567030797306184) 1421442684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2033093329287967583) 1344605543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10073665754429439786) 643986031 2147483647).mpr (by norm_num)
theorem First12Slot1Cell6 : (word 1647652634 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 894022711 1455196284 841254773 1766582669 1813495169 1421442684 1344605543 643986031) = (word 1557407001 776333331 1721340280 593989683 1057862580 857692924 1718472860 1930907479) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4550169464458507483) 1557407001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22857996476247052974) 776333331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1589522778963006561) 1721340280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14954254020759728790) 593989683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-236602946087887371) 1057862580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17242864338332118900) 857692924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1945383191752673587) 1718472860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12432288216772941518) 1930907479 2147483647).mpr (by norm_num)
theorem First12Slot1Cell5 : (word 1522033319 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1557407001 776333331 1721340280 593989683 1057862580 857692924 1718472860 1930907479) = (word 1631202085 1630177828 606286920 1020052852 1383482718 1130267881 1053546667 741008264) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2451648433798894164) 1631202085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26165925622743463086) 1630177828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3129397502697504610) 606286920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13159002334183845795) 1020052852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (848309020370054208) 1383482718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20050224415602711333) 1130267881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5056691684653523987) 1053546667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11688688143434630054) 741008264 2147483647).mpr (by norm_num)
theorem First12Slot1Cell4 : (word 1615857347 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1631202085 1630177828 606286920 1020052852 1383482718 1130267881 1053546667 741008264) = (word 513476685 612962677 1133543625 304354278 451592381 1888074763 1151438340 1575955835) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2850275439078312672) 513476685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18897583305807735208) 612962677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2075451445975812249) 1133543625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13036869193944501496) 304354278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (613098245138574727) 451592381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16062848721313092715) 1888074763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2163697055197007872) 1151438340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10008838468213545564) 1575955835 2147483647).mpr (by norm_num)
theorem First12Slot1Cell3 : (word 2069489814 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 513476685 612962677 1133543625 304354278 451592381 1888074763 1151438340 1575955835) = (word 1747685384 920093569 548865519 813849210 49439486 958670675 620802991 1923061270) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6038612765373465428) 1747685384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18539205688153245899) 920093569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1841050687940560479) 548865519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10914910314743939140) 813849210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2992020643123431209) 49439486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14931707345501421024) 958670675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1200574005756435530) 620802991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9746534314721037169) 1923061270 2147483647).mpr (by norm_num)
theorem First12Slot1Cell2 : (word 1159371059 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1747685384 920093569 548865519 813849210 49439486 958670675 620802991 1923061270) = (word 1847814639 976660737 782829888 1643746267 650307779 2146781805 71767128 114877793) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9779825613910752997) 1847814639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15744424889663605492) 976660737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1819952217073085683) 782829888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9700040990688977939) 1643746267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4579358997251017150) 650307779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14400358315475638076) 2146781805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-871267369300406667) 71767128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8791338695590849905) 114877793 2147483647).mpr (by norm_num)
theorem First12Slot1Cell1 : (word 193973120 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1847814639 976660737 782829888 1643746267 650307779 2146781805 71767128 114877793) = (word 1653992486 1940309950 1565680641 356844287 2133942125 291642071 1294099677 249282257) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5389689775526643521) 1653992486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13433092817648806462) 1940309950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-324015236639053750) 1565680641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11881746141231718569) 356844287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-800358524513664229) 2133942125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11868720031497307868) 291642071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-944350102056048718) 1294099677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10471852693700002233) 249282257 2147483647).mpr (by norm_num)
theorem First12Slot1Cell0 : (word 23705927 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1653992486 1940309950 1565680641 356844287 2133942125 291642071 1294099677 249282257) = (word 1298805772 85647717 1920014712 1957827318 922784666 1109049532 764807576 1149146094) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6764280508154845562) 1298805772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21474338971139081815) 85647717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7616866840593564005) 1920014712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12821323979173467775) 1957827318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6258562037489258898) 922784666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16785732707282121420) 1109049532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7793721302556365088) 764807576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9220766229807044572) 1149146094 2147483647).mpr (by norm_num)
def First12Slot1Tail29 : List WideExact := []
theorem First12Slot1Horner29 : horner PinnedGamma First12Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First12Slot1Tail28 : List WideExact := (word 1900684609 1821233152 1185012972 1157560056 0 0 0 0) :: First12Slot1Tail29
theorem First12Slot1Horner28 : horner PinnedGamma First12Slot1Tail28 = (word 1900684609 1821233152 1185012972 1157560056 0 0 0 0) := by
  rw [First12Slot1Tail28]
  exact horner_step _ _ _ _ _ First12Slot1Horner29 First12Slot1Cell28
def First12Slot1Tail27 : List WideExact := (word 1090938978 1460864010 386347362 63844313 0 0 0 0) :: First12Slot1Tail28
theorem First12Slot1Horner27 : horner PinnedGamma First12Slot1Tail27 = (word 899558629 974709829 180788582 1527126620 982876289 518617653 1493684766 1467065259) := by
  rw [First12Slot1Tail27]
  exact horner_step _ _ _ _ _ First12Slot1Horner28 First12Slot1Cell27
def First12Slot1Tail26 : List WideExact := (word 1961043165 597277152 1901199902 1995440982 0 0 0 0) :: First12Slot1Tail27
theorem First12Slot1Horner26 : horner PinnedGamma First12Slot1Tail26 = (word 1397160980 753786656 1472809208 1356274138 619753046 1050253781 1902958686 1555393832) := by
  rw [First12Slot1Tail26]
  exact horner_step _ _ _ _ _ First12Slot1Horner27 First12Slot1Cell26
def First12Slot1Tail25 : List WideExact := (word 709093126 0 0 0 0 0 0 0) :: First12Slot1Tail26
theorem First12Slot1Horner25 : horner PinnedGamma First12Slot1Tail25 = (word 729420843 1994887207 1542178540 1373705477 2050311460 2121032553 495822700 183297227) := by
  rw [First12Slot1Tail25]
  exact horner_step _ _ _ _ _ First12Slot1Horner26 First12Slot1Cell25
def First12Slot1Tail24 : List WideExact := (word 1708093572 0 0 0 0 0 0 0) :: First12Slot1Tail25
theorem First12Slot1Horner24 : horner PinnedGamma First12Slot1Tail24 = (word 1990037621 1343379972 213438977 17253277 1769627039 1723761650 1341018286 1634029587) := by
  rw [First12Slot1Tail24]
  exact horner_step _ _ _ _ _ First12Slot1Horner25 First12Slot1Cell24
def First12Slot1Tail23 : List WideExact := (word 1240548126 0 0 0 0 0 0 0) :: First12Slot1Tail24
theorem First12Slot1Horner23 : horner PinnedGamma First12Slot1Tail23 = (word 1341422721 942078853 1761273838 103752136 190720730 1895409844 589255152 2078778745) := by
  rw [First12Slot1Tail23]
  exact horner_step _ _ _ _ _ First12Slot1Horner24 First12Slot1Cell23
def First12Slot1Tail22 : List WideExact := (word 1326774635 0 0 0 0 0 0 0) :: First12Slot1Tail23
theorem First12Slot1Horner22 : horner PinnedGamma First12Slot1Tail22 = (word 575551401 255694275 2016663545 589798823 1272038991 1373503335 1758010102 613335955) := by
  rw [First12Slot1Tail22]
  exact horner_step _ _ _ _ _ First12Slot1Horner23 First12Slot1Cell22
def First12Slot1Tail21 : List WideExact := (word 1083577124 0 0 0 0 0 0 0) :: First12Slot1Tail22
theorem First12Slot1Horner21 : horner PinnedGamma First12Slot1Tail21 = (word 553115321 2136189058 138229896 435077944 246706378 836589093 2062459712 1300243998) := by
  rw [First12Slot1Tail21]
  exact horner_step _ _ _ _ _ First12Slot1Horner22 First12Slot1Cell21
def First12Slot1Tail20 : List WideExact := (word 253912574 0 0 0 0 0 0 0) :: First12Slot1Tail21
theorem First12Slot1Horner20 : horner PinnedGamma First12Slot1Tail20 = (word 1784986686 727272724 1066951519 757022828 1594206901 44196681 873807984 551601678) := by
  rw [First12Slot1Tail20]
  exact horner_step _ _ _ _ _ First12Slot1Horner21 First12Slot1Cell20
def First12Slot1Tail19 : List WideExact := (word 341594017 0 0 0 0 0 0 0) :: First12Slot1Tail20
theorem First12Slot1Horner19 : horner PinnedGamma First12Slot1Tail19 = (word 239158409 249283995 1634307637 1571646731 306919314 2081999327 1761415764 1973854097) := by
  rw [First12Slot1Tail19]
  exact horner_step _ _ _ _ _ First12Slot1Horner20 First12Slot1Cell19
def First12Slot1Tail18 : List WideExact := (word 1506996411 0 0 0 0 0 0 0) :: First12Slot1Tail19
theorem First12Slot1Horner18 : horner PinnedGamma First12Slot1Tail18 = (word 779422804 512356811 1484009148 1231955789 251775480 1541916929 71547601 1785856383) := by
  rw [First12Slot1Tail18]
  exact horner_step _ _ _ _ _ First12Slot1Horner19 First12Slot1Cell18
def First12Slot1Tail17 : List WideExact := (word 399875305 0 0 0 0 0 0 0) :: First12Slot1Tail18
theorem First12Slot1Horner17 : horner PinnedGamma First12Slot1Tail17 = (word 1644649684 1474678068 538184654 1184671606 1669270555 174084210 1106488525 1151754680) := by
  rw [First12Slot1Tail17]
  exact horner_step _ _ _ _ _ First12Slot1Horner18 First12Slot1Cell17
def First12Slot1Tail16 : List WideExact := (word 919939271 0 0 0 0 0 0 0) :: First12Slot1Tail17
theorem First12Slot1Horner16 : horner PinnedGamma First12Slot1Tail16 = (word 1553333563 180439450 355792068 988695860 461567578 1833189146 1104548189 648137813) := by
  rw [First12Slot1Tail16]
  exact horner_step _ _ _ _ _ First12Slot1Horner17 First12Slot1Cell16
def First12Slot1Tail15 : List WideExact := (word 1790595889 0 0 0 0 0 0 0) :: First12Slot1Tail16
theorem First12Slot1Horner15 : horner PinnedGamma First12Slot1Tail15 = (word 1590098007 1467933791 328600625 423687859 874363034 634954024 1203861891 971721620) := by
  rw [First12Slot1Tail15]
  exact horner_step _ _ _ _ _ First12Slot1Horner16 First12Slot1Cell15
def First12Slot1Tail14 : List WideExact := (word 1190762682 0 0 0 0 0 0 0) :: First12Slot1Tail15
theorem First12Slot1Horner14 : horner PinnedGamma First12Slot1Tail14 = (word 408514149 837064790 1900280890 1955177151 1313770755 82244053 884625453 536863525) := by
  rw [First12Slot1Tail14]
  exact horner_step _ _ _ _ _ First12Slot1Horner15 First12Slot1Cell14
def First12Slot1Tail13 : List WideExact := (word 2066218023 0 0 0 0 0 0 0) :: First12Slot1Tail14
theorem First12Slot1Horner13 : horner PinnedGamma First12Slot1Tail13 = (word 1884389913 668761317 1490779276 59003736 33502650 371259481 391530388 814805618) := by
  rw [First12Slot1Tail13]
  exact horner_step _ _ _ _ _ First12Slot1Horner14 First12Slot1Cell13
def First12Slot1Tail12 : List WideExact := (word 1242919195 0 0 0 0 0 0 0) :: First12Slot1Tail13
theorem First12Slot1Horner12 : horner PinnedGamma First12Slot1Tail12 = (word 294091851 1850820701 306103698 721863975 673882019 1724416515 1839519386 1711994287) := by
  rw [First12Slot1Tail12]
  exact horner_step _ _ _ _ _ First12Slot1Horner13 First12Slot1Cell12
def First12Slot1Tail11 : List WideExact := (word 795859493 0 0 0 0 0 0 0) :: First12Slot1Tail12
theorem First12Slot1Horner11 : horner PinnedGamma First12Slot1Tail11 = (word 2006454812 342652433 788244328 2065292913 1692174775 699231191 1798761545 19233653) := by
  rw [First12Slot1Tail11]
  exact horner_step _ _ _ _ _ First12Slot1Horner12 First12Slot1Cell11
def First12Slot1Tail10 : List WideExact := (word 2010247659 0 0 0 0 0 0 0) :: First12Slot1Tail11
theorem First12Slot1Horner10 : horner PinnedGamma First12Slot1Tail10 = (word 1893388066 767283751 1236140991 1293607311 284191969 36625759 1709743339 122615422) := by
  rw [First12Slot1Tail10]
  exact horner_step _ _ _ _ _ First12Slot1Horner11 First12Slot1Cell10
def First12Slot1Tail9 : List WideExact := (word 1805323248 0 0 0 0 0 0 0) :: First12Slot1Tail10
theorem First12Slot1Horner9 : horner PinnedGamma First12Slot1Tail9 = (word 1342288388 259059371 1985787029 439067431 2122388686 822042307 1323267221 155152021) := by
  rw [First12Slot1Tail9]
  exact horner_step _ _ _ _ _ First12Slot1Horner10 First12Slot1Cell9
def First12Slot1Tail8 : List WideExact := (word 168274615 0 0 0 0 0 0 0) :: First12Slot1Tail9
theorem First12Slot1Horner8 : horner PinnedGamma First12Slot1Tail8 = (word 1133149752 2109902738 703720302 1815671270 155896943 19456792 586895218 1826433242) := by
  rw [First12Slot1Tail8]
  exact horner_step _ _ _ _ _ First12Slot1Horner9 First12Slot1Cell8
def First12Slot1Tail7 : List WideExact := (word 340377044 0 0 0 0 0 0 0) :: First12Slot1Tail8
theorem First12Slot1Horner7 : horner PinnedGamma First12Slot1Tail7 = (word 894022711 1455196284 841254773 1766582669 1813495169 1421442684 1344605543 643986031) := by
  rw [First12Slot1Tail7]
  exact horner_step _ _ _ _ _ First12Slot1Horner8 First12Slot1Cell7
def First12Slot1Tail6 : List WideExact := (word 1647652634 0 0 0 0 0 0 0) :: First12Slot1Tail7
theorem First12Slot1Horner6 : horner PinnedGamma First12Slot1Tail6 = (word 1557407001 776333331 1721340280 593989683 1057862580 857692924 1718472860 1930907479) := by
  rw [First12Slot1Tail6]
  exact horner_step _ _ _ _ _ First12Slot1Horner7 First12Slot1Cell6
def First12Slot1Tail5 : List WideExact := (word 1522033319 0 0 0 0 0 0 0) :: First12Slot1Tail6
theorem First12Slot1Horner5 : horner PinnedGamma First12Slot1Tail5 = (word 1631202085 1630177828 606286920 1020052852 1383482718 1130267881 1053546667 741008264) := by
  rw [First12Slot1Tail5]
  exact horner_step _ _ _ _ _ First12Slot1Horner6 First12Slot1Cell5
def First12Slot1Tail4 : List WideExact := (word 1615857347 0 0 0 0 0 0 0) :: First12Slot1Tail5
theorem First12Slot1Horner4 : horner PinnedGamma First12Slot1Tail4 = (word 513476685 612962677 1133543625 304354278 451592381 1888074763 1151438340 1575955835) := by
  rw [First12Slot1Tail4]
  exact horner_step _ _ _ _ _ First12Slot1Horner5 First12Slot1Cell4
def First12Slot1Tail3 : List WideExact := (word 2069489814 0 0 0 0 0 0 0) :: First12Slot1Tail4
theorem First12Slot1Horner3 : horner PinnedGamma First12Slot1Tail3 = (word 1747685384 920093569 548865519 813849210 49439486 958670675 620802991 1923061270) := by
  rw [First12Slot1Tail3]
  exact horner_step _ _ _ _ _ First12Slot1Horner4 First12Slot1Cell3
def First12Slot1Tail2 : List WideExact := (word 1159371059 0 0 0 0 0 0 0) :: First12Slot1Tail3
theorem First12Slot1Horner2 : horner PinnedGamma First12Slot1Tail2 = (word 1847814639 976660737 782829888 1643746267 650307779 2146781805 71767128 114877793) := by
  rw [First12Slot1Tail2]
  exact horner_step _ _ _ _ _ First12Slot1Horner3 First12Slot1Cell2
def First12Slot1Tail1 : List WideExact := (word 193973120 0 0 0 0 0 0 0) :: First12Slot1Tail2
theorem First12Slot1Horner1 : horner PinnedGamma First12Slot1Tail1 = (word 1653992486 1940309950 1565680641 356844287 2133942125 291642071 1294099677 249282257) := by
  rw [First12Slot1Tail1]
  exact horner_step _ _ _ _ _ First12Slot1Horner2 First12Slot1Cell1
def First12Slot1Tail0 : List WideExact := (word 23705927 0 0 0 0 0 0 0) :: First12Slot1Tail1
theorem First12Slot1Horner0 : horner PinnedGamma First12Slot1Tail0 = (word 1298805772 85647717 1920014712 1957827318 922784666 1109049532 764807576 1149146094) := by
  rw [First12Slot1Tail0]
  exact horner_step _ _ _ _ _ First12Slot1Horner1 First12Slot1Cell0
theorem First12Slot1Spine : List.ofFn First12Slot1 = First12Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First12Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨219971,by omega⟩ : Fin 262144) 1) = (word 1298805772 85647717 1920014712 1957827318 922784666 1109049532 764807576 1149146094) := by
  rw [first_batched_horner,First12Word1,First12Slot1Spine,First12Slot1Horner0]
#print axioms First12Slot1Actual
end AspisRefine.PinnedArithmetic
