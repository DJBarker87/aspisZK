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
theorem First11Slot2Cell28 : (word 201273111 404418621 950302395 103846119 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 201273111 404418621 950302395 103846119 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First11Slot2Cell27 : (word 1550657105 797551058 724770614 1607804148 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 201273111 404418621 950302395 103846119 0 0 0 0) = (word 773363846 223770812 790752452 1851785712 1250869254 1206248711 911391693 696656771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1819100208787299461) 773363846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4271960576063987126) 223770812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1184190013517316014) 790752452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1806763425267330666) 1851785712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (572617809824714316) 1250869254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2798454409833066012) 1206248711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1751005937725413006) 911391693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2081781980369661990) 696656771 2147483647).mpr (by norm_num)
theorem First11Slot2Cell26 : (word 250516952 1249886960 2058593555 1130665343 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 773363846 223770812 790752452 1851785712 1250869254 1206248711 911391693 696656771) = (word 546478841 311517798 1988583642 289813879 1921112049 1184522517 1277275854 1449765223) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5664184145018286613) 546478841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17838059601865890045) 311517798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1032322840237459596) 1988583642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10926470280968730572) 289813879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-552602752256552321) 1921112049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12375964989890616294) 1184522517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (805736159836935493) 1277275854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10407953741310899156) 1449765223 2147483647).mpr (by norm_num)
theorem First11Slot2Cell25 : (word 159880611 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 546478841 311517798 1988583642 289813879 1921112049 1184522517 1277275854 1449765223) = (word 626946045 1211751416 764305030 259939422 2046826769 196471237 699042455 758043719) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-55527709519315890) 626946045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23097687421560744777) 1211751416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4125569154714202098) 764305030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12093457083489660434) 259939422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1803506626925259168) 2046826769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16173485853049250399) 196471237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6470753990187487653) 699042455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10968105346492645598) 758043719 2147483647).mpr (by norm_num)
theorem First11Slot2Cell24 : (word 312586779 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 626946045 1211751416 764305030 259939422 2046826769 196471237 699042455 758043719) = (word 1125968086 1022980930 687326261 1585705370 166231526 2053990249 1751663280 2020972583) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (336381732217865736) 1125968086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14555021793858276566) 1022980930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4112949101913407839) 687326261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9078474715412660298) 1585705370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1427624071159913687) 166231526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11218677160662001799) 2053990249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4564972766183566745) 1751663280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6732886217808252791) 2020972583 2147483647).mpr (by norm_num)
theorem First11Slot2Cell23 : (word 1929459757 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1125968086 1022980930 687326261 1585705370 166231526 2053990249 1751663280 2020972583) = (word 12492369 1426041626 1983190654 2009171984 992347039 1623869479 2002735944 1030559001) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12378550492432596351) 12492369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25052378194629873821) 1426041626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3891582475558161975) 1983190654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14857576234679802450) 2009171984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5577021199987170792) 992347039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20412987053931186430) 1623869479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1623315483418841869) 2002735944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13394260720353878725) 1030559001 2147483647).mpr (by norm_num)
theorem First11Slot2Cell22 : (word 1550542046 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 12492369 1426041626 1983190654 2009171984 992347039 1623869479 2002735944 1030559001) = (word 450604505 1791283460 1571771224 151178275 469466846 22092676 1453421839 127929849) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5369624222108407958) 450604505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29843314770074357673) 1791283460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-424980522473947542) 1571771224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16015207323148478389) 151178275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2331285665923184949) 469466846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20686517926405508760) 22092676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2322691008794050234) 1453421839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14974098652535107375) 127929849 2147483647).mpr (by norm_num)
theorem First11Slot2Cell21 : (word 311004011 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 450604505 1791283460 1571771224 151178275 469466846 22092676 1453421839 127929849) = (word 939608440 556656034 1163598698 1366705134 301399123 1432824618 948696549 1647354264) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5746940944272249033) 939608440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17296992797225082626) 556656034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3332083153809390455) 1163598698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8186231425637259189) 1366705134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3095579668654035381) 301399123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12867810136248279263) 1432824618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5156257444559490109) 948696549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6164261111389023219) 1647354264 2147483647).mpr (by norm_num)
theorem First11Slot2Cell20 : (word 1244021853 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 939608440 556656034 1163598698 1366705134 301399123 1432824618 948696549 1647354264) = (word 873859205 1010307745 1570256036 1746061224 1057383964 1492645567 497979108 322364874) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9306783032429595585) 873859205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19873085913292688876) 1010307745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1880762886527396760) 1570256036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11279063253751445276) 1746061224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4277056718833404169) 1057383964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15312007494972840795) 1492645567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-230530698265193526) 497979108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11162867421904237626) 322364874 2147483647).mpr (by norm_num)
theorem First11Slot2Cell19 : (word 846092866 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 873859205 1010307745 1570256036 1746061224 1057383964 1492645567 497979108 322364874) = (word 580306966 735321878 350454696 1202825705 1783289773 1243178127 1982417991 2102375952) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3767477685456449004) 580306966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18348874676191331960) 735321878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (995503492737141082) 350454696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12064027597019387786) 1202825705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-807305447631284292) 1783289773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13220648294183012709) 1243178127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1459297601343479144) 1982417991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11448073337420399095) 2102375952 2147483647).mpr (by norm_num)
theorem First11Slot2Cell18 : (word 1302912064 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 580306966 735321878 350454696 1202825705 1783289773 1243178127 1982417991 2102375952) = (word 1431146174 1426895118 1145674803 309936682 1015479143 2025631470 382866954 1982082030) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9232628853878336306) 1431146174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25331056086644995695) 1426895118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20519950422101665) 1145674803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14388738371966672774) 309936682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2768531774200965794) 1015479143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19296784939351328663) 2025631470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1655714047600723899) 382866954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12086170333895115816) 1982082030 2147483647).mpr (by norm_num)
theorem First11Slot2Cell17 : (word 2067647978 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1431146174 1426895118 1145674803 309936682 1015479143 2025631470 382866954 1982082030) = (word 21873109 147185709 1834259165 1486378643 1638119081 1656891296 1224459621 1390959044) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9167122697019321117) 21873109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18623512852377230240) 147185709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1565861766225022764) 1834259165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13424526152739674047) 1486378643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4943264737495893800) 1638119081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17028261365516670113) 1656891296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (908917990198707508) 1224459621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11426511625935526449) 1390959044 2147483647).mpr (by norm_num)
theorem First11Slot2Cell16 : (word 2119459358 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 21873109 147185709 1834259165 1486378643 1638119081 1656891296 1224459621 1390959044) = (word 1657619973 1382683096 1057186347 623236969 1866557258 1920054747 1345337051 690428457) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6039442808695285632) 1657619973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24309410822660116770) 1382683096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (899837183631402974) 1057186347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13246384598729661998) 623236969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1841422946470625249) 1866557258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16062836996084360079) 1920054747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3060063908686538504) 1345337051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13213418435597835784) 690428457 2147483647).mpr (by norm_num)
theorem First11Slot2Cell15 : (word 1687546217 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1657619973 1382683096 1057186347 623236969 1866557258 1920054747 1345337051 690428457) = (word 684153493 2113681400 699596408 2007955524 1049351086 139228883 1879880083 576230932) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (43749222588120886) 684153493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22169372725533563362) 2113681400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3444048204761108295) 699596408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15292043804605839006) 2007955524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3011241445349108582) 1049351086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18329216816449031077) 139228883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4355162952574920272) 1879880083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11647174971533454903) 576230932 2147483647).mpr (by norm_num)
theorem First11Slot2Cell14 : (word 1914368270 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 684153493 2113681400 699596408 2007955524 1049351086 139228883 1879880083 576230932) = (word 356974385 1617079505 642922704 1456479314 692182039 1294966127 1802076264 24375746) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3548311358707383307) 356974385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23720476371293736354) 1617079505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1326431640007826359) 642922704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13037967886385137378) 1456479314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-684158860126119473) 692182039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17545959102670181309) 1294966127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1544443354229215824) 1802076264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10658072940515543042) 24375746 2147483647).mpr (by norm_num)
theorem First11Slot2Cell13 : (word 857557285 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 356974385 1617079505 642922704 1456479314 692182039 1294966127 1802076264 24375746) = (word 1618260246 2015170526 1088728582 1413611240 759319324 1554431067 829931591 1899634683) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1386515741256156536) 1618260246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20033586501317156427) 2015170526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-74846716759081111) 1088728582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12241546343612191697) 1413611240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (505457446559075679) 759319324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15081942538229847727) 1554431067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (998380206475564355) 829931591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9668608418832615351) 1899634683 2147483647).mpr (by norm_num)
theorem First11Slot2Cell12 : (word 1120380317 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1618260246 2015170526 1088728582 1413611240 759319324 1554431067 829931591 1899634683) = (word 821254237 1322047847 362106131 432543524 683748593 1693317726 1341331803 1669300516) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11303484639228760280) 821254237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23218916788406879689) 1322047847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2026701512698895961) 362106131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15316267047053916075) 432543524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5941241889332642563) 683748593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20032679144057289540) 1693317726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-359352649357954043) 1341331803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13377697059364225008) 1669300516 2147483647).mpr (by norm_num)
theorem First11Slot2Cell11 : (word 704621444 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 821254237 1322047847 362106131 432543524 683748593 1693317726 1341331803 1669300516) = (word 630601941 635080386 9767100 874934109 1609423245 1792381043 449881895 728553757) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7940172732334306585) 630601941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18812753542097528678) 635080386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2340536139023414484) 9767100 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12240448908062937215) 874934109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3842595053934141122) 1609423245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16546167513287096592) 1792381043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (65290847712754635) 449881895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9647091125439833235) 728553757 2147483647).mpr (by norm_num)
theorem First11Slot2Cell10 : (word 691985321 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 630601941 635080386 9767100 874934109 1609423245 1792381043 449881895 728553757) = (word 1117796043 1052091034 1071140556 938847200 1844999298 103589188 523516836 1371723236) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6606733048035680203) 1117796043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12136744376010858798) 1052091034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-515368021629978683) 1071140556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10490577873470595553) 938847200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1893339796030000758) 1844999298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10328120943045701300) 103589188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-173165178030742204) 523516836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8359322561107871418) 1371723236 2147483647).mpr (by norm_num)
theorem First11Slot2Cell9 : (word 4969673 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1117796043 1052091034 1071140556 938847200 1844999298 103589188 523516836 1371723236) = (word 492940237 1059856839 350593869 1875512565 1994770140 2110753489 304123014 1266629463) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4147560320157623276) 492940237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17654058621009166388) 1059856839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3457040035947340827) 350593869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10295072423473260878) 1875512565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-856439014269705125) 1994770140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13385762239584664355) 2110753489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3549498627914979361) 304123014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9068217744784993113) 1266629463 2147483647).mpr (by norm_num)
theorem First11Slot2Cell8 : (word 873012449 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 492940237 1059856839 350593869 1875512565 1994770140 2110753489 304123014 1266629463) = (word 217500716 2045181989 1017079991 1340815895 545955773 1360392553 1888560302 708094425) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13106717866420362983) 217500716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17717724936533114424) 2045181989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2249715620758120040) 1017079991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14296341727296723960) 1340815895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6077764507311293189) 545955773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14090006853505412157) 1360392553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1650086867227527370) 1888560302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12682925159455067998) 708094425 2147483647).mpr (by norm_num)
theorem First11Slot2Cell7 : (word 1409772144 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 217500716 2045181989 1017079991 1340815895 545955773 1360392553 1888560302 708094425) = (word 25737466 1816095102 324094730 2093831299 49777 549765393 1330776991 738275251) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4230810292307202030) 25737466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23539967391571239483) 1816095102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1508337108250612670) 324094730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13715801815794889303) 2093831299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2305622349900205807) 49777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18117800348199815732) 549765393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (883807622934443756) 1330776991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11257741231209979823) 738275251 2147483647).mpr (by norm_num)
theorem First11Slot2Cell6 : (word 1605481909 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 25737466 1816095102 324094730 2093831299 49777 549765393 1330776991 738275251) = (word 1834561923 1789662629 941310581 1356670593 485445368 195261068 1319738681 1670879490) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9351209591189960530) 1834561923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17920503596496404348) 1789662629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3684898492815111738) 941310581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10216873062226847401) 1356670593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5752426711298293195) 485445368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13528256086261852177) 195261068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2699782883109193297) 1319738681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9201021116774508823) 1670879490 2147483647).mpr (by norm_num)
theorem First11Slot2Cell5 : (word 41319367 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1834561923 1789662629 941310581 1356670593 485445368 195261068 1319738681 1670879490) = (word 1346190213 1622943014 1283019657 1577493089 610223297 486838603 1277262071 950842087) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6594912428083320998) 1346190213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22578528740594027675) 1622943014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (806794145578661257) 1283019657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12293005014792901763) 1577493089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2460950831467503554) 610223297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18653848694193193003) 486838603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1352634362077015397) 1277262071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10589337468132322880) 950842087 2147483647).mpr (by norm_num)
theorem First11Slot2Cell4 : (word 217286019 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1346190213 1622943014 1283019657 1577493089 610223297 486838603 1277262071 950842087) = (word 1265957339 758526356 535359571 1168315585 1677306882 188978167 758772828 1377613034) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3817842403995524931) 1265957339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22085795518937902475) 758526356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1373275714304555610) 535359571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12167436010546544531) 1168315585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-899119427437572935) 1677306882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16989785722031694785) 188978167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1924934795671664733) 758772828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10794364655825461755) 1377613034 2147483647).mpr (by norm_num)
theorem First11Slot2Cell3 : (word 1149629073 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1265957339 758526356 535359571 1168315585 1677306882 188978167 758772828 1377613034) = (word 1826810685 1894955957 390166575 1809742124 2128749751 1844481266 2129406052 818811502) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5495715428167822496) 1826810685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17105270906725234988) 1894955957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2782076880533692369) 390166575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10108996704163969864) 1809742124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-779309053019719775) 2128749751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13176425082437266262) 1844481266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2300496366546331105) 2129406052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8751948378715438352) 818811502 2147483647).mpr (by norm_num)
theorem First11Slot2Cell2 : (word 2037379575 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1826810685 1894955957 390166575 1809742124 2128749751 1844481266 2129406052 818811502) = (word 317173321 955971241 1865094811 1876739797 226066772 1627014812 1611722633 711719364) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4138509245844451647) 317173321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28248773275469699939) 955971241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2551293815262219825) 1865094811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19015928583942076986) 1876739797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1786077482469206352) 226066772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22897269241422242937) 1627014812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2501140358782862266) 1611722633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14455692748511123923) 711719364 2147483647).mpr (by norm_num)
theorem First11Slot2Cell1 : (word 747454328 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 317173321 955971241 1865094811 1876739797 226066772 1627014812 1611722633 711719364) = (word 914844673 407115884 1309497736 1683226041 1334355506 608822763 1022354279 1348114536) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4489286177699809281) 914844673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24654294537171684323) 407115884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-996138684527716545) 1309497736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13088988035025543981) 1683226041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1757543182791295328) 1334355506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17107870269037554475) 608822763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1195817452286449697) 1022354279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12840939358335941574) 1348114536 2147483647).mpr (by norm_num)
theorem First11Slot2Cell0 : (word 1562403868 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 914844673 407115884 1309497736 1683226041 1334355506 608822763 1022354279 1348114536) = (word 969369170 1839327000 1762121325 2003134141 1729740455 1323458058 1948285925 1629634823) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5842071278912155628) 969369170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21373245518785272822) 1839327000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2110887576774710347) 1762121325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11314039844153217061) 2003134141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1116928050771394830) 1729740455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14821003853046271250) 1323458058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2429399907647524661) 1948285925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11161362715779793027) 1629634823 2147483647).mpr (by norm_num)
def First11Slot2Tail29 : List WideExact := []
theorem First11Slot2Horner29 : horner PinnedGamma First11Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First11Slot2Tail28 : List WideExact := (word 201273111 404418621 950302395 103846119 0 0 0 0) :: First11Slot2Tail29
theorem First11Slot2Horner28 : horner PinnedGamma First11Slot2Tail28 = (word 201273111 404418621 950302395 103846119 0 0 0 0) := by
  rw [First11Slot2Tail28]
  exact horner_step _ _ _ _ _ First11Slot2Horner29 First11Slot2Cell28
def First11Slot2Tail27 : List WideExact := (word 1550657105 797551058 724770614 1607804148 0 0 0 0) :: First11Slot2Tail28
theorem First11Slot2Horner27 : horner PinnedGamma First11Slot2Tail27 = (word 773363846 223770812 790752452 1851785712 1250869254 1206248711 911391693 696656771) := by
  rw [First11Slot2Tail27]
  exact horner_step _ _ _ _ _ First11Slot2Horner28 First11Slot2Cell27
def First11Slot2Tail26 : List WideExact := (word 250516952 1249886960 2058593555 1130665343 0 0 0 0) :: First11Slot2Tail27
theorem First11Slot2Horner26 : horner PinnedGamma First11Slot2Tail26 = (word 546478841 311517798 1988583642 289813879 1921112049 1184522517 1277275854 1449765223) := by
  rw [First11Slot2Tail26]
  exact horner_step _ _ _ _ _ First11Slot2Horner27 First11Slot2Cell26
def First11Slot2Tail25 : List WideExact := (word 159880611 0 0 0 0 0 0 0) :: First11Slot2Tail26
theorem First11Slot2Horner25 : horner PinnedGamma First11Slot2Tail25 = (word 626946045 1211751416 764305030 259939422 2046826769 196471237 699042455 758043719) := by
  rw [First11Slot2Tail25]
  exact horner_step _ _ _ _ _ First11Slot2Horner26 First11Slot2Cell25
def First11Slot2Tail24 : List WideExact := (word 312586779 0 0 0 0 0 0 0) :: First11Slot2Tail25
theorem First11Slot2Horner24 : horner PinnedGamma First11Slot2Tail24 = (word 1125968086 1022980930 687326261 1585705370 166231526 2053990249 1751663280 2020972583) := by
  rw [First11Slot2Tail24]
  exact horner_step _ _ _ _ _ First11Slot2Horner25 First11Slot2Cell24
def First11Slot2Tail23 : List WideExact := (word 1929459757 0 0 0 0 0 0 0) :: First11Slot2Tail24
theorem First11Slot2Horner23 : horner PinnedGamma First11Slot2Tail23 = (word 12492369 1426041626 1983190654 2009171984 992347039 1623869479 2002735944 1030559001) := by
  rw [First11Slot2Tail23]
  exact horner_step _ _ _ _ _ First11Slot2Horner24 First11Slot2Cell23
def First11Slot2Tail22 : List WideExact := (word 1550542046 0 0 0 0 0 0 0) :: First11Slot2Tail23
theorem First11Slot2Horner22 : horner PinnedGamma First11Slot2Tail22 = (word 450604505 1791283460 1571771224 151178275 469466846 22092676 1453421839 127929849) := by
  rw [First11Slot2Tail22]
  exact horner_step _ _ _ _ _ First11Slot2Horner23 First11Slot2Cell22
def First11Slot2Tail21 : List WideExact := (word 311004011 0 0 0 0 0 0 0) :: First11Slot2Tail22
theorem First11Slot2Horner21 : horner PinnedGamma First11Slot2Tail21 = (word 939608440 556656034 1163598698 1366705134 301399123 1432824618 948696549 1647354264) := by
  rw [First11Slot2Tail21]
  exact horner_step _ _ _ _ _ First11Slot2Horner22 First11Slot2Cell21
def First11Slot2Tail20 : List WideExact := (word 1244021853 0 0 0 0 0 0 0) :: First11Slot2Tail21
theorem First11Slot2Horner20 : horner PinnedGamma First11Slot2Tail20 = (word 873859205 1010307745 1570256036 1746061224 1057383964 1492645567 497979108 322364874) := by
  rw [First11Slot2Tail20]
  exact horner_step _ _ _ _ _ First11Slot2Horner21 First11Slot2Cell20
def First11Slot2Tail19 : List WideExact := (word 846092866 0 0 0 0 0 0 0) :: First11Slot2Tail20
theorem First11Slot2Horner19 : horner PinnedGamma First11Slot2Tail19 = (word 580306966 735321878 350454696 1202825705 1783289773 1243178127 1982417991 2102375952) := by
  rw [First11Slot2Tail19]
  exact horner_step _ _ _ _ _ First11Slot2Horner20 First11Slot2Cell19
def First11Slot2Tail18 : List WideExact := (word 1302912064 0 0 0 0 0 0 0) :: First11Slot2Tail19
theorem First11Slot2Horner18 : horner PinnedGamma First11Slot2Tail18 = (word 1431146174 1426895118 1145674803 309936682 1015479143 2025631470 382866954 1982082030) := by
  rw [First11Slot2Tail18]
  exact horner_step _ _ _ _ _ First11Slot2Horner19 First11Slot2Cell18
def First11Slot2Tail17 : List WideExact := (word 2067647978 0 0 0 0 0 0 0) :: First11Slot2Tail18
theorem First11Slot2Horner17 : horner PinnedGamma First11Slot2Tail17 = (word 21873109 147185709 1834259165 1486378643 1638119081 1656891296 1224459621 1390959044) := by
  rw [First11Slot2Tail17]
  exact horner_step _ _ _ _ _ First11Slot2Horner18 First11Slot2Cell17
def First11Slot2Tail16 : List WideExact := (word 2119459358 0 0 0 0 0 0 0) :: First11Slot2Tail17
theorem First11Slot2Horner16 : horner PinnedGamma First11Slot2Tail16 = (word 1657619973 1382683096 1057186347 623236969 1866557258 1920054747 1345337051 690428457) := by
  rw [First11Slot2Tail16]
  exact horner_step _ _ _ _ _ First11Slot2Horner17 First11Slot2Cell16
def First11Slot2Tail15 : List WideExact := (word 1687546217 0 0 0 0 0 0 0) :: First11Slot2Tail16
theorem First11Slot2Horner15 : horner PinnedGamma First11Slot2Tail15 = (word 684153493 2113681400 699596408 2007955524 1049351086 139228883 1879880083 576230932) := by
  rw [First11Slot2Tail15]
  exact horner_step _ _ _ _ _ First11Slot2Horner16 First11Slot2Cell15
def First11Slot2Tail14 : List WideExact := (word 1914368270 0 0 0 0 0 0 0) :: First11Slot2Tail15
theorem First11Slot2Horner14 : horner PinnedGamma First11Slot2Tail14 = (word 356974385 1617079505 642922704 1456479314 692182039 1294966127 1802076264 24375746) := by
  rw [First11Slot2Tail14]
  exact horner_step _ _ _ _ _ First11Slot2Horner15 First11Slot2Cell14
def First11Slot2Tail13 : List WideExact := (word 857557285 0 0 0 0 0 0 0) :: First11Slot2Tail14
theorem First11Slot2Horner13 : horner PinnedGamma First11Slot2Tail13 = (word 1618260246 2015170526 1088728582 1413611240 759319324 1554431067 829931591 1899634683) := by
  rw [First11Slot2Tail13]
  exact horner_step _ _ _ _ _ First11Slot2Horner14 First11Slot2Cell13
def First11Slot2Tail12 : List WideExact := (word 1120380317 0 0 0 0 0 0 0) :: First11Slot2Tail13
theorem First11Slot2Horner12 : horner PinnedGamma First11Slot2Tail12 = (word 821254237 1322047847 362106131 432543524 683748593 1693317726 1341331803 1669300516) := by
  rw [First11Slot2Tail12]
  exact horner_step _ _ _ _ _ First11Slot2Horner13 First11Slot2Cell12
def First11Slot2Tail11 : List WideExact := (word 704621444 0 0 0 0 0 0 0) :: First11Slot2Tail12
theorem First11Slot2Horner11 : horner PinnedGamma First11Slot2Tail11 = (word 630601941 635080386 9767100 874934109 1609423245 1792381043 449881895 728553757) := by
  rw [First11Slot2Tail11]
  exact horner_step _ _ _ _ _ First11Slot2Horner12 First11Slot2Cell11
def First11Slot2Tail10 : List WideExact := (word 691985321 0 0 0 0 0 0 0) :: First11Slot2Tail11
theorem First11Slot2Horner10 : horner PinnedGamma First11Slot2Tail10 = (word 1117796043 1052091034 1071140556 938847200 1844999298 103589188 523516836 1371723236) := by
  rw [First11Slot2Tail10]
  exact horner_step _ _ _ _ _ First11Slot2Horner11 First11Slot2Cell10
def First11Slot2Tail9 : List WideExact := (word 4969673 0 0 0 0 0 0 0) :: First11Slot2Tail10
theorem First11Slot2Horner9 : horner PinnedGamma First11Slot2Tail9 = (word 492940237 1059856839 350593869 1875512565 1994770140 2110753489 304123014 1266629463) := by
  rw [First11Slot2Tail9]
  exact horner_step _ _ _ _ _ First11Slot2Horner10 First11Slot2Cell9
def First11Slot2Tail8 : List WideExact := (word 873012449 0 0 0 0 0 0 0) :: First11Slot2Tail9
theorem First11Slot2Horner8 : horner PinnedGamma First11Slot2Tail8 = (word 217500716 2045181989 1017079991 1340815895 545955773 1360392553 1888560302 708094425) := by
  rw [First11Slot2Tail8]
  exact horner_step _ _ _ _ _ First11Slot2Horner9 First11Slot2Cell8
def First11Slot2Tail7 : List WideExact := (word 1409772144 0 0 0 0 0 0 0) :: First11Slot2Tail8
theorem First11Slot2Horner7 : horner PinnedGamma First11Slot2Tail7 = (word 25737466 1816095102 324094730 2093831299 49777 549765393 1330776991 738275251) := by
  rw [First11Slot2Tail7]
  exact horner_step _ _ _ _ _ First11Slot2Horner8 First11Slot2Cell7
def First11Slot2Tail6 : List WideExact := (word 1605481909 0 0 0 0 0 0 0) :: First11Slot2Tail7
theorem First11Slot2Horner6 : horner PinnedGamma First11Slot2Tail6 = (word 1834561923 1789662629 941310581 1356670593 485445368 195261068 1319738681 1670879490) := by
  rw [First11Slot2Tail6]
  exact horner_step _ _ _ _ _ First11Slot2Horner7 First11Slot2Cell6
def First11Slot2Tail5 : List WideExact := (word 41319367 0 0 0 0 0 0 0) :: First11Slot2Tail6
theorem First11Slot2Horner5 : horner PinnedGamma First11Slot2Tail5 = (word 1346190213 1622943014 1283019657 1577493089 610223297 486838603 1277262071 950842087) := by
  rw [First11Slot2Tail5]
  exact horner_step _ _ _ _ _ First11Slot2Horner6 First11Slot2Cell5
def First11Slot2Tail4 : List WideExact := (word 217286019 0 0 0 0 0 0 0) :: First11Slot2Tail5
theorem First11Slot2Horner4 : horner PinnedGamma First11Slot2Tail4 = (word 1265957339 758526356 535359571 1168315585 1677306882 188978167 758772828 1377613034) := by
  rw [First11Slot2Tail4]
  exact horner_step _ _ _ _ _ First11Slot2Horner5 First11Slot2Cell4
def First11Slot2Tail3 : List WideExact := (word 1149629073 0 0 0 0 0 0 0) :: First11Slot2Tail4
theorem First11Slot2Horner3 : horner PinnedGamma First11Slot2Tail3 = (word 1826810685 1894955957 390166575 1809742124 2128749751 1844481266 2129406052 818811502) := by
  rw [First11Slot2Tail3]
  exact horner_step _ _ _ _ _ First11Slot2Horner4 First11Slot2Cell3
def First11Slot2Tail2 : List WideExact := (word 2037379575 0 0 0 0 0 0 0) :: First11Slot2Tail3
theorem First11Slot2Horner2 : horner PinnedGamma First11Slot2Tail2 = (word 317173321 955971241 1865094811 1876739797 226066772 1627014812 1611722633 711719364) := by
  rw [First11Slot2Tail2]
  exact horner_step _ _ _ _ _ First11Slot2Horner3 First11Slot2Cell2
def First11Slot2Tail1 : List WideExact := (word 747454328 0 0 0 0 0 0 0) :: First11Slot2Tail2
theorem First11Slot2Horner1 : horner PinnedGamma First11Slot2Tail1 = (word 914844673 407115884 1309497736 1683226041 1334355506 608822763 1022354279 1348114536) := by
  rw [First11Slot2Tail1]
  exact horner_step _ _ _ _ _ First11Slot2Horner2 First11Slot2Cell1
def First11Slot2Tail0 : List WideExact := (word 1562403868 0 0 0 0 0 0 0) :: First11Slot2Tail1
theorem First11Slot2Horner0 : horner PinnedGamma First11Slot2Tail0 = (word 969369170 1839327000 1762121325 2003134141 1729740455 1323458058 1948285925 1629634823) := by
  rw [First11Slot2Tail0]
  exact horner_step _ _ _ _ _ First11Slot2Horner1 First11Slot2Cell0
theorem First11Slot2Spine : List.ofFn First11Slot2 = First11Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First11Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨126201,by omega⟩ : Fin 262144) 2) = (word 969369170 1839327000 1762121325 2003134141 1729740455 1323458058 1948285925 1629634823) := by
  rw [first_batched_horner,First11Word2,First11Slot2Spine,First11Slot2Horner0]
#print axioms First11Slot2Actual
end AspisRefine.PinnedArithmetic
