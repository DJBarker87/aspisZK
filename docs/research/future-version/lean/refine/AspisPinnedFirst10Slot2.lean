import AspisPinnedFirst10Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First10Slot2Cell28 : (word 1562404657 108337782 302479939 659914551 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1562404657 108337782 302479939 659914551 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First10Slot2Cell27 : (word 1039660346 334320917 1910686159 2105622838 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1562404657 108337782 302479939 659914551 0 0 0 0) = (word 1938387821 2093100721 1687804124 1776320759 863797711 692528066 1227339714 624715536) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (493115292283152368) 1938387821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4101753641854662728) 2093100721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2314113916392641579) 1687804124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2776506004396850679) 1776320759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2263053761682115327) 863797711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3820389641534415739) 692528066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (683045604375552779) 1227339714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2607750057442359639) 624715536 2147483647).mpr (by norm_num)
theorem First10Slot2Cell26 : (word 1859407999 1101766037 585567929 857937158 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1938387821 2093100721 1687804124 1776320759 863797711 692528066 1227339714 624715536) = (word 1921167286 1843662176 493858502 827101395 2032969537 229800736 533135809 1127811538) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1654959597784276560) 1921167286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24652936384050521935) 1843662176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2983755924002230877) 493858502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14508068768822757749) 827101395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (852229877334880804) 2032969537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19296235710022843091) 229800736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3104437839213667896) 533135809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12519338162113071707) 1127811538 2147483647).mpr (by norm_num)
theorem First10Slot2Cell25 : (word 1739747023 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1921167286 1843662176 493858502 827101395 2032969537 229800736 533135809 1127811538) = (word 225910779 1574848193 500577864 809198434 909549306 68177767 1230503853 1060935842) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3426403649263161366) 225910779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17036287400881695868) 1574848193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3945807181010538708) 500577864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11998039925279174627) 809198434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (173935035171388670) 909549306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14999351305669935694) 68177767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3186474899944684441) 1230503853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8928548391033205175) 1060935842 2147483647).mpr (by norm_num)
theorem First10Slot2Cell24 : (word 396806107 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 225910779 1574848193 500577864 809198434 909549306 68177767 1230503853 1060935842) = (word 775190919 308838403 802361921 324222771 537940148 1124425220 2098019888 1675632849) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4214251481094911918) 775190919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16629620442165407905) 308838403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (199178623730307699) 802361921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8975409904415481775) 324222771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2377271865639184118) 537940148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12867298813641078224) 1124425220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1437076437112337249) 2098019888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7157562168197945107) 1675632849 2147483647).mpr (by norm_num)
theorem First10Slot2Cell23 : (word 1894774347 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 775190919 308838403 802361921 324222771 537940148 1124425220 2098019888 1675632849) = (word 953042643 530257153 1693415687 1817237189 944921530 1418059438 179405670 111021062) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3046481497522645916) 953042643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21759389250737492611) 530257153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (553993715388980309) 1693415687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10612537157891537441) 1817237189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (321194381940368013) 944921530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16733208130918631012) 1418059438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2880129158283851514) 179405670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8943623609321113457) 111021062 2147483647).mpr (by norm_num)
theorem First10Slot2Cell22 : (word 481793867 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 953042643 530257153 1693415687 1817237189 944921530 1418059438 179405670 111021062) = (word 2022702957 625146410 144021881 228515109 3237512 704290335 1020935487 525596469) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2909409107766110267) 2022702957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15906243084250665608) 625146410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1581571594628619136) 144021881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10491570701694911796) 228515109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82897166979006) 3237512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10828762923655733530) 704290335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1499965881184704308) 1020935487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10680468818190576536) 525596469 2147483647).mpr (by norm_num)
theorem First10Slot2Cell21 : (word 1219755612 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2022702957 625146410 144021881 228515109 3237512 704290335 1020935487 525596469) = (word 1480214635 1659447098 1827356526 796309950 1154931559 639498012 756824391 552430262) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (535336896941685831) 1480214635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10971923927653216732) 1659447098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1830469894506609175) 1827356526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6958120280075423406) 796309950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2936825242243528040) 1154931559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10662451890067648537) 639498012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1455609979853962790) 756824391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4821889376274863367) 552430262 2147483647).mpr (by norm_num)
theorem First10Slot2Cell20 : (word 1231996670 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1480214635 1659447098 1827356526 796309950 1154931559 639498012 756824391 552430262) = (word 349610403 453865151 1342805563 660262289 102477261 792272357 1850913912 675098791) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1371960902223545163) 349610403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19630293593449811634) 453865151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3985151702195855747) 1342805563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11649263897680399864) 660262289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1914567186349284448) 102477261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15304039833873375128) 792272357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4718217182152868201) 1850913912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9879835961393986489) 675098791 2147483647).mpr (by norm_num)
theorem First10Slot2Cell19 : (word 1205695459 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 349610403 453865151 1342805563 660262289 102477261 792272357 1850913912 675098791) = (word 2095673581 748310475 1413700914 2125971165 1148264136 234823099 430556520 1577270226) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1002335926306171520) 2095673581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19398009532565367293) 748310475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1189717295597742603) 1413700914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8615241791552669013) 2125971165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1788320972442326498) 1148264136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13530899383120317215) 234823099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3194900209783841735) 430556520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7853084146578208504) 1577270226 2147483647).mpr (by norm_num)
theorem First10Slot2Cell18 : (word 192887474 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2095673581 748310475 1413700914 2125971165 1148264136 234823099 430556520 1577270226) = (word 461336290 2130728283 1388245307 1085194611 251389268 1040610578 2055464011 2025884325) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8058148914917276063) 461336290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21108087503351601624) 2130728283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2729272726110751504) 1388245307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11862497004786459927) 1085194611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1976077993888135613) 251389268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15794343248033801742) 1040610578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1683317879233786601) 2055464011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12037716726983650168) 2025884325 2147483647).mpr (by norm_num)
theorem First10Slot2Cell17 : (word 1813211449 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 461336290 2130728283 1388245307 1085194611 251389268 1040610578 2055464011 2025884325) = (word 699653536 1732091690 2006977975 1433372006 658501970 990447858 853809405 1030339854) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8369004128281741450) 699653536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27955735904113404868) 1732091690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2540468672743134383) 2006977975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14533480862546980276) 1433372006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5453186725467968974) 658501970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22022639302864323942) 990447858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1090952486297823738) 853809405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12655519194665115068) 1030339854 2147483647).mpr (by norm_num)
theorem First10Slot2Cell16 : (word 2092119141 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 699653536 1732091690 2006977975 1433372006 658501970 990447858 853809405 1030339854) = (word 416207595 231378731 1562747116 1272097162 1816658104 527305909 660865702 256449890) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4851535339808420276) 416207595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22450310556588671524) 231378731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (92786963153835628) 1562747116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12675748527368834375) 1272097162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3071447793646701641) 1816658104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16697360303620107068) 527305909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2078271173136023912) 660865702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12033062080179146997) 256449890 2147483647).mpr (by norm_num)
theorem First10Slot2Cell15 : (word 1419849410 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 416207595 231378731 1562747116 1272097162 1816658104 527305909 660865702 256449890) = (word 523992973 464293901 307807194 1416977716 1720680240 361776953 2111908486 41457608) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (991606950405190916) 523992973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16670172675254770838) 464293901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4688345010917609972) 307807194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9112253305866348798) 1416977716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2727527713443888942) 1720680240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10145806586765245579) 361776953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4608593568925688744) 2111908486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8849043971261618831) 41457608 2147483647).mpr (by norm_num)
theorem First10Slot2Cell14 : (word 1809473274 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 523992973 464293901 307807194 1416977716 1720680240 361776953 2111908486 41457608) = (word 1677155974 1239085899 1492687624 871399215 1656811914 521278613 131567683 1455626072) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2438945351928225478) 1677155974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19709440328110896172) 1239085899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4672999274349654750) 1492687624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10375810901288938776) 871399215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5268564582238358116) 1656811914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13101481702879818799) 521278613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3966740599976897828) 131567683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7996887891354437889) 1455626072 2147483647).mpr (by norm_num)
theorem First10Slot2Cell13 : (word 1758604915 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1677155974 1239085899 1492687624 871399215 1656811914 521278613 131567683 1455626072) = (word 193599166 1363797821 615345720 563014610 2129317432 42172554 744441931 1041500706) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4605137367783993646) 193599166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17996327487697210937) 1363797821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3273197672044164694) 615345720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11389642489837036752) 563014610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1302414521577438096) 2129317432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14516474963924991588) 42172554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3539626300285172111) 744441931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10268522871857990613) 1041500706 2147483647).mpr (by norm_num)
theorem First10Slot2Cell12 : (word 705479849 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 193599166 1363797821 615345720 563014610 2129317432 42172554 744441931 1041500706) = (word 1751368529 1495341989 1383149014 1154746690 732910494 206211306 379393057 1070807466) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2811334837696495718) 1751368529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15526796062716892704) 1495341989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2790631943127731175) 1383149014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9395583364457326252) 1154746690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-971833898979254481) 732910494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11603273956525363336) 206211306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3497109845298683488) 379393057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7290582306177713587) 1070807466 2147483647).mpr (by norm_num)
theorem First10Slot2Cell11 : (word 2092082407 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1751368529 1495341989 1383149014 1154746690 732910494 206211306 379393057 1070807466) = (word 1108646235 859836687 1517156634 1216884364 1625893226 1505299015 2021632319 1893960082) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3764800039108272963) 1108646235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17183070836606828870) 859836687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2241923502501537282) 1517156634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10102904116370914050) 1216884364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1208279559234748126) 1625893226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13985153263051115693) 1505299015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2257453778323602623) 2021632319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9219660697380448372) 1893960082 2147483647).mpr (by norm_num)
theorem First10Slot2Cell10 : (word 977536424 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1108646235 859836687 1517156634 1216884364 1625893226 1505299015 2021632319 1893960082) = (word 1506280968 1589213683 1321210183 377975364 164210691 317025403 1432089229 1396065438) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5307438931496164041) 1506280968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29716651840012810015) 1589213683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2020812933833511927) 1321210183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16242259165202301169) 377975364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-350705960101768592) 164210691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22163803106786812280) 317025403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4091088290362360909) 1432089229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14296174107663390565) 1396065438 2147483647).mpr (by norm_num)
theorem First10Slot2Cell9 : (word 1175839095 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1506280968 1589213683 1321210183 377975364 164210691 317025403 1432089229 1396065438) = (word 1938329421 1489517112 976751024 1114723036 209266946 2019147459 1444389482 1012056465) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1401256783801149812) 1938329421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20503066772948462849) 1489517112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1530416290869397164) 976751024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10292612911839045896) 1114723036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-170292367063832315) 209266946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16992933279905853742) 2019147459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3262240811874256114) 1444389482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8504469219512344107) 1012056465 2147483647).mpr (by norm_num)
theorem First10Slot2Cell8 : (word 1478311474 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1938329421 1489517112 976751024 1114723036 209266946 2019147459 1444389482 1012056465) = (word 1165557068 1233553283 1211570169 1370765486 1883087034 925506434 585141829 1294893549) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4802619685964765281) 1165557068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22167475583912584270) 1233553283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-703272477677312727) 1211570169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14437461177795339206) 1370765486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-718434394453415608) 1883087034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19169511341351930238) 925506434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (632743593178604641) 585141829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11911546407666966841) 1294893549 2147483647).mpr (by norm_num)
theorem First10Slot2Cell7 : (word 1030125 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1165557068 1233553283 1211570169 1370765486 1883087034 925506434 585141829 1294893549) = (word 1836205155 226150047 2012631895 1070360367 194437395 420591034 1361028781 1041937688) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6151284678122945013) 1836205155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20470907830409116206) 226150047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2175836330143126557) 2012631895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13120859273009502001) 1070360367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1845577472153714959) 194437395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15697957118262707215) 420591034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2579296473234056633) 1361028781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11656251122654646223) 1041937688 2147483647).mpr (by norm_num)
theorem First10Slot2Cell6 : (word 1555186295 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1836205155 226150047 2012631895 1070360367 194437395 420591034 1361028781 1041937688) = (word 312901651 1517441417 51877851 1408599561 1336395202 1403592131 1234071587 581380261) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (972948682408544443) 312901651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21825934867240040774) 1517441417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4083458024033804538) 51877851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9694892838644296368) 1408599561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3214519127367433607) 1336395202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15625955825820108207) 1403592131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4615317831120364008) 1234071587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9802741459434241484) 581380261 2147483647).mpr (by norm_num)
theorem First10Slot2Cell5 : (word 713433581 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 312901651 1517441417 51877851 1408599561 1336395202 1403592131 1234071587 581380261) = (word 1266601324 975506863 1554429960 1386738749 881851529 517466805 1101202417 1991992558) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6443090683701774564) 1266601324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17334129082027649165) 975506863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1163084294928798197) 1554429960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12328223166592362733) 1386738749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2427057790432492303) 881851529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13848294290301247008) 517466805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-431860558038330951) 1101202417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9603858973764345656) 1991992558 2147483647).mpr (by norm_num)
theorem First10Slot2Cell4 : (word 1608152433 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1266601324 975506863 1554429960 1386738749 881851529 517466805 1101202417 1991992558) = (word 1256984640 1572365458 1299802833 426039148 1895958111 633141877 1456964400 1057271250) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7674238168716227029) 1256984640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23820707960712074544) 1572365458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1005581780470748215) 1299802833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12254298422643052655) 426039148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3143840388578256197) 1895958111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17916958954537178102) 633141877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2292401003212244494) 1456964400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11903424420265444077) 1057271250 2147483647).mpr (by norm_num)
theorem First10Slot2Cell3 : (word 1993907286 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1256984640 1572365458 1299802833 426039148 1895958111 633141877 1456964400 1057271250) = (word 58526478 55996692 1615047568 1488724802 1211902635 1750886327 1851211708 132989886) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1101007890848541022) 58526478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22718072849179398983) 55996692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4700942024596617173) 1615047568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13133554883216317974) 1488724802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2599149626541480202) 1211902635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17791874033286482270) 1750886327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5845133559053620154) 1851211708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10098804113738363408) 132989886 2147483647).mpr (by norm_num)
theorem First10Slot2Cell2 : (word 1620625228 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 58526478 55996692 1615047568 1488724802 1211902635 1750886327 1851211708 132989886) = (word 1776796034 994486996 315983770 727164857 1649229636 704021024 440865255 2127553811) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1074992966429407410) 1776796034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22905898141468489936) 994486996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2403728869319115330) 315983770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12224072762411345124) 727164857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3325367461829744407) 1649229636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14538117306928789705) 704021024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3836429052760791579) 440865255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11391330370598445013) 2127553811 2147483647).mpr (by norm_num)
theorem First10Slot2Cell1 : (word 1362591586 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1776796034 994486996 315983770 727164857 1649229636 704021024 440865255 2127553811) = (word 56827999 1936860944 1448986959 880261242 390127901 976329435 1448649542 97892958) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9536046669413429191) 56827999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16801278505439323004) 1936860944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1074064933191030932) 1448986959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11416104142282386433) 880261242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3435634757879429034) 390127901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15013075840206326010) 976329435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1206102786985345814) 1448649542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9489634819197489454) 97892958 2147483647).mpr (by norm_num)
theorem First10Slot2Cell0 : (word 1313584019 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 56827999 1936860944 1448986959 880261242 390127901 976329435 1448649542 97892958) = (word 660287831 527597987 2126796236 1367904519 982478640 353100823 1726416352 1080857450) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (765893169267683784) 660287831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19193237388826139185) 527597987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (150119799225691002) 2126796236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10761234871542703314) 1367904519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-88776056008984091) 982478640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14250860588908507053) 353100823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2431015775053389297) 1726416352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8843004367817359403) 1080857450 2147483647).mpr (by norm_num)
def First10Slot2Tail29 : List WideExact := []
theorem First10Slot2Horner29 : horner PinnedGamma First10Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First10Slot2Tail28 : List WideExact := (word 1562404657 108337782 302479939 659914551 0 0 0 0) :: First10Slot2Tail29
theorem First10Slot2Horner28 : horner PinnedGamma First10Slot2Tail28 = (word 1562404657 108337782 302479939 659914551 0 0 0 0) := by
  rw [First10Slot2Tail28]
  exact horner_step _ _ _ _ _ First10Slot2Horner29 First10Slot2Cell28
def First10Slot2Tail27 : List WideExact := (word 1039660346 334320917 1910686159 2105622838 0 0 0 0) :: First10Slot2Tail28
theorem First10Slot2Horner27 : horner PinnedGamma First10Slot2Tail27 = (word 1938387821 2093100721 1687804124 1776320759 863797711 692528066 1227339714 624715536) := by
  rw [First10Slot2Tail27]
  exact horner_step _ _ _ _ _ First10Slot2Horner28 First10Slot2Cell27
def First10Slot2Tail26 : List WideExact := (word 1859407999 1101766037 585567929 857937158 0 0 0 0) :: First10Slot2Tail27
theorem First10Slot2Horner26 : horner PinnedGamma First10Slot2Tail26 = (word 1921167286 1843662176 493858502 827101395 2032969537 229800736 533135809 1127811538) := by
  rw [First10Slot2Tail26]
  exact horner_step _ _ _ _ _ First10Slot2Horner27 First10Slot2Cell26
def First10Slot2Tail25 : List WideExact := (word 1739747023 0 0 0 0 0 0 0) :: First10Slot2Tail26
theorem First10Slot2Horner25 : horner PinnedGamma First10Slot2Tail25 = (word 225910779 1574848193 500577864 809198434 909549306 68177767 1230503853 1060935842) := by
  rw [First10Slot2Tail25]
  exact horner_step _ _ _ _ _ First10Slot2Horner26 First10Slot2Cell25
def First10Slot2Tail24 : List WideExact := (word 396806107 0 0 0 0 0 0 0) :: First10Slot2Tail25
theorem First10Slot2Horner24 : horner PinnedGamma First10Slot2Tail24 = (word 775190919 308838403 802361921 324222771 537940148 1124425220 2098019888 1675632849) := by
  rw [First10Slot2Tail24]
  exact horner_step _ _ _ _ _ First10Slot2Horner25 First10Slot2Cell24
def First10Slot2Tail23 : List WideExact := (word 1894774347 0 0 0 0 0 0 0) :: First10Slot2Tail24
theorem First10Slot2Horner23 : horner PinnedGamma First10Slot2Tail23 = (word 953042643 530257153 1693415687 1817237189 944921530 1418059438 179405670 111021062) := by
  rw [First10Slot2Tail23]
  exact horner_step _ _ _ _ _ First10Slot2Horner24 First10Slot2Cell23
def First10Slot2Tail22 : List WideExact := (word 481793867 0 0 0 0 0 0 0) :: First10Slot2Tail23
theorem First10Slot2Horner22 : horner PinnedGamma First10Slot2Tail22 = (word 2022702957 625146410 144021881 228515109 3237512 704290335 1020935487 525596469) := by
  rw [First10Slot2Tail22]
  exact horner_step _ _ _ _ _ First10Slot2Horner23 First10Slot2Cell22
def First10Slot2Tail21 : List WideExact := (word 1219755612 0 0 0 0 0 0 0) :: First10Slot2Tail22
theorem First10Slot2Horner21 : horner PinnedGamma First10Slot2Tail21 = (word 1480214635 1659447098 1827356526 796309950 1154931559 639498012 756824391 552430262) := by
  rw [First10Slot2Tail21]
  exact horner_step _ _ _ _ _ First10Slot2Horner22 First10Slot2Cell21
def First10Slot2Tail20 : List WideExact := (word 1231996670 0 0 0 0 0 0 0) :: First10Slot2Tail21
theorem First10Slot2Horner20 : horner PinnedGamma First10Slot2Tail20 = (word 349610403 453865151 1342805563 660262289 102477261 792272357 1850913912 675098791) := by
  rw [First10Slot2Tail20]
  exact horner_step _ _ _ _ _ First10Slot2Horner21 First10Slot2Cell20
def First10Slot2Tail19 : List WideExact := (word 1205695459 0 0 0 0 0 0 0) :: First10Slot2Tail20
theorem First10Slot2Horner19 : horner PinnedGamma First10Slot2Tail19 = (word 2095673581 748310475 1413700914 2125971165 1148264136 234823099 430556520 1577270226) := by
  rw [First10Slot2Tail19]
  exact horner_step _ _ _ _ _ First10Slot2Horner20 First10Slot2Cell19
def First10Slot2Tail18 : List WideExact := (word 192887474 0 0 0 0 0 0 0) :: First10Slot2Tail19
theorem First10Slot2Horner18 : horner PinnedGamma First10Slot2Tail18 = (word 461336290 2130728283 1388245307 1085194611 251389268 1040610578 2055464011 2025884325) := by
  rw [First10Slot2Tail18]
  exact horner_step _ _ _ _ _ First10Slot2Horner19 First10Slot2Cell18
def First10Slot2Tail17 : List WideExact := (word 1813211449 0 0 0 0 0 0 0) :: First10Slot2Tail18
theorem First10Slot2Horner17 : horner PinnedGamma First10Slot2Tail17 = (word 699653536 1732091690 2006977975 1433372006 658501970 990447858 853809405 1030339854) := by
  rw [First10Slot2Tail17]
  exact horner_step _ _ _ _ _ First10Slot2Horner18 First10Slot2Cell17
def First10Slot2Tail16 : List WideExact := (word 2092119141 0 0 0 0 0 0 0) :: First10Slot2Tail17
theorem First10Slot2Horner16 : horner PinnedGamma First10Slot2Tail16 = (word 416207595 231378731 1562747116 1272097162 1816658104 527305909 660865702 256449890) := by
  rw [First10Slot2Tail16]
  exact horner_step _ _ _ _ _ First10Slot2Horner17 First10Slot2Cell16
def First10Slot2Tail15 : List WideExact := (word 1419849410 0 0 0 0 0 0 0) :: First10Slot2Tail16
theorem First10Slot2Horner15 : horner PinnedGamma First10Slot2Tail15 = (word 523992973 464293901 307807194 1416977716 1720680240 361776953 2111908486 41457608) := by
  rw [First10Slot2Tail15]
  exact horner_step _ _ _ _ _ First10Slot2Horner16 First10Slot2Cell15
def First10Slot2Tail14 : List WideExact := (word 1809473274 0 0 0 0 0 0 0) :: First10Slot2Tail15
theorem First10Slot2Horner14 : horner PinnedGamma First10Slot2Tail14 = (word 1677155974 1239085899 1492687624 871399215 1656811914 521278613 131567683 1455626072) := by
  rw [First10Slot2Tail14]
  exact horner_step _ _ _ _ _ First10Slot2Horner15 First10Slot2Cell14
def First10Slot2Tail13 : List WideExact := (word 1758604915 0 0 0 0 0 0 0) :: First10Slot2Tail14
theorem First10Slot2Horner13 : horner PinnedGamma First10Slot2Tail13 = (word 193599166 1363797821 615345720 563014610 2129317432 42172554 744441931 1041500706) := by
  rw [First10Slot2Tail13]
  exact horner_step _ _ _ _ _ First10Slot2Horner14 First10Slot2Cell13
def First10Slot2Tail12 : List WideExact := (word 705479849 0 0 0 0 0 0 0) :: First10Slot2Tail13
theorem First10Slot2Horner12 : horner PinnedGamma First10Slot2Tail12 = (word 1751368529 1495341989 1383149014 1154746690 732910494 206211306 379393057 1070807466) := by
  rw [First10Slot2Tail12]
  exact horner_step _ _ _ _ _ First10Slot2Horner13 First10Slot2Cell12
def First10Slot2Tail11 : List WideExact := (word 2092082407 0 0 0 0 0 0 0) :: First10Slot2Tail12
theorem First10Slot2Horner11 : horner PinnedGamma First10Slot2Tail11 = (word 1108646235 859836687 1517156634 1216884364 1625893226 1505299015 2021632319 1893960082) := by
  rw [First10Slot2Tail11]
  exact horner_step _ _ _ _ _ First10Slot2Horner12 First10Slot2Cell11
def First10Slot2Tail10 : List WideExact := (word 977536424 0 0 0 0 0 0 0) :: First10Slot2Tail11
theorem First10Slot2Horner10 : horner PinnedGamma First10Slot2Tail10 = (word 1506280968 1589213683 1321210183 377975364 164210691 317025403 1432089229 1396065438) := by
  rw [First10Slot2Tail10]
  exact horner_step _ _ _ _ _ First10Slot2Horner11 First10Slot2Cell10
def First10Slot2Tail9 : List WideExact := (word 1175839095 0 0 0 0 0 0 0) :: First10Slot2Tail10
theorem First10Slot2Horner9 : horner PinnedGamma First10Slot2Tail9 = (word 1938329421 1489517112 976751024 1114723036 209266946 2019147459 1444389482 1012056465) := by
  rw [First10Slot2Tail9]
  exact horner_step _ _ _ _ _ First10Slot2Horner10 First10Slot2Cell9
def First10Slot2Tail8 : List WideExact := (word 1478311474 0 0 0 0 0 0 0) :: First10Slot2Tail9
theorem First10Slot2Horner8 : horner PinnedGamma First10Slot2Tail8 = (word 1165557068 1233553283 1211570169 1370765486 1883087034 925506434 585141829 1294893549) := by
  rw [First10Slot2Tail8]
  exact horner_step _ _ _ _ _ First10Slot2Horner9 First10Slot2Cell8
def First10Slot2Tail7 : List WideExact := (word 1030125 0 0 0 0 0 0 0) :: First10Slot2Tail8
theorem First10Slot2Horner7 : horner PinnedGamma First10Slot2Tail7 = (word 1836205155 226150047 2012631895 1070360367 194437395 420591034 1361028781 1041937688) := by
  rw [First10Slot2Tail7]
  exact horner_step _ _ _ _ _ First10Slot2Horner8 First10Slot2Cell7
def First10Slot2Tail6 : List WideExact := (word 1555186295 0 0 0 0 0 0 0) :: First10Slot2Tail7
theorem First10Slot2Horner6 : horner PinnedGamma First10Slot2Tail6 = (word 312901651 1517441417 51877851 1408599561 1336395202 1403592131 1234071587 581380261) := by
  rw [First10Slot2Tail6]
  exact horner_step _ _ _ _ _ First10Slot2Horner7 First10Slot2Cell6
def First10Slot2Tail5 : List WideExact := (word 713433581 0 0 0 0 0 0 0) :: First10Slot2Tail6
theorem First10Slot2Horner5 : horner PinnedGamma First10Slot2Tail5 = (word 1266601324 975506863 1554429960 1386738749 881851529 517466805 1101202417 1991992558) := by
  rw [First10Slot2Tail5]
  exact horner_step _ _ _ _ _ First10Slot2Horner6 First10Slot2Cell5
def First10Slot2Tail4 : List WideExact := (word 1608152433 0 0 0 0 0 0 0) :: First10Slot2Tail5
theorem First10Slot2Horner4 : horner PinnedGamma First10Slot2Tail4 = (word 1256984640 1572365458 1299802833 426039148 1895958111 633141877 1456964400 1057271250) := by
  rw [First10Slot2Tail4]
  exact horner_step _ _ _ _ _ First10Slot2Horner5 First10Slot2Cell4
def First10Slot2Tail3 : List WideExact := (word 1993907286 0 0 0 0 0 0 0) :: First10Slot2Tail4
theorem First10Slot2Horner3 : horner PinnedGamma First10Slot2Tail3 = (word 58526478 55996692 1615047568 1488724802 1211902635 1750886327 1851211708 132989886) := by
  rw [First10Slot2Tail3]
  exact horner_step _ _ _ _ _ First10Slot2Horner4 First10Slot2Cell3
def First10Slot2Tail2 : List WideExact := (word 1620625228 0 0 0 0 0 0 0) :: First10Slot2Tail3
theorem First10Slot2Horner2 : horner PinnedGamma First10Slot2Tail2 = (word 1776796034 994486996 315983770 727164857 1649229636 704021024 440865255 2127553811) := by
  rw [First10Slot2Tail2]
  exact horner_step _ _ _ _ _ First10Slot2Horner3 First10Slot2Cell2
def First10Slot2Tail1 : List WideExact := (word 1362591586 0 0 0 0 0 0 0) :: First10Slot2Tail2
theorem First10Slot2Horner1 : horner PinnedGamma First10Slot2Tail1 = (word 56827999 1936860944 1448986959 880261242 390127901 976329435 1448649542 97892958) := by
  rw [First10Slot2Tail1]
  exact horner_step _ _ _ _ _ First10Slot2Horner2 First10Slot2Cell1
def First10Slot2Tail0 : List WideExact := (word 1313584019 0 0 0 0 0 0 0) :: First10Slot2Tail1
theorem First10Slot2Horner0 : horner PinnedGamma First10Slot2Tail0 = (word 660287831 527597987 2126796236 1367904519 982478640 353100823 1726416352 1080857450) := by
  rw [First10Slot2Tail0]
  exact horner_step _ _ _ _ _ First10Slot2Horner1 First10Slot2Cell0
theorem First10Slot2Spine : List.ofFn First10Slot2 = First10Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First10Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨3649,by omega⟩ : Fin 262144) 2) = (word 660287831 527597987 2126796236 1367904519 982478640 353100823 1726416352 1080857450) := by
  rw [first_batched_horner,First10Word2,First10Slot2Spine,First10Slot2Horner0]
#print axioms First10Slot2Actual
end AspisRefine.PinnedArithmetic
