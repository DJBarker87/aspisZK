import AspisPinnedFirst09Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First09Slot0Cell28 : (word 827883603 960877199 1167319891 253197451 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 827883603 960877199 1167319891 253197451 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First09Slot0Cell27 : (word 576693516 2104250200 1352162124 1170466242 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 827883603 960877199 1167319891 253197451 0 0 0 0) = (word 1242664582 1341768282 385321642 622535918 291486900 1453980423 206314436 1021622451) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2202448762770569104) 1242664582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6684676566463563394) 1341768282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1874859047915478508) 385321642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3684442821971384954) 622535918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (964618778004010334) 291486900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5421934537652097422) 1453980423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2169986647306890508) 206314436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3415356427694843788) 1021622451 2147483647).mpr (by norm_num)
theorem First09Slot0Cell26 : (word 544870559 790671743 145762146 141680409 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1242664582 1341768282 385321642 622535918 291486900 1453980423 206314436 1021622451) = (word 1315484957 203229435 2083017327 1476612334 808078741 1993524756 2097352256 369989668) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7518444112025585845) 1315484957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11336348478003965751) 203229435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2319823715156907726) 2083017327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9331169036589162323) 1476612334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4072277375051525381) 808078741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11338939588465574685) 1993524756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1320833999950830258) 2097352256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7656549302445705750) 369989668 2147483647).mpr (by norm_num)
theorem First09Slot0Cell25 : (word 210638712 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1315484957 203229435 2083017327 1476612334 808078741 1993524756 2097352256 369989668) = (word 1603286430 1260879028 1086679827 920840717 889390223 179668543 1546751913 1155356717) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2429903990433952770) 1603286430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27243784900022419619) 1260879028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3642943362382217139) 1086679827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14507491798042606640) 920840717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5159610325750630412) 889390223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18954892958796277963) 179668543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4919248748156564048) 1546751913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13338217560570043331) 1155356717 2147483647).mpr (by norm_num)
theorem First09Slot0Cell24 : (word 698461779 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1603286430 1260879028 1086679827 920840717 889390223 179668543 1546751913 1155356717) = (word 1775840484 1088886415 1987283838 224930584 521057553 306885628 1493520070 735863240) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-929385948043224042) 1775840484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21629945018728650177) 1088886415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3408730509601607377) 1987283838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11185045376635085841) 224930584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1643812135021492278) 521057553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16898363082689256598) 306885628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3832964986597176340) 1493520070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9258487750315925162) 735863240 2147483647).mpr (by norm_num)
theorem First09Slot0Cell23 : (word 817631593 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1775840484 1088886415 1987283838 224930584 521057553 306885628 1493520070 735863240) = (word 644518662 1431450134 424340011 336587494 523345056 294771164 937441452 763537170) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5454362779010399980) 644518662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21203380785965374746) 1431450134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5367697275169481139) 424340011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10048111469669370522) 336587494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5021795332557610016) 523345056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16263243804086930867) 294771164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6535187222914460764) 937441452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8436016732759205381) 763537170 2147483647).mpr (by norm_num)
theorem First09Slot0Cell22 : (word 2017588415 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 644518662 1431450134 424340011 336587494 523345056 294771164 937441452 763537170) = (word 1087687474 1163646358 1894924202 1698063940 1380046888 1947992875 282664320 65718529) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2021191238586320731) 1087687474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12736824203426611537) 1163646358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (360953728354583721) 1894924202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7487555517714538014) 1698063940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-991845280531262409) 1380046888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10886061785068463137) 1947992875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1398897921264802049) 282664320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5509701890121531301) 65718529 2147483647).mpr (by norm_num)
theorem First09Slot0Cell21 : (word 1685348084 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1087687474 1163646358 1894924202 1698063940 1380046888 1947992875 282664320 65718529) = (word 1221464175 536217532 1138018035 255206014 816426548 326163546 1190282802 1115989901) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2305789072866693548) 1221464175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18977891577004294154) 536217532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1847877847231418554) 1138018035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13549671413872455106) 255206014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (233210104188542847) 816426548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13902276982408953299) 326163546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2323019352338086556) 1190282802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12566579340591611106) 1115989901 2147483647).mpr (by norm_num)
theorem First09Slot0Cell20 : (word 1533323050 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1221464175 536217532 1138018035 255206014 816426548 326163546 1190282802 1115989901) = (word 2035846085 1941650084 915650479 1402378832 455321049 404979629 1874382660 450637672) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (580256051312301098) 2035846085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16989805364669802164) 1941650084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3413110432424532985) 915650479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8337580828958426913) 1402378832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2196036706525765209) 455321049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13038713953364860198) 404979629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4312175434525111768) 1874382660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7085606988611185503) 450637672 2147483647).mpr (by norm_num)
theorem First09Slot0Cell19 : (word 1462994848 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2035846085 1941650084 915650479 1402378832 455321049 404979629 1874382660 450637672) = (word 1210740876 1776518042 1714519285 2014141078 832625394 547628571 1386572020 288691711) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (679001656428451771) 1210740876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22912133169893540899) 1776518042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3085640379161948622) 1714519285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12821773346625367226) 2014141078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2935157257012858623) 832625394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18583477995898968201) 547628571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2880638372960878151) 1386572020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9951770259385844055) 288691711 2147483647).mpr (by norm_num)
theorem First09Slot0Cell18 : (word 1267460654 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1210740876 1776518042 1714519285 2014141078 832625394 547628571 1386572020 288691711) = (word 301369697 1145502833 2095216441 1167132789 1683733410 307926567 1879703247 1799499970) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-802780662414269722) 301369697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24018512215153914167) 1145502833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2783732055259667485) 2095216441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13250131558805614476) 1167132789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1116633473115591470) 1683733410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17325865733937620982) 307926567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2989003535755237645) 1879703247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11895997323044719533) 1799499970 2147483647).mpr (by norm_num)
theorem First09Slot0Cell17 : (word 2095467881 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 301369697 1145502833 2095216441 1167132789 1683733410 307926567 1879703247 1799499970) = (word 1220378302 902092560 846325989 2075993891 188095527 207571614 118437547 1794697439) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2987964775487749373) 1220378302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29214735256904902958) 902092560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3274878466923462570) 846325989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13709528434076096558) 2075993891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-685942498270378422) 188095527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20062605950690125560) 207571614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5709144524741758277) 118437547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12778175030325314531) 1794697439 2147483647).mpr (by norm_num)
theorem First09Slot0Cell16 : (word 1822353660 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1220378302 902092560 846325989 2075993891 188095527 207571614 118437547 1794697439) = (word 445520577 7360223 934156574 851121622 728306791 1159016962 86907523 180809056) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13411503726220504594) 445520577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15827711605969364778) 7360223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2183464287894729850) 934156574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8915130760525596018) 851121622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7297653070380005884) 728306791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12337661737097811465) 1159016962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2278110689851011656) 86907523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9878438054272198457) 180809056 2147483647).mpr (by norm_num)
theorem First09Slot0Cell15 : (word 1578041179 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 445520577 7360223 934156574 851121622 728306791 1159016962 86907523 180809056) = (word 387896238 17972961 1154182855 168680855 1604774574 692294566 1619568369 625157565) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2000411219002615170) 387896238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8913504272758078733) 17972961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (760765951622634899) 1154182855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6234228066307343051) 168680855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (46783587837181909) 1604774574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6050297838369611773) 692294566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1009385766750816494) 1619568369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6298859024514224106) 625157565 2147483647).mpr (by norm_num)
theorem First09Slot0Cell14 : (word 593984408 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 387896238 17972961 1154182855 168680855 1604774574 692294566 1619568369 625157565) = (word 1872625586 814291696 1988023798 588465129 1160348387 1368957549 932590918 612672298) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4039748358451878973) 1872625586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18038494432363144370) 814291696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4895831238291217617) 1988023798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8805526276559092970) 588465129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4945314612219670530) 1160348387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12124514669558941366) 1368957549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6077682028237925904) 932590918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7190636958646802106) 612672298 2147483647).mpr (by norm_num)
theorem First09Slot0Cell13 : (word 598517798 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1872625586 814291696 1988023798 588465129 1160348387 1368957549 932590918 612672298) = (word 710845616 668056848 736823422 965680336 848512915 416757910 2011375626 1895220752) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2691052185146200391) 710845616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20672977067699562194) 668056848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4753509560801251576) 736823422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12324260876306479325) 965680336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4127147754994934154) 848512915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16000065858600692306) 416757910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5572803027564626530) 2011375626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10699082879247398828) 1895220752 2147483647).mpr (by norm_num)
theorem First09Slot0Cell12 : (word 1321467057 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 710845616 668056848 736823422 965680336 848512915 416757910 2011375626 1895220752) = (word 1215943809 748913912 494391095 1410611508 1810341165 1904094976 84147968 1107390629) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5709978865901393008) 1215943809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23392020189725931545) 748913912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (773853227408769125) 494391095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11087076143052476205) 1410611508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1413380615459157621) 1810341165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17418908155337074082) 1904094976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2383562526615651333) 84147968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9742051394547613794) 1107390629 2147483647).mpr (by norm_num)
theorem First09Slot0Cell11 : (word 392013892 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1215943809 748913912 494391095 1410611508 1810341165 1904094976 84147968 1107390629) = (word 1430115830 192351419 351259975 1536912103 1819831064 1140351358 1775185909 795270321) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9473353118496452887) 1430115830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15256148819789060013) 192351419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-200245258376797880) 351259975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12697003818260481918) 1536912103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3252271459376221588) 1819831064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12762093830308642826) 1140351358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-242380490277296255) 1775185909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11136436550132152475) 795270321 2147483647).mpr (by norm_num)
theorem First09Slot0Cell10 : (word 486026816 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1430115830 192351419 351259975 1536912103 1819831064 1140351358 1775185909 795270321) = (word 2138690537 951191004 1671095047 1342117949 209429916 597399298 884174686 1697624889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2311628064953274657) 2138690537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21668552436647047826) 951191004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3782639854263573815) 1671095047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12924038396271675222) 1342117949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3456796176153158142) 209429916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15926810643211799348) 597399298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2991799034482093216) 884174686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10639489840625849328) 1697624889 2147483647).mpr (by norm_num)
theorem First09Slot0Cell9 : (word 1645963748 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2138690537 951191004 1671095047 1342117949 209429916 597399298 884174686 1697624889) = (word 860177487 801989123 808251282 1777167812 1930506505 1155647462 1360832552 1903925017) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5856976559288248675) 860177487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21949040972906631436) 801989123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1415039998019139791) 808251282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11512812695525128566) 1777167812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1617878673372157644) 1930506505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17457023964245797447) 1155647462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2026614650855797141) 1360832552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11292736859962859112) 1903925017 2147483647).mpr (by norm_num)
theorem First09Slot0Cell8 : (word 1946657582 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 860177487 801989123 808251282 1777167812 1930506505 1155647462 1360832552 1903925017) = (word 1460304831 1897007002 15518748 221626921 1656569446 682169192 2092636743 524286242) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10072301299197903593) 1460304831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25043299759522754225) 1897007002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (691576554965883311) 15518748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14776008194024531921) 221626921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3277246372231546156) 1656569446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18578445707409180548) 682169192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1505626187440913459) 2092636743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13335585309775950017) 524286242 2147483647).mpr (by norm_num)
theorem First09Slot0Cell7 : (word 1354959642 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1460304831 1897007002 15518748 221626921 1656569446 682169192 2092636743 524286242) = (word 1913883319 1214201146 1152414221 1353261959 592513508 1603675922 866400849 322756513) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2821507095587948341) 1913883319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19997155643035674367) 1214201146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4083882367902988108) 1152414221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12691527408359467430) 1353261959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4523981496238749564) 592513508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17277724082490083849) 1603675922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4432157831661083183) 866400849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7676003414738704064) 322756513 2147483647).mpr (by norm_num)
theorem First09Slot0Cell6 : (word 22757098 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1913883319 1214201146 1152414221 1353261959 592513508 1603675922 866400849 322756513) = (word 623378685 193987526 342694763 448868418 2126449626 1957303919 769160840 1529682221) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1849941564369886952) 623378685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18405626593208970245) 193987526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1520294703738307446) 342694763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12550715092245085821) 448868418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1357960551867492352) 2126449626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15215063218106699688) 1957303919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1528438230589653398) 769160840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10682641076213014080) 1529682221 2147483647).mpr (by norm_num)
theorem First09Slot0Cell5 : (word 15348177 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 623378685 193987526 342694763 448868418 2126449626 1957303919 769160840 1529682221) = (word 526995440 1901523647 1939586855 1345743097 176434944 993463561 375886535 1903784218) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7050970363477526446) 526995440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16363119325188193811) 1901523647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519936697315450832) 1939586855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11933430969035278460) 1345743097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1637795933117125517) 176434944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13199498440458565947) 993463561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1817671204051631646) 375886535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9803606714130276446) 1903784218 2147483647).mpr (by norm_num)
theorem First09Slot0Cell4 : (word 891874541 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 526995440 1901523647 1939586855 1345743097 176434944 993463561 375886535 1903784218) = (word 149189420 733564754 20355699 150063215 2138919819 1559208307 430212728 1684934113) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11313491194288823352) 149189420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21058833231491189966) 733564754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3263930978823947695) 20355699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11973964094611498654) 150063215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8442474322704943389) 2138919819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16576544032165475199) 1559208307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-329335480333592520) 430212728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12154933668360490580) 1684934113 2147483647).mpr (by norm_num)
theorem First09Slot0Cell3 : (word 1777761211 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 149189420 733564754 20355699 150063215 2138919819 1559208307 430212728 1684934113) = (word 34351404 505589656 1843027607 746537701 973082174 643064901 1156125539 1648415649) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8897759307005523181) 34351404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13136405340357060984) 505589656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-888367835644782010) 1843027607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10502638463562385104) 746537701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4271167655185185036) 973082174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11390856544027114729) 643064901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (816166494231715119) 1156125539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8150613124710874296) 1648415649 2147483647).mpr (by norm_num)
theorem First09Slot0Cell2 : (word 613368148 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 34351404 505589656 1843027607 746537701 973082174 643064901 1156125539 1648415649) = (word 1116646724 908285155 1257544939 930529774 1452900517 865336155 658486514 568938076) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4267194599841273080) 1116646724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21286087868963656856) 908285155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (969905374755358034) 1257544939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9863621467977122558) 930529774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2261380431517740111) 1452900517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14484071379987625724) 865336155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3600245943180618681) 658486514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10004763060788080732) 568938076 2147483647).mpr (by norm_num)
theorem First09Slot0Cell1 : (word 1072723908 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1116646724 908285155 1257544939 930529774 1452900517 865336155 658486514 568938076) = (word 796480157 577153762 1881354632 1313125471 1235969647 1532693358 1499459026 1334758299) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-701035970510816354) 796480157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16870168117323033044) 577153762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3304910657394598929) 1881354632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10565491743506325207) 1313125471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1474174570587013763) 1235969647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12668916858162313703) 1532693358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3545661127372733901) 1499459026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9134259614391990823) 1334758299 2147483647).mpr (by norm_num)
theorem First09Slot0Cell0 : (word 1708904764 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 796480157 577153762 1881354632 1313125471 1235969647 1532693358 1499459026 1334758299) = (word 1155717355 1780671205 1795900819 1106280313 1971981130 394405526 593189843 1702052509) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3841355037200527096) 1155717355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25819683271812776090) 1780671205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1730094457967490583) 1795900819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13969984275688311321) 1106280313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-197447319639753248) 1971981130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18358110762497994144) 394405526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3681351063965649215) 593189843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13182269300126358127) 1702052509 2147483647).mpr (by norm_num)
def First09Slot0Tail29 : List WideExact := []
theorem First09Slot0Horner29 : horner PinnedGamma First09Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First09Slot0Tail28 : List WideExact := (word 827883603 960877199 1167319891 253197451 0 0 0 0) :: First09Slot0Tail29
theorem First09Slot0Horner28 : horner PinnedGamma First09Slot0Tail28 = (word 827883603 960877199 1167319891 253197451 0 0 0 0) := by
  rw [First09Slot0Tail28]
  exact horner_step _ _ _ _ _ First09Slot0Horner29 First09Slot0Cell28
def First09Slot0Tail27 : List WideExact := (word 576693516 2104250200 1352162124 1170466242 0 0 0 0) :: First09Slot0Tail28
theorem First09Slot0Horner27 : horner PinnedGamma First09Slot0Tail27 = (word 1242664582 1341768282 385321642 622535918 291486900 1453980423 206314436 1021622451) := by
  rw [First09Slot0Tail27]
  exact horner_step _ _ _ _ _ First09Slot0Horner28 First09Slot0Cell27
def First09Slot0Tail26 : List WideExact := (word 544870559 790671743 145762146 141680409 0 0 0 0) :: First09Slot0Tail27
theorem First09Slot0Horner26 : horner PinnedGamma First09Slot0Tail26 = (word 1315484957 203229435 2083017327 1476612334 808078741 1993524756 2097352256 369989668) := by
  rw [First09Slot0Tail26]
  exact horner_step _ _ _ _ _ First09Slot0Horner27 First09Slot0Cell26
def First09Slot0Tail25 : List WideExact := (word 210638712 0 0 0 0 0 0 0) :: First09Slot0Tail26
theorem First09Slot0Horner25 : horner PinnedGamma First09Slot0Tail25 = (word 1603286430 1260879028 1086679827 920840717 889390223 179668543 1546751913 1155356717) := by
  rw [First09Slot0Tail25]
  exact horner_step _ _ _ _ _ First09Slot0Horner26 First09Slot0Cell25
def First09Slot0Tail24 : List WideExact := (word 698461779 0 0 0 0 0 0 0) :: First09Slot0Tail25
theorem First09Slot0Horner24 : horner PinnedGamma First09Slot0Tail24 = (word 1775840484 1088886415 1987283838 224930584 521057553 306885628 1493520070 735863240) := by
  rw [First09Slot0Tail24]
  exact horner_step _ _ _ _ _ First09Slot0Horner25 First09Slot0Cell24
def First09Slot0Tail23 : List WideExact := (word 817631593 0 0 0 0 0 0 0) :: First09Slot0Tail24
theorem First09Slot0Horner23 : horner PinnedGamma First09Slot0Tail23 = (word 644518662 1431450134 424340011 336587494 523345056 294771164 937441452 763537170) := by
  rw [First09Slot0Tail23]
  exact horner_step _ _ _ _ _ First09Slot0Horner24 First09Slot0Cell23
def First09Slot0Tail22 : List WideExact := (word 2017588415 0 0 0 0 0 0 0) :: First09Slot0Tail23
theorem First09Slot0Horner22 : horner PinnedGamma First09Slot0Tail22 = (word 1087687474 1163646358 1894924202 1698063940 1380046888 1947992875 282664320 65718529) := by
  rw [First09Slot0Tail22]
  exact horner_step _ _ _ _ _ First09Slot0Horner23 First09Slot0Cell22
def First09Slot0Tail21 : List WideExact := (word 1685348084 0 0 0 0 0 0 0) :: First09Slot0Tail22
theorem First09Slot0Horner21 : horner PinnedGamma First09Slot0Tail21 = (word 1221464175 536217532 1138018035 255206014 816426548 326163546 1190282802 1115989901) := by
  rw [First09Slot0Tail21]
  exact horner_step _ _ _ _ _ First09Slot0Horner22 First09Slot0Cell21
def First09Slot0Tail20 : List WideExact := (word 1533323050 0 0 0 0 0 0 0) :: First09Slot0Tail21
theorem First09Slot0Horner20 : horner PinnedGamma First09Slot0Tail20 = (word 2035846085 1941650084 915650479 1402378832 455321049 404979629 1874382660 450637672) := by
  rw [First09Slot0Tail20]
  exact horner_step _ _ _ _ _ First09Slot0Horner21 First09Slot0Cell20
def First09Slot0Tail19 : List WideExact := (word 1462994848 0 0 0 0 0 0 0) :: First09Slot0Tail20
theorem First09Slot0Horner19 : horner PinnedGamma First09Slot0Tail19 = (word 1210740876 1776518042 1714519285 2014141078 832625394 547628571 1386572020 288691711) := by
  rw [First09Slot0Tail19]
  exact horner_step _ _ _ _ _ First09Slot0Horner20 First09Slot0Cell19
def First09Slot0Tail18 : List WideExact := (word 1267460654 0 0 0 0 0 0 0) :: First09Slot0Tail19
theorem First09Slot0Horner18 : horner PinnedGamma First09Slot0Tail18 = (word 301369697 1145502833 2095216441 1167132789 1683733410 307926567 1879703247 1799499970) := by
  rw [First09Slot0Tail18]
  exact horner_step _ _ _ _ _ First09Slot0Horner19 First09Slot0Cell18
def First09Slot0Tail17 : List WideExact := (word 2095467881 0 0 0 0 0 0 0) :: First09Slot0Tail18
theorem First09Slot0Horner17 : horner PinnedGamma First09Slot0Tail17 = (word 1220378302 902092560 846325989 2075993891 188095527 207571614 118437547 1794697439) := by
  rw [First09Slot0Tail17]
  exact horner_step _ _ _ _ _ First09Slot0Horner18 First09Slot0Cell17
def First09Slot0Tail16 : List WideExact := (word 1822353660 0 0 0 0 0 0 0) :: First09Slot0Tail17
theorem First09Slot0Horner16 : horner PinnedGamma First09Slot0Tail16 = (word 445520577 7360223 934156574 851121622 728306791 1159016962 86907523 180809056) := by
  rw [First09Slot0Tail16]
  exact horner_step _ _ _ _ _ First09Slot0Horner17 First09Slot0Cell16
def First09Slot0Tail15 : List WideExact := (word 1578041179 0 0 0 0 0 0 0) :: First09Slot0Tail16
theorem First09Slot0Horner15 : horner PinnedGamma First09Slot0Tail15 = (word 387896238 17972961 1154182855 168680855 1604774574 692294566 1619568369 625157565) := by
  rw [First09Slot0Tail15]
  exact horner_step _ _ _ _ _ First09Slot0Horner16 First09Slot0Cell15
def First09Slot0Tail14 : List WideExact := (word 593984408 0 0 0 0 0 0 0) :: First09Slot0Tail15
theorem First09Slot0Horner14 : horner PinnedGamma First09Slot0Tail14 = (word 1872625586 814291696 1988023798 588465129 1160348387 1368957549 932590918 612672298) := by
  rw [First09Slot0Tail14]
  exact horner_step _ _ _ _ _ First09Slot0Horner15 First09Slot0Cell14
def First09Slot0Tail13 : List WideExact := (word 598517798 0 0 0 0 0 0 0) :: First09Slot0Tail14
theorem First09Slot0Horner13 : horner PinnedGamma First09Slot0Tail13 = (word 710845616 668056848 736823422 965680336 848512915 416757910 2011375626 1895220752) := by
  rw [First09Slot0Tail13]
  exact horner_step _ _ _ _ _ First09Slot0Horner14 First09Slot0Cell13
def First09Slot0Tail12 : List WideExact := (word 1321467057 0 0 0 0 0 0 0) :: First09Slot0Tail13
theorem First09Slot0Horner12 : horner PinnedGamma First09Slot0Tail12 = (word 1215943809 748913912 494391095 1410611508 1810341165 1904094976 84147968 1107390629) := by
  rw [First09Slot0Tail12]
  exact horner_step _ _ _ _ _ First09Slot0Horner13 First09Slot0Cell12
def First09Slot0Tail11 : List WideExact := (word 392013892 0 0 0 0 0 0 0) :: First09Slot0Tail12
theorem First09Slot0Horner11 : horner PinnedGamma First09Slot0Tail11 = (word 1430115830 192351419 351259975 1536912103 1819831064 1140351358 1775185909 795270321) := by
  rw [First09Slot0Tail11]
  exact horner_step _ _ _ _ _ First09Slot0Horner12 First09Slot0Cell11
def First09Slot0Tail10 : List WideExact := (word 486026816 0 0 0 0 0 0 0) :: First09Slot0Tail11
theorem First09Slot0Horner10 : horner PinnedGamma First09Slot0Tail10 = (word 2138690537 951191004 1671095047 1342117949 209429916 597399298 884174686 1697624889) := by
  rw [First09Slot0Tail10]
  exact horner_step _ _ _ _ _ First09Slot0Horner11 First09Slot0Cell10
def First09Slot0Tail9 : List WideExact := (word 1645963748 0 0 0 0 0 0 0) :: First09Slot0Tail10
theorem First09Slot0Horner9 : horner PinnedGamma First09Slot0Tail9 = (word 860177487 801989123 808251282 1777167812 1930506505 1155647462 1360832552 1903925017) := by
  rw [First09Slot0Tail9]
  exact horner_step _ _ _ _ _ First09Slot0Horner10 First09Slot0Cell9
def First09Slot0Tail8 : List WideExact := (word 1946657582 0 0 0 0 0 0 0) :: First09Slot0Tail9
theorem First09Slot0Horner8 : horner PinnedGamma First09Slot0Tail8 = (word 1460304831 1897007002 15518748 221626921 1656569446 682169192 2092636743 524286242) := by
  rw [First09Slot0Tail8]
  exact horner_step _ _ _ _ _ First09Slot0Horner9 First09Slot0Cell8
def First09Slot0Tail7 : List WideExact := (word 1354959642 0 0 0 0 0 0 0) :: First09Slot0Tail8
theorem First09Slot0Horner7 : horner PinnedGamma First09Slot0Tail7 = (word 1913883319 1214201146 1152414221 1353261959 592513508 1603675922 866400849 322756513) := by
  rw [First09Slot0Tail7]
  exact horner_step _ _ _ _ _ First09Slot0Horner8 First09Slot0Cell7
def First09Slot0Tail6 : List WideExact := (word 22757098 0 0 0 0 0 0 0) :: First09Slot0Tail7
theorem First09Slot0Horner6 : horner PinnedGamma First09Slot0Tail6 = (word 623378685 193987526 342694763 448868418 2126449626 1957303919 769160840 1529682221) := by
  rw [First09Slot0Tail6]
  exact horner_step _ _ _ _ _ First09Slot0Horner7 First09Slot0Cell6
def First09Slot0Tail5 : List WideExact := (word 15348177 0 0 0 0 0 0 0) :: First09Slot0Tail6
theorem First09Slot0Horner5 : horner PinnedGamma First09Slot0Tail5 = (word 526995440 1901523647 1939586855 1345743097 176434944 993463561 375886535 1903784218) := by
  rw [First09Slot0Tail5]
  exact horner_step _ _ _ _ _ First09Slot0Horner6 First09Slot0Cell5
def First09Slot0Tail4 : List WideExact := (word 891874541 0 0 0 0 0 0 0) :: First09Slot0Tail5
theorem First09Slot0Horner4 : horner PinnedGamma First09Slot0Tail4 = (word 149189420 733564754 20355699 150063215 2138919819 1559208307 430212728 1684934113) := by
  rw [First09Slot0Tail4]
  exact horner_step _ _ _ _ _ First09Slot0Horner5 First09Slot0Cell4
def First09Slot0Tail3 : List WideExact := (word 1777761211 0 0 0 0 0 0 0) :: First09Slot0Tail4
theorem First09Slot0Horner3 : horner PinnedGamma First09Slot0Tail3 = (word 34351404 505589656 1843027607 746537701 973082174 643064901 1156125539 1648415649) := by
  rw [First09Slot0Tail3]
  exact horner_step _ _ _ _ _ First09Slot0Horner4 First09Slot0Cell3
def First09Slot0Tail2 : List WideExact := (word 613368148 0 0 0 0 0 0 0) :: First09Slot0Tail3
theorem First09Slot0Horner2 : horner PinnedGamma First09Slot0Tail2 = (word 1116646724 908285155 1257544939 930529774 1452900517 865336155 658486514 568938076) := by
  rw [First09Slot0Tail2]
  exact horner_step _ _ _ _ _ First09Slot0Horner3 First09Slot0Cell2
def First09Slot0Tail1 : List WideExact := (word 1072723908 0 0 0 0 0 0 0) :: First09Slot0Tail2
theorem First09Slot0Horner1 : horner PinnedGamma First09Slot0Tail1 = (word 796480157 577153762 1881354632 1313125471 1235969647 1532693358 1499459026 1334758299) := by
  rw [First09Slot0Tail1]
  exact horner_step _ _ _ _ _ First09Slot0Horner2 First09Slot0Cell1
def First09Slot0Tail0 : List WideExact := (word 1708904764 0 0 0 0 0 0 0) :: First09Slot0Tail1
theorem First09Slot0Horner0 : horner PinnedGamma First09Slot0Tail0 = (word 1155717355 1780671205 1795900819 1106280313 1971981130 394405526 593189843 1702052509) := by
  rw [First09Slot0Tail0]
  exact horner_step _ _ _ _ _ First09Slot0Horner1 First09Slot0Cell0
theorem First09Slot0Spine : List.ofFn First09Slot0 = First09Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First09Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨252643,by omega⟩ : Fin 262144) 0) = (word 1155717355 1780671205 1795900819 1106280313 1971981130 394405526 593189843 1702052509) := by
  rw [first_batched_horner,First09Word0,First09Slot0Spine,First09Slot0Horner0]
#print axioms First09Slot0Actual
end AspisRefine.PinnedArithmetic
