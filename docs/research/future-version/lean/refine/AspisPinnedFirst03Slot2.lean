import AspisPinnedFirst03Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First03Slot2Cell28 : (word 2145589463 1888965991 1101181229 1900724085 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 2145589463 1888965991 1101181229 1900724085 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First03Slot2Cell27 : (word 1531714375 1973647976 1570052412 538459207 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2145589463 1888965991 1101181229 1900724085 0 0 0 0) = (word 417130264 310025750 2042012686 656350051 2079565781 2044853743 1608258103 159313798) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2642798776225948143) 417130264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12767438834671321632) 310025750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1681266581365884406) 2042012686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8629363225933892381) 656350051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-536839807664774718) 2079565781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10937811139568610142) 2044853743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8331969723162228) 1608258103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7961247648009608808) 159313798 2147483647).mpr (by norm_num)
theorem First03Slot2Cell26 : (word 1699161832 2128729857 1069409232 1114131511 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 417130264 310025750 2042012686 656350051 2079565781 2044853743 1608258103 159313798) = (word 1371676801 516475468 1758726921 1925281769 1929292952 213517634 639683397 599467765) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4892410279045330444) 1371676801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23598971129118065628) 516475468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5096067357099576963) 1758726921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13771810061745839957) 1925281769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5733697085045886554) 1929292952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15845086243528370501) 213517634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6954054346050716697) 639683397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11800659304299785400) 599467765 2147483647).mpr (by norm_num)
theorem First03Slot2Cell25 : (word 1850280561 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1371676801 516475468 1758726921 1925281769 1929292952 213517634 639683397 599467765) = (word 377387807 1909024467 607440082 862066115 1189970108 46030144 1092192117 2011211419) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-935885905699776085) 377387807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20737916978720777107) 1909024467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5843861165159066440) 607440082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11367933526408957729) 862066115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2559645902476287990) 1189970108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13602408462367813730) 46030144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4708266304814663920) 1092192117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11176583713031601986) 2011211419 2147483647).mpr (by norm_num)
theorem First03Slot2Cell24 : (word 1796564943 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 377387807 1909024467 607440082 862066115 1189970108 46030144 1092192117 2011211419) = (word 300498441 900688612 1647390767 403181816 1296249401 1239239290 1446776798 848447988) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9167800120457141935) 300498441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19850387191422906091) 900688612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-836191218090725593) 1647390767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10953515666510096392) 403181816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5781836520507990632) 1296249401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15995634737370986592) 1239239290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1006562197096890854) 1446776798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9158891393070691214) 848447988 2147483647).mpr (by norm_num)
theorem First03Slot2Cell23 : (word 1815993087 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 300498441 900688612 1647390767 403181816 1296249401 1239239290 1446776798 848447988) = (word 2104451846 870884944 602856469 1979731881 1810018800 2140533834 2095074753 1525520678) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (717201169449442739) 2104451846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21170740386885107166) 870884944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2401180459352027717) 602856469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11504396531221440581) 1979731881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1425731448220959627) 1810018800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15259231555987347398) 2140533834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4825316836880047503) 2095074753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9821518531254256386) 1525520678 2147483647).mpr (by norm_num)
theorem First03Slot2Cell22 : (word 1276490150 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2104451846 870884944 602856469 1979731881 1810018800 2140533834 2095074753 1525520678) = (word 446174335 406977567 1358407340 472553613 1806605844 1403291268 641158150 1822119068) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7507960001093478352) 446174335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29608711762327334694) 406977567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1786953223137826226) 1358407340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18775654028913773776) 472553613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (664779222870070200) 1806605844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23438170507307536053) 1403291268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1888471356451645091) 641158150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15654051805763902014) 1822119068 2147483647).mpr (by norm_num)
theorem First03Slot2Cell21 : (word 1432205013 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 446174335 406977567 1358407340 472553613 1806605844 1403291268 641158150 1822119068) = (word 477860663 1017322973 1123890399 1884220179 1912746868 384505197 352693022 964567637) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6414229573721691431) 477860663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19081779500523121443) 1017322973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1019874709894762389) 1123890399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11477873516800096452) 1884220179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2628221741633841419) 1912746868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14248723533473501259) 384505197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3191214603781716369) 352693022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10606144751056777577) 964567637 2147483647).mpr (by norm_num)
theorem First03Slot2Cell20 : (word 1405543468 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 477860663 1017322973 1123890399 1884220179 1912746868 384505197 352693022 964567637) = (word 1975665663 215676060 2005389026 1585000430 423681962 1579186646 1368819520 459495883) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6872938369202688494) 1975665663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17953112887141493374) 215676060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1892457038072584086) 2005389026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10996140254557432146) 1585000430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2743377225093628475) 423681962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12248174942896256357) 1579186646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1698890175824736262) 1368819520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10588273758861075460) 459495883 2147483647).mpr (by norm_num)
theorem First03Slot2Cell19 : (word 106960991 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1975665663 215676060 2005389026 1585000430 423681962 1579186646 1368819520 459495883) = (word 2032431099 1003728278 1398838222 1029320558 378162063 1804475729 302219456 268151969) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (746132556548593861) 2032431099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23229771426718431615) 1003728278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3489943918873872588) 1398838222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12666790024214690455) 1029320558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4029113257728260412) 378162063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16776797299105320139) 1804475729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3732552710963732203) 302219456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12213029460441620850) 268151969 2147483647).mpr (by norm_num)
theorem First03Slot2Cell18 : (word 700027338 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2032431099 1003728278 1398838222 1029320558 378162063 1804475729 302219456 268151969) = (word 449588257 1826585227 2128076317 1631569519 1113026558 997852286 1200828242 1643376711) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1494023388736005928) 449588257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15101927193119675647) 1826585227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1291788456774412442) 2128076317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11179603446174313017) 1631569519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1092786489131186419) 1113026558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13051264417473967310) 997852286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1453046733079489206) 1200828242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9876096592037416249) 1643376711 2147483647).mpr (by norm_num)
theorem First03Slot2Cell17 : (word 1482037267 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 449588257 1826585227 2128076317 1631569519 1113026558 997852286 1200828242 1643376711) = (word 1409315120 991823392 2132818129 239991358 132491261 1442395038 435630718 1615120433) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7519962752237371966) 1409315120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27355170676045240451) 991823392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-135721561358035737) 2132818129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14890168916491171521) 239991358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4615273975990245773) 132491261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19952989216826896294) 1442395038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2483428408555036808) 435630718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14157067386461930655) 1615120433 2147483647).mpr (by norm_num)
theorem First03Slot2Cell16 : (word 647702498 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1409315120 991823392 2132818129 239991358 132491261 1442395038 435630718 1615120433) = (word 1343819691 369974322 1431897030 1591775459 1503797859 1950975992 73382805 1600069280) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4154894611616408334) 1343819691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18571459262040978579) 369974322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-28528084015400945) 1431897030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10584210158292515522) 1591775459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2519138770447650529) 1503797859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15392595377665249299) 1950975992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2694766369145373724) 73382805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10270995697688596040) 1600069280 2147483647).mpr (by norm_num)
theorem First03Slot2Cell15 : (word 739398366 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1343819691 369974322 1431897030 1591775459 1503797859 1950975992 73382805 1600069280) = (word 19766018 1385488167 251593795 770641665 1716776934 32561622 1595204010 110171143) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10342257806295710624) 19766018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19264357012223517150) 1385488167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-21075799397055253) 251593795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13346146215838940275) 770641665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3944230597231287919) 1716776934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14827204631329192375) 32561622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (677434743222397708) 1595204010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13219600864343632416) 110171143 2147483647).mpr (by norm_num)
theorem First03Slot2Cell14 : (word 1648617238 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 19766018 1385488167 251593795 770641665 1716776934 32561622 1595204010 110171143) = (word 1962344130 523147587 596692195 1697869197 346304423 476787542 390133198 1369928596) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1924502029528241654) 1962344130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15988489139438324973) 523147587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3353437644728906072) 596692195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9030039063680328749) 1697869197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2611778087945659132) 346304423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11371296886994323145) 476787542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3598214204338871371) 390133198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6137704364112638048) 1369928596 2147483647).mpr (by norm_num)
theorem First03Slot2Cell13 : (word 1565276835 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1962344130 523147587 596692195 1697869197 346304423 476787542 390133198 1369928596) = (word 1058169031 981434567 1242435716 1834271475 2118018074 1739627713 1130500840 365748200) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8733623538101354123) 1058169031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15037617663433952661) 981434567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (231202136537646664) 1242435716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9047515839786797953) 1834271475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2717885679828852388) 2118018074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12373837222846084597) 1739627713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-733462855134895086) 1130500840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9003697656419434821) 365748200 2147483647).mpr (by norm_num)
theorem First03Slot2Cell12 : (word 685607654 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1058169031 981434567 1242435716 1834271475 2118018074 1739627713 1130500840 365748200) = (word 1808499867 2032273192 2004325311 1383244618 1101640542 1044650401 41166716 366151667) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2518366955930282133) 1808499867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22900208719590998564) 2032273192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3152948705996605302) 2004325311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15262376508523867683) 1383244618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1739608877128812865) 1101640542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16551176896103115322) 1044650401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3147412624335466821) 41166716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13156547502023385970) 366151667 2147483647).mpr (by norm_num)
theorem First03Slot2Cell11 : (word 1433509760 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1808499867 2032273192 2004325311 1383244618 1101640542 1044650401 41166716 366151667) = (word 282159240 1297972655 415275494 146112316 2128193936 994336267 1617165921 1682363963) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1680205015597974617) 282159240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18578555818101500289) 1297972655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2762397155734099646) 415275494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12914985752923668734) 146112316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-241928876260807775) 2128193936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15054507184243845373) 994336267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2950915097662094102) 1617165921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11523099414829877886) 1682363963 2147483647).mpr (by norm_num)
theorem First03Slot2Cell10 : (word 1132579836 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 282159240 1297972655 415275494 146112316 2128193936 994336267 1617165921 1682363963) = (word 690852596 2140472664 1091852398 1774542715 980539754 1388209438 302080767 1533463098) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4312160431786602217) 690852596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20932608546468914226) 2140472664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1426207690656221121) 1091852398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12642501993502277200) 1774542715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1185990273057107672) 980539754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16715201203483295549) 1388209438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3615254873536820400) 302080767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9310831340011739821) 1533463098 2147483647).mpr (by norm_num)
theorem First03Slot2Cell9 : (word 756947465 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 690852596 2140472664 1091852398 1774542715 980539754 1388209438 302080767 1533463098) = (word 379047274 1530147630 1353045206 542847059 1822624855 66821951 752765531 1896394516) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12888743620343769729) 379047274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19993804293257014533) 1530147630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3190873530133227013) 1353045206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13948940930396586130) 542847059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8154691164768199381) 1822624855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16476336024875447960) 66821951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1550154758379745936) 752765531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12766578272988344441) 1896394516 2147483647).mpr (by norm_num)
theorem First03Slot2Cell8 : (word 549190989 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 379047274 1530147630 1353045206 542847059 1822624855 66821951 752765531 1896394516) = (word 94491489 304940184 728876309 2025326423 1704221486 433466192 1413973182 1256667608) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5632116510903997533) 94491489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20164603708111250459) 304940184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1925684982546625665) 728876309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10893154930074288626) 2025326423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3461811227160084192) 1704221486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15238987614634550863) 433466192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3853205593268738201) 1413973182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9553734509979753472) 1256667608 2147483647).mpr (by norm_num)
theorem First03Slot2Cell7 : (word 1986493826 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 94491489 304940184 728876309 2025326423 1704221486 433466192 1413973182 1256667608) = (word 733586415 860438636 176882277 156005226 1392442724 899732000 18322688 1359358136) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7320061503885423040) 733586415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21542753675591206847) 860438636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1339901434364850146) 176882277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11135012727032737087) 156005226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1878993096039593491) 1392442724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13946832200596364833) 899732000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1538289027237896591) 18322688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10772957151539474895) 1359358136 2147483647).mpr (by norm_num)
theorem First03Slot2Cell6 : (word 953225446 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 733586415 860438636 176882277 156005226 1392442724 899732000 18322688 1359358136) = (word 136518918 1049035182 1207001537 324611004 1262323203 1560301539 1779948560 1515213436) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6890858469241021551) 136518918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9529372980686667059) 1049035182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-221286710316255248) 1207001537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7869508877646885496) 324611004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3433148439095442778) 1262323203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9073608584015147524) 1560301539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (586612785187633568) 1779948560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6196005178019614392) 1515213436 2147483647).mpr (by norm_num)
theorem First03Slot2Cell5 : (word 879974884 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 136518918 1049035182 1207001537 324611004 1262323203 1560301539 1779948560 1515213436) = (word 1656406440 1847894632 1411987652 1762029640 618351388 1123757603 423728633 1121577613) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3565870064174118522) 1656406440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23207405243645172267) 1847894632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (134283470266373263) 1411987652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12933727256643815282) 1762029640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1304816642461363518) 618351388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17656696662999485950) 1123757603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3397077188027606672) 423728633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10710581500204722250) 1121577613 2147483647).mpr (by norm_num)
theorem First03Slot2Cell4 : (word 371767664 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1656406440 1847894632 1411987652 1762029640 618351388 1123757603 423728633 1121577613) = (word 335120929 1664303321 1707725975 781873035 1195325319 1869197362 1710772637 1886050609) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7998643639981223383) 335120929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20224010320544203869) 1664303321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-422204311313726013) 1707725975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13283887701396208785) 781873035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3932154006567986687) 1195325319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16663536013740090560) 1869197362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (132361685301974301) 1710772637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12232566327682088104) 1886050609 2147483647).mpr (by norm_num)
theorem First03Slot2Cell3 : (word 828127838 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 335120929 1664303321 1707725975 781873035 1195325319 1869197362 1710772637 1886050609) = (word 105129128 611184693 2009211736 610598682 334888837 2144320666 711727749 2101196497) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6885412145800941467) 105129128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27832911374666249555) 611184693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1097417285385600573) 2009211736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15976525209628112135) 610598682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3904861528237034172) 334888837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21513722365142338451) 2144320666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2771897643012232724) 711727749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13866434689694090507) 2101196497 2147483647).mpr (by norm_num)
theorem First03Slot2Cell2 : (word 1522197230 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 105129128 611184693 2009211736 610598682 334888837 2144320666 711727749 2101196497) = (word 1060832880 150578433 94826687 1336055464 217122931 995651596 1712699278 1770174969) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9959709511521729405) 1060832880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21075487149126798640) 150578433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3502761671743533283) 94826687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11870845691312416800) 1336055464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6683686944310592465) 217122931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16001052112519307212) 995651596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (736306712589758835) 1712699278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12216930550672012992) 1770174969 2147483647).mpr (by norm_num)
theorem First03Slot2Cell1 : (word 1580063602 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1060832880 150578433 94826687 1336055464 217122931 995651596 1712699278 1770174969) = (word 64408667 45355878 276791810 529338311 1230092119 2076047090 780749321 1601276750) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9279636389662124896) 64408667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19321324694714306176) 45355878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1679995648832661429) 276791810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10106408323663967775) 529338311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2784176587491738866) 1230092119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15157110926027273926) 2076047090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-891119813378370679) 780749321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9222375835824594785) 1601276750 2147483647).mpr (by norm_num)
theorem First03Slot2Cell0 : (word 1999641599 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 64408667 45355878 276791810 529338311 1230092119 2076047090 780749321 1601276750) = (word 521327762 897117223 1505279190 357834764 1354085249 1237662063 1496039735 2047939649) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9570824661953437383) 521327762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14538980574073143434) 897117223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2548988503229176853) 1505279190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10169681732275548347) 357834764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4310764813713438969) 1354085249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11600128684287941189) 1237662063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-408228558817696604) 1496039735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8990049544826449764) 2047939649 2147483647).mpr (by norm_num)
def First03Slot2Tail29 : List WideExact := []
theorem First03Slot2Horner29 : horner PinnedGamma First03Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First03Slot2Tail28 : List WideExact := (word 2145589463 1888965991 1101181229 1900724085 0 0 0 0) :: First03Slot2Tail29
theorem First03Slot2Horner28 : horner PinnedGamma First03Slot2Tail28 = (word 2145589463 1888965991 1101181229 1900724085 0 0 0 0) := by
  rw [First03Slot2Tail28]
  exact horner_step _ _ _ _ _ First03Slot2Horner29 First03Slot2Cell28
def First03Slot2Tail27 : List WideExact := (word 1531714375 1973647976 1570052412 538459207 0 0 0 0) :: First03Slot2Tail28
theorem First03Slot2Horner27 : horner PinnedGamma First03Slot2Tail27 = (word 417130264 310025750 2042012686 656350051 2079565781 2044853743 1608258103 159313798) := by
  rw [First03Slot2Tail27]
  exact horner_step _ _ _ _ _ First03Slot2Horner28 First03Slot2Cell27
def First03Slot2Tail26 : List WideExact := (word 1699161832 2128729857 1069409232 1114131511 0 0 0 0) :: First03Slot2Tail27
theorem First03Slot2Horner26 : horner PinnedGamma First03Slot2Tail26 = (word 1371676801 516475468 1758726921 1925281769 1929292952 213517634 639683397 599467765) := by
  rw [First03Slot2Tail26]
  exact horner_step _ _ _ _ _ First03Slot2Horner27 First03Slot2Cell26
def First03Slot2Tail25 : List WideExact := (word 1850280561 0 0 0 0 0 0 0) :: First03Slot2Tail26
theorem First03Slot2Horner25 : horner PinnedGamma First03Slot2Tail25 = (word 377387807 1909024467 607440082 862066115 1189970108 46030144 1092192117 2011211419) := by
  rw [First03Slot2Tail25]
  exact horner_step _ _ _ _ _ First03Slot2Horner26 First03Slot2Cell25
def First03Slot2Tail24 : List WideExact := (word 1796564943 0 0 0 0 0 0 0) :: First03Slot2Tail25
theorem First03Slot2Horner24 : horner PinnedGamma First03Slot2Tail24 = (word 300498441 900688612 1647390767 403181816 1296249401 1239239290 1446776798 848447988) := by
  rw [First03Slot2Tail24]
  exact horner_step _ _ _ _ _ First03Slot2Horner25 First03Slot2Cell24
def First03Slot2Tail23 : List WideExact := (word 1815993087 0 0 0 0 0 0 0) :: First03Slot2Tail24
theorem First03Slot2Horner23 : horner PinnedGamma First03Slot2Tail23 = (word 2104451846 870884944 602856469 1979731881 1810018800 2140533834 2095074753 1525520678) := by
  rw [First03Slot2Tail23]
  exact horner_step _ _ _ _ _ First03Slot2Horner24 First03Slot2Cell23
def First03Slot2Tail22 : List WideExact := (word 1276490150 0 0 0 0 0 0 0) :: First03Slot2Tail23
theorem First03Slot2Horner22 : horner PinnedGamma First03Slot2Tail22 = (word 446174335 406977567 1358407340 472553613 1806605844 1403291268 641158150 1822119068) := by
  rw [First03Slot2Tail22]
  exact horner_step _ _ _ _ _ First03Slot2Horner23 First03Slot2Cell22
def First03Slot2Tail21 : List WideExact := (word 1432205013 0 0 0 0 0 0 0) :: First03Slot2Tail22
theorem First03Slot2Horner21 : horner PinnedGamma First03Slot2Tail21 = (word 477860663 1017322973 1123890399 1884220179 1912746868 384505197 352693022 964567637) := by
  rw [First03Slot2Tail21]
  exact horner_step _ _ _ _ _ First03Slot2Horner22 First03Slot2Cell21
def First03Slot2Tail20 : List WideExact := (word 1405543468 0 0 0 0 0 0 0) :: First03Slot2Tail21
theorem First03Slot2Horner20 : horner PinnedGamma First03Slot2Tail20 = (word 1975665663 215676060 2005389026 1585000430 423681962 1579186646 1368819520 459495883) := by
  rw [First03Slot2Tail20]
  exact horner_step _ _ _ _ _ First03Slot2Horner21 First03Slot2Cell20
def First03Slot2Tail19 : List WideExact := (word 106960991 0 0 0 0 0 0 0) :: First03Slot2Tail20
theorem First03Slot2Horner19 : horner PinnedGamma First03Slot2Tail19 = (word 2032431099 1003728278 1398838222 1029320558 378162063 1804475729 302219456 268151969) := by
  rw [First03Slot2Tail19]
  exact horner_step _ _ _ _ _ First03Slot2Horner20 First03Slot2Cell19
def First03Slot2Tail18 : List WideExact := (word 700027338 0 0 0 0 0 0 0) :: First03Slot2Tail19
theorem First03Slot2Horner18 : horner PinnedGamma First03Slot2Tail18 = (word 449588257 1826585227 2128076317 1631569519 1113026558 997852286 1200828242 1643376711) := by
  rw [First03Slot2Tail18]
  exact horner_step _ _ _ _ _ First03Slot2Horner19 First03Slot2Cell18
def First03Slot2Tail17 : List WideExact := (word 1482037267 0 0 0 0 0 0 0) :: First03Slot2Tail18
theorem First03Slot2Horner17 : horner PinnedGamma First03Slot2Tail17 = (word 1409315120 991823392 2132818129 239991358 132491261 1442395038 435630718 1615120433) := by
  rw [First03Slot2Tail17]
  exact horner_step _ _ _ _ _ First03Slot2Horner18 First03Slot2Cell17
def First03Slot2Tail16 : List WideExact := (word 647702498 0 0 0 0 0 0 0) :: First03Slot2Tail17
theorem First03Slot2Horner16 : horner PinnedGamma First03Slot2Tail16 = (word 1343819691 369974322 1431897030 1591775459 1503797859 1950975992 73382805 1600069280) := by
  rw [First03Slot2Tail16]
  exact horner_step _ _ _ _ _ First03Slot2Horner17 First03Slot2Cell16
def First03Slot2Tail15 : List WideExact := (word 739398366 0 0 0 0 0 0 0) :: First03Slot2Tail16
theorem First03Slot2Horner15 : horner PinnedGamma First03Slot2Tail15 = (word 19766018 1385488167 251593795 770641665 1716776934 32561622 1595204010 110171143) := by
  rw [First03Slot2Tail15]
  exact horner_step _ _ _ _ _ First03Slot2Horner16 First03Slot2Cell15
def First03Slot2Tail14 : List WideExact := (word 1648617238 0 0 0 0 0 0 0) :: First03Slot2Tail15
theorem First03Slot2Horner14 : horner PinnedGamma First03Slot2Tail14 = (word 1962344130 523147587 596692195 1697869197 346304423 476787542 390133198 1369928596) := by
  rw [First03Slot2Tail14]
  exact horner_step _ _ _ _ _ First03Slot2Horner15 First03Slot2Cell14
def First03Slot2Tail13 : List WideExact := (word 1565276835 0 0 0 0 0 0 0) :: First03Slot2Tail14
theorem First03Slot2Horner13 : horner PinnedGamma First03Slot2Tail13 = (word 1058169031 981434567 1242435716 1834271475 2118018074 1739627713 1130500840 365748200) := by
  rw [First03Slot2Tail13]
  exact horner_step _ _ _ _ _ First03Slot2Horner14 First03Slot2Cell13
def First03Slot2Tail12 : List WideExact := (word 685607654 0 0 0 0 0 0 0) :: First03Slot2Tail13
theorem First03Slot2Horner12 : horner PinnedGamma First03Slot2Tail12 = (word 1808499867 2032273192 2004325311 1383244618 1101640542 1044650401 41166716 366151667) := by
  rw [First03Slot2Tail12]
  exact horner_step _ _ _ _ _ First03Slot2Horner13 First03Slot2Cell12
def First03Slot2Tail11 : List WideExact := (word 1433509760 0 0 0 0 0 0 0) :: First03Slot2Tail12
theorem First03Slot2Horner11 : horner PinnedGamma First03Slot2Tail11 = (word 282159240 1297972655 415275494 146112316 2128193936 994336267 1617165921 1682363963) := by
  rw [First03Slot2Tail11]
  exact horner_step _ _ _ _ _ First03Slot2Horner12 First03Slot2Cell11
def First03Slot2Tail10 : List WideExact := (word 1132579836 0 0 0 0 0 0 0) :: First03Slot2Tail11
theorem First03Slot2Horner10 : horner PinnedGamma First03Slot2Tail10 = (word 690852596 2140472664 1091852398 1774542715 980539754 1388209438 302080767 1533463098) := by
  rw [First03Slot2Tail10]
  exact horner_step _ _ _ _ _ First03Slot2Horner11 First03Slot2Cell10
def First03Slot2Tail9 : List WideExact := (word 756947465 0 0 0 0 0 0 0) :: First03Slot2Tail10
theorem First03Slot2Horner9 : horner PinnedGamma First03Slot2Tail9 = (word 379047274 1530147630 1353045206 542847059 1822624855 66821951 752765531 1896394516) := by
  rw [First03Slot2Tail9]
  exact horner_step _ _ _ _ _ First03Slot2Horner10 First03Slot2Cell9
def First03Slot2Tail8 : List WideExact := (word 549190989 0 0 0 0 0 0 0) :: First03Slot2Tail9
theorem First03Slot2Horner8 : horner PinnedGamma First03Slot2Tail8 = (word 94491489 304940184 728876309 2025326423 1704221486 433466192 1413973182 1256667608) := by
  rw [First03Slot2Tail8]
  exact horner_step _ _ _ _ _ First03Slot2Horner9 First03Slot2Cell8
def First03Slot2Tail7 : List WideExact := (word 1986493826 0 0 0 0 0 0 0) :: First03Slot2Tail8
theorem First03Slot2Horner7 : horner PinnedGamma First03Slot2Tail7 = (word 733586415 860438636 176882277 156005226 1392442724 899732000 18322688 1359358136) := by
  rw [First03Slot2Tail7]
  exact horner_step _ _ _ _ _ First03Slot2Horner8 First03Slot2Cell7
def First03Slot2Tail6 : List WideExact := (word 953225446 0 0 0 0 0 0 0) :: First03Slot2Tail7
theorem First03Slot2Horner6 : horner PinnedGamma First03Slot2Tail6 = (word 136518918 1049035182 1207001537 324611004 1262323203 1560301539 1779948560 1515213436) := by
  rw [First03Slot2Tail6]
  exact horner_step _ _ _ _ _ First03Slot2Horner7 First03Slot2Cell6
def First03Slot2Tail5 : List WideExact := (word 879974884 0 0 0 0 0 0 0) :: First03Slot2Tail6
theorem First03Slot2Horner5 : horner PinnedGamma First03Slot2Tail5 = (word 1656406440 1847894632 1411987652 1762029640 618351388 1123757603 423728633 1121577613) := by
  rw [First03Slot2Tail5]
  exact horner_step _ _ _ _ _ First03Slot2Horner6 First03Slot2Cell5
def First03Slot2Tail4 : List WideExact := (word 371767664 0 0 0 0 0 0 0) :: First03Slot2Tail5
theorem First03Slot2Horner4 : horner PinnedGamma First03Slot2Tail4 = (word 335120929 1664303321 1707725975 781873035 1195325319 1869197362 1710772637 1886050609) := by
  rw [First03Slot2Tail4]
  exact horner_step _ _ _ _ _ First03Slot2Horner5 First03Slot2Cell4
def First03Slot2Tail3 : List WideExact := (word 828127838 0 0 0 0 0 0 0) :: First03Slot2Tail4
theorem First03Slot2Horner3 : horner PinnedGamma First03Slot2Tail3 = (word 105129128 611184693 2009211736 610598682 334888837 2144320666 711727749 2101196497) := by
  rw [First03Slot2Tail3]
  exact horner_step _ _ _ _ _ First03Slot2Horner4 First03Slot2Cell3
def First03Slot2Tail2 : List WideExact := (word 1522197230 0 0 0 0 0 0 0) :: First03Slot2Tail3
theorem First03Slot2Horner2 : horner PinnedGamma First03Slot2Tail2 = (word 1060832880 150578433 94826687 1336055464 217122931 995651596 1712699278 1770174969) := by
  rw [First03Slot2Tail2]
  exact horner_step _ _ _ _ _ First03Slot2Horner3 First03Slot2Cell2
def First03Slot2Tail1 : List WideExact := (word 1580063602 0 0 0 0 0 0 0) :: First03Slot2Tail2
theorem First03Slot2Horner1 : horner PinnedGamma First03Slot2Tail1 = (word 64408667 45355878 276791810 529338311 1230092119 2076047090 780749321 1601276750) := by
  rw [First03Slot2Tail1]
  exact horner_step _ _ _ _ _ First03Slot2Horner2 First03Slot2Cell1
def First03Slot2Tail0 : List WideExact := (word 1999641599 0 0 0 0 0 0 0) :: First03Slot2Tail1
theorem First03Slot2Horner0 : horner PinnedGamma First03Slot2Tail0 = (word 521327762 897117223 1505279190 357834764 1354085249 1237662063 1496039735 2047939649) := by
  rw [First03Slot2Tail0]
  exact horner_step _ _ _ _ _ First03Slot2Horner1 First03Slot2Cell0
theorem First03Slot2Spine : List.ofFn First03Slot2 = First03Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First03Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨39570,by omega⟩ : Fin 262144) 2) = (word 521327762 897117223 1505279190 357834764 1354085249 1237662063 1496039735 2047939649) := by
  rw [first_batched_horner,First03Word2,First03Slot2Spine,First03Slot2Horner0]
#print axioms First03Slot2Actual
end AspisRefine.PinnedArithmetic
