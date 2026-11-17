import AspisPinnedFirst04Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First04Slot2Cell28 : (word 1164680221 2121871829 584440208 1861436567 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1164680221 2121871829 584440208 1861436567 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First04Slot2Cell27 : (word 1925304946 464048165 574343157 1805267727 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1164680221 2121871829 584440208 1861436567 0 0 0 0) = (word 388706021 447924068 1309651174 715913993 1480024779 1878355869 1964675882 2141945977) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5284362142062553692) 388706021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10362158275727144776) 447924068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-820134388710565718) 1309651174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7617016048700740493) 715913993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3369318879074724317) 1480024779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9002000525228138507) 1878355869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1811233788766705091) 1964675882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6802727750543816391) 2141945977 2147483647).mpr (by norm_num)
theorem First04Slot2Cell26 : (word 1178278744 1355967586 353536027 385060111 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 388706021 447924068 1309651174 715913993 1480024779 1878355869 1964675882 2141945977) = (word 2088331353 1080866050 1286685017 1274128058 1777775549 288764560 1369906402 548487955) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6885275639019717687) 2088331353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27098874069142446133) 1080866050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16938038034229053) 1286685017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14733657629272356765) 1274128058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2092783437834562908) 1777775549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20130522386702941091) 288764560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3235249036153538859) 1369906402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13092305833848395132) 548487955 2147483647).mpr (by norm_num)
theorem First04Slot2Cell25 : (word 112594396 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2088331353 1080866050 1286685017 1274128058 1777775549 288764560 1369906402 548487955) = (word 671206936 366456125 366225683 528452985 1651283920 380476373 440925738 553789110) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2552348458319759179) 671206936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22431086826429167609) 366456125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6803771019946128814) 366225683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12700796243307853742) 528452985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5363972526140245664) 1651283920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16834294757138022410) 380476373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5761257749096680285) 440925738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10382040544872845559) 553789110 2147483647).mpr (by norm_num)
theorem First04Slot2Cell24 : (word 1250529786 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 671206936 366456125 366225683 528452985 1651283920 380476373 440925738 553789110) = (word 433318031 1048609053 1426103357 1025219472 175059877 1992005211 930370329 1556489873) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1048598584163916218) 433318031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10367728281972464953) 1048609053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3151580784105048112) 1426103357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6894307024197164067) 1025219472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1389857412287802301) 175059877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7713060729228033694) 1992005211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2745160468950862155) 930370329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5501114325698765286) 1556489873 2147483647).mpr (by norm_num)
theorem First04Slot2Cell23 : (word 810868852 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 433318031 1048609053 1426103357 1025219472 175059877 1992005211 930370329 1556489873) = (word 1325041732 1130607027 1992801074 493638745 1671209789 332292423 641070729 1470199268) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9240415722030259569) 1325041732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20253455952205724652) 1130607027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3506254642191717570) 1992801074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12204445060144465945) 493638745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5643330613097338411) 1671209789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15999137939422292707) 332292423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-416330850116555791) 641070729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11664003186861259695) 1470199268 2147483647).mpr (by norm_num)
theorem First04Slot2Cell22 : (word 760896419 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1325041732 1130607027 1992801074 493638745 1671209789 332292423 641070729 1470199268) = (word 2141034478 1383729280 671344652 666543400 1443973181 2077242872 25536216 853057356) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-963872389712686695) 2141034478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20888097411642633378) 1383729280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4625822693493536149) 671344652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11278767280033246971) 666543400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (603939846851790863) 1443973181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15731005533889540502) 2077242872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5833543618049856720) 25536216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10197591478219202675) 853057356 2147483647).mpr (by norm_num)
theorem First04Slot2Cell21 : (word 1454926274 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2141034478 1383729280 671344652 666543400 1443973181 2077242872 25536216 853057356) = (word 211974737 932356521 414236068 1543341360 1750849516 863112262 2146135385 18412914) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5228828715491554727) 211974737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14408992819872306277) 932356521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (954792268767725727) 414236068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13137862136318879019) 1543341360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-865310797740359911) 1750849516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14163161725256776490) 863112262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1049777643312402161) 2146135385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10315163013749625144) 18412914 2147483647).mpr (by norm_num)
theorem First04Slot2Cell20 : (word 927913376 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 211974737 932356521 414236068 1543341360 1750849516 863112262 2146135385 18412914) = (word 1628542682 208786961 942418119 839750393 2027769958 1328190 1532232661 1775396443) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (838252848617451982) 1628542682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21430368378153986318) 208786961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3124012891799729774) 942418119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12231657979707812534) 839750393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3571930301069867272) 2027769958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14658159129537529881) 1328190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3207508506136366041) 1532232661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9470624099483357560) 1775396443 2147483647).mpr (by norm_num)
theorem First04Slot2Cell19 : (word 224432379 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1628542682 208786961 942418119 839750393 2027769958 1328190 1532232661 1775396443) = (word 207669170 1667449368 1555807194 1978216709 519740872 57016620 1397394035 354471967) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1852434490504569240) 207669170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22682849023001357328) 1667449368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5867447264617759603) 1555807194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11260550362251012922) 1978216709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2865477998687169450) 519740872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16611748211124891440) 57016620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5633135310850274562) 1397394035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9701571485962535010) 354471967 2147483647).mpr (by norm_num)
theorem First04Slot2Cell18 : (word 2005402066 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 207669170 1667449368 1555807194 1978216709 519740872 57016620 1397394035 354471967) = (word 185727050 1753892923 860350103 1194500401 1960310024 1614142047 1073827373 669905670) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2174232469045587427) 185727050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21587731016369060416) 1753892923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1077832099955569004) 860350103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10559092328018986017) 1194500401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1084613753855370762) 1960310024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14488562125524594018) 1614142047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1929610658160220374) 1073827373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10053007157192231302) 669905670 2147483647).mpr (by norm_num)
theorem First04Slot2Cell17 : (word 16732769 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 185727050 1753892923 860350103 1194500401 1960310024 1614142047 1073827373 669905670) = (word 475302208 1045456592 993683525 2127397195 527088901 784981739 383785841 2059416908) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4744371870642252950) 475302208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20474881365317623438) 1045456592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (357279479570090159) 993683525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14231618525172844030) 2127397195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1895316598994647595) 527088901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15717859539653477109) 784981739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1893532403919601680) 383785841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11441796231939840816) 2059416908 2147483647).mpr (by norm_num)
theorem First04Slot2Cell16 : (word 2082731229 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 475302208 1045456592 993683525 2127397195 527088901 784981739 383785841 2059416908) = (word 2113616593 907409807 655355956 1658732673 1104994581 2052544276 1575305363 1868815432) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15687765778962611571) 2113616593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19199281857740070730) 907409807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3746498758720067136) 655355956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11080217110596850428) 1658732673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9301329553311478531) 1104994581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14396505959499432776) 2052544276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2497562480336207804) 1575305363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11833024645793393109) 1868815432 2147483647).mpr (by norm_num)
theorem First04Slot2Cell15 : (word 883335067 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2113616593 907409807 655355956 1658732673 1104994581 2052544276 1575305363 1868815432) = (word 1756466242 1592091023 105016295 252815335 2005358948 605772220 203473664 1431325525) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9953721871151726879) 1756466242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26034742198966774107) 1592091023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-276567344980980487) 105016295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16664096954179657756) 252815335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2115050246718640286) 2005358948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21571662445209942096) 605772220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (398569071698821653) 203473664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14348127309839644617) 1431325525 2147483647).mpr (by norm_num)
theorem First04Slot2Cell14 : (word 1046775704 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1756466242 1592091023 105016295 252815335 2005358948 605772220 203473664 1431325525) = (word 2035885836 354659413 821699618 1747519854 1275059937 155864273 1519517912 1067168114) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5414751976604612730) 2035885836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13241601278353371113) 354659413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2390078454447185088) 821699618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10804297395127968499) 1747519854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1420601888387245398) 1275059937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13082708494961610927) 155864273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2173521155447469285) 1519517912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7613970221455846986) 1067168114 2147483647).mpr (by norm_num)
theorem First04Slot2Cell13 : (word 2145280021 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2035885836 354659413 821699618 1747519854 1275059937 155864273 1519517912 1067168114) = (word 2146258905 274572468 838744849 144146325 1222178639 1110145929 126671169 383397149) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2230968050883409127) 2146258905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22027229305778258941) 274572468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4814029556348386896) 838744849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11428066203133162559) 144146325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3122711147622221010) 1222178639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16114064738784782980) 1110145929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3416397797454897628) 126671169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10240669385528039426) 383397149 2147483647).mpr (by norm_num)
theorem First04Slot2Cell12 : (word 462456612 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2146258905 274572468 838744849 144146325 1222178639 1110145929 126671169 383397149) = (word 1444187298 1767978962 1327498069 1853248292 687722848 336028429 2011741443 1424484206) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1977245713439088546) 1444187298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10216426474086409297) 1767978962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4579370054474637754) 1327498069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8107597365313954161) 1853248292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4289364700978744431) 687722848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9355503003728906807) 336028429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3774446001900072891) 2011741443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6347035256838521229) 1424484206 2147483647).mpr (by norm_num)
theorem First04Slot2Cell11 : (word 48516366 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1444187298 1767978962 1327498069 1853248292 687722848 336028429 2011741443 1424484206) = (word 1034094491 1064540042 1231075493 830398267 440430308 1223131287 1411518442 1553324719) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4917122088225126250) 1034094491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28151715499441758037) 1064540042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1589840457876126131) 1231075493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14402665128207960056) 830398267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-997155347104946713) 440430308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21316599555305763805) 1223131287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2464802124219324152) 1411518442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12687871785801947736) 1553324719 2147483647).mpr (by norm_num)
theorem First04Slot2Cell10 : (word 457206180 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1034094491 1064540042 1231075493 830398267 440430308 1223131287 1411518442 1553324719) = (word 1374217057 843452501 6151143 1212492720 1751110195 367555285 1023332431 1844092788) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5449193755936047850) 1374217057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21790073888968427215) 843452501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-402573020389289994) 6151143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11962379078528359141) 1212492720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2139429368244379250) 1751110195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17280534686376320342) 367555285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1724560615174902483) 1023332431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10633093865672405601) 1844092788 2147483647).mpr (by norm_num)
theorem First04Slot2Cell9 : (word 1950000821 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1374217057 843452501 6151143 1212492720 1751110195 367555285 1023332431 1844092788) = (word 1977728512 834520498 1759293451 1029701670 257912546 1964130932 2100823553 1458403346) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8781245724368290065) 1977728512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18438948109757524597) 834520498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1491993329556221949) 1759293451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11337956832412891342) 1029701670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2339561748135213846) 257912546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15031743529990442047) 1964130932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1110177416135294221) 2100823553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9359510995315598526) 1458403346 2147483647).mpr (by norm_num)
theorem First04Slot2Cell8 : (word 1226932374 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1977728512 834520498 1759293451 1029701670 257912546 1964130932 2100823553 1458403346) = (word 500876934 441299774 1316652708 477599978 1321799838 1005000988 171212 958922279) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2541101432453307621) 500876934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28359962964515097370) 441299774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1234627678992463866) 1316652708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15439251425517968937) 477599978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1434069890510840495) 1321799838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22376664484736619906) 1005000988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3346966135590157532) 171212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13632176104206339651) 958922279 2147483647).mpr (by norm_num)
theorem First04Slot2Cell7 : (word 1319616680 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 500876934 441299774 1316652708 477599978 1321799838 1005000988 171212 958922279) = (word 327067754 1046363769 966127752 1938974258 1431481041 1648154228 1424701426 1386911476) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3489253039446472007) 327067754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12343207207629126489) 1046363769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1404225605538173193) 966127752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8064124389349611873) 1938974258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1471609265559235461) 1431481041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9110125759688704058) 1648154228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2547059621315036540) 1424701426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7761975887796006671) 1386911476 2147483647).mpr (by norm_num)
theorem First04Slot2Cell6 : (word 658384409 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 327067754 1046363769 966127752 1938974258 1431481041 1648154228 1424701426 1386911476) = (word 1058325920 1812402382 1216136805 862265570 501204273 1897126257 1113946235 1675063926) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9678433471387259504) 1058325920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24553955630766143406) 1812402382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1210226352354757809) 1216136805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14861522711475628170) 862265570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4024693494985199612) 501204273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17918608779440323055) 1897126257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (341325293248329060) 1113946235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13544367021162557021) 1675063926 2147483647).mpr (by norm_num)
theorem First04Slot2Cell5 : (word 1894025331 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1058325920 1812402382 1216136805 862265570 501204273 1897126257 1113946235 1675063926) = (word 1174726216 332252053 238669304 1321427855 1652290372 208940823 1890973347 129454995) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8627326460417688140) 1174726216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22418510292427254502) 332252053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2520502986469339598) 238669304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14356176658259287637) 1321427855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4944847997717760670) 1652290372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19098995798803327001) 208940823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (293296085673310251) 1890973347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12305715606126720326) 129454995 2147483647).mpr (by norm_num)
theorem First04Slot2Cell4 : (word 2034039953 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1174726216 332252053 238669304 1321427855 1652290372 208940823 1890973347 129454995) = (word 159594554 895462404 343909794 1339027438 604184798 1750965307 2001236587 437912007) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2783104827037848073) 159594554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18435259014233278260) 895462404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5578687167597162697) 343909794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9870863824772873017) 1339027438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6103608853530304777) 604184798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12809124738548321806) 1750965307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4155653164167643481) 2001236587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7508477309313290524) 437912007 2147483647).mpr (by norm_num)
theorem First04Slot2Cell3 : (word 1643114735 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 159594554 895462404 343909794 1339027438 604184798 1750965307 2001236587 437912007) = (word 1961696671 360956502 1692962149 335311006 1501950961 1661426606 1267925533 1204641830) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3804959006803822146) 1961696671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19949979296223371617) 360956502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1416727825322671539) 1692962149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11999201305436421269) 335311006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-359555741020798969) 1501950961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14911377391248451124) 1661426606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (108540675260139463) 1267925533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9754890157840709200) 1204641830 2147483647).mpr (by norm_num)
theorem First04Slot2Cell2 : (word 53304762 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1961696671 360956502 1692962149 335311006 1501950961 1661426606 1267925533 1204641830) = (word 1481662430 427660143 1475918431 4320654 1799936196 138605926 1009661574 190167797) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1041922089485144737) 1481662430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22591549969985107305) 427660143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4740656835405829586) 1475918431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13337039995351109406) 4320654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4093658903817594521) 1799936196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17733127722429940215) 138605926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5879944199410463316) 1009661574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11326142272048244268) 190167797 2147483647).mpr (by norm_num)
theorem First04Slot2Cell1 : (word 971773559 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1481662430 427660143 1475918431 4320654 1799936196 138605926 1009661574 190167797) = (word 1246146552 540640360 1568497863 2030494609 596479667 1961632454 1802302693 708725365) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (8330656476088356892) 1246146552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15770894089760707369) 540640360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8258034289628185576) 1568497863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8260643169188674860) 2030494609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7951892604090054223) 596479667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11288793321982947158) 1961632454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7965164696331947702) 1802302693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6293240225977213227) 708725365 2147483647).mpr (by norm_num)
theorem First04Slot2Cell0 : (word 1742529648 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1246146552 540640360 1568497863 2030494609 596479667 1961632454 1802302693 708725365) = (word 1804043985 926704965 1338899116 1293813812 1676501886 1029277785 864460104 1525616631) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3756060147189288850) 1804043985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26134279398927182836) 926704965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (799591335158647426) 1338899116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14786110714086450556) 1293813812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (929938937124603500) 1676501886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18811510750755534237) 1029277785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1781181761558318728) 864460104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13855061976501251337) 1525616631 2147483647).mpr (by norm_num)
def First04Slot2Tail29 : List WideExact := []
theorem First04Slot2Horner29 : horner PinnedGamma First04Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First04Slot2Tail28 : List WideExact := (word 1164680221 2121871829 584440208 1861436567 0 0 0 0) :: First04Slot2Tail29
theorem First04Slot2Horner28 : horner PinnedGamma First04Slot2Tail28 = (word 1164680221 2121871829 584440208 1861436567 0 0 0 0) := by
  rw [First04Slot2Tail28]
  exact horner_step _ _ _ _ _ First04Slot2Horner29 First04Slot2Cell28
def First04Slot2Tail27 : List WideExact := (word 1925304946 464048165 574343157 1805267727 0 0 0 0) :: First04Slot2Tail28
theorem First04Slot2Horner27 : horner PinnedGamma First04Slot2Tail27 = (word 388706021 447924068 1309651174 715913993 1480024779 1878355869 1964675882 2141945977) := by
  rw [First04Slot2Tail27]
  exact horner_step _ _ _ _ _ First04Slot2Horner28 First04Slot2Cell27
def First04Slot2Tail26 : List WideExact := (word 1178278744 1355967586 353536027 385060111 0 0 0 0) :: First04Slot2Tail27
theorem First04Slot2Horner26 : horner PinnedGamma First04Slot2Tail26 = (word 2088331353 1080866050 1286685017 1274128058 1777775549 288764560 1369906402 548487955) := by
  rw [First04Slot2Tail26]
  exact horner_step _ _ _ _ _ First04Slot2Horner27 First04Slot2Cell26
def First04Slot2Tail25 : List WideExact := (word 112594396 0 0 0 0 0 0 0) :: First04Slot2Tail26
theorem First04Slot2Horner25 : horner PinnedGamma First04Slot2Tail25 = (word 671206936 366456125 366225683 528452985 1651283920 380476373 440925738 553789110) := by
  rw [First04Slot2Tail25]
  exact horner_step _ _ _ _ _ First04Slot2Horner26 First04Slot2Cell25
def First04Slot2Tail24 : List WideExact := (word 1250529786 0 0 0 0 0 0 0) :: First04Slot2Tail25
theorem First04Slot2Horner24 : horner PinnedGamma First04Slot2Tail24 = (word 433318031 1048609053 1426103357 1025219472 175059877 1992005211 930370329 1556489873) := by
  rw [First04Slot2Tail24]
  exact horner_step _ _ _ _ _ First04Slot2Horner25 First04Slot2Cell24
def First04Slot2Tail23 : List WideExact := (word 810868852 0 0 0 0 0 0 0) :: First04Slot2Tail24
theorem First04Slot2Horner23 : horner PinnedGamma First04Slot2Tail23 = (word 1325041732 1130607027 1992801074 493638745 1671209789 332292423 641070729 1470199268) := by
  rw [First04Slot2Tail23]
  exact horner_step _ _ _ _ _ First04Slot2Horner24 First04Slot2Cell23
def First04Slot2Tail22 : List WideExact := (word 760896419 0 0 0 0 0 0 0) :: First04Slot2Tail23
theorem First04Slot2Horner22 : horner PinnedGamma First04Slot2Tail22 = (word 2141034478 1383729280 671344652 666543400 1443973181 2077242872 25536216 853057356) := by
  rw [First04Slot2Tail22]
  exact horner_step _ _ _ _ _ First04Slot2Horner23 First04Slot2Cell22
def First04Slot2Tail21 : List WideExact := (word 1454926274 0 0 0 0 0 0 0) :: First04Slot2Tail22
theorem First04Slot2Horner21 : horner PinnedGamma First04Slot2Tail21 = (word 211974737 932356521 414236068 1543341360 1750849516 863112262 2146135385 18412914) := by
  rw [First04Slot2Tail21]
  exact horner_step _ _ _ _ _ First04Slot2Horner22 First04Slot2Cell21
def First04Slot2Tail20 : List WideExact := (word 927913376 0 0 0 0 0 0 0) :: First04Slot2Tail21
theorem First04Slot2Horner20 : horner PinnedGamma First04Slot2Tail20 = (word 1628542682 208786961 942418119 839750393 2027769958 1328190 1532232661 1775396443) := by
  rw [First04Slot2Tail20]
  exact horner_step _ _ _ _ _ First04Slot2Horner21 First04Slot2Cell20
def First04Slot2Tail19 : List WideExact := (word 224432379 0 0 0 0 0 0 0) :: First04Slot2Tail20
theorem First04Slot2Horner19 : horner PinnedGamma First04Slot2Tail19 = (word 207669170 1667449368 1555807194 1978216709 519740872 57016620 1397394035 354471967) := by
  rw [First04Slot2Tail19]
  exact horner_step _ _ _ _ _ First04Slot2Horner20 First04Slot2Cell19
def First04Slot2Tail18 : List WideExact := (word 2005402066 0 0 0 0 0 0 0) :: First04Slot2Tail19
theorem First04Slot2Horner18 : horner PinnedGamma First04Slot2Tail18 = (word 185727050 1753892923 860350103 1194500401 1960310024 1614142047 1073827373 669905670) := by
  rw [First04Slot2Tail18]
  exact horner_step _ _ _ _ _ First04Slot2Horner19 First04Slot2Cell18
def First04Slot2Tail17 : List WideExact := (word 16732769 0 0 0 0 0 0 0) :: First04Slot2Tail18
theorem First04Slot2Horner17 : horner PinnedGamma First04Slot2Tail17 = (word 475302208 1045456592 993683525 2127397195 527088901 784981739 383785841 2059416908) := by
  rw [First04Slot2Tail17]
  exact horner_step _ _ _ _ _ First04Slot2Horner18 First04Slot2Cell17
def First04Slot2Tail16 : List WideExact := (word 2082731229 0 0 0 0 0 0 0) :: First04Slot2Tail17
theorem First04Slot2Horner16 : horner PinnedGamma First04Slot2Tail16 = (word 2113616593 907409807 655355956 1658732673 1104994581 2052544276 1575305363 1868815432) := by
  rw [First04Slot2Tail16]
  exact horner_step _ _ _ _ _ First04Slot2Horner17 First04Slot2Cell16
def First04Slot2Tail15 : List WideExact := (word 883335067 0 0 0 0 0 0 0) :: First04Slot2Tail16
theorem First04Slot2Horner15 : horner PinnedGamma First04Slot2Tail15 = (word 1756466242 1592091023 105016295 252815335 2005358948 605772220 203473664 1431325525) := by
  rw [First04Slot2Tail15]
  exact horner_step _ _ _ _ _ First04Slot2Horner16 First04Slot2Cell15
def First04Slot2Tail14 : List WideExact := (word 1046775704 0 0 0 0 0 0 0) :: First04Slot2Tail15
theorem First04Slot2Horner14 : horner PinnedGamma First04Slot2Tail14 = (word 2035885836 354659413 821699618 1747519854 1275059937 155864273 1519517912 1067168114) := by
  rw [First04Slot2Tail14]
  exact horner_step _ _ _ _ _ First04Slot2Horner15 First04Slot2Cell14
def First04Slot2Tail13 : List WideExact := (word 2145280021 0 0 0 0 0 0 0) :: First04Slot2Tail14
theorem First04Slot2Horner13 : horner PinnedGamma First04Slot2Tail13 = (word 2146258905 274572468 838744849 144146325 1222178639 1110145929 126671169 383397149) := by
  rw [First04Slot2Tail13]
  exact horner_step _ _ _ _ _ First04Slot2Horner14 First04Slot2Cell13
def First04Slot2Tail12 : List WideExact := (word 462456612 0 0 0 0 0 0 0) :: First04Slot2Tail13
theorem First04Slot2Horner12 : horner PinnedGamma First04Slot2Tail12 = (word 1444187298 1767978962 1327498069 1853248292 687722848 336028429 2011741443 1424484206) := by
  rw [First04Slot2Tail12]
  exact horner_step _ _ _ _ _ First04Slot2Horner13 First04Slot2Cell12
def First04Slot2Tail11 : List WideExact := (word 48516366 0 0 0 0 0 0 0) :: First04Slot2Tail12
theorem First04Slot2Horner11 : horner PinnedGamma First04Slot2Tail11 = (word 1034094491 1064540042 1231075493 830398267 440430308 1223131287 1411518442 1553324719) := by
  rw [First04Slot2Tail11]
  exact horner_step _ _ _ _ _ First04Slot2Horner12 First04Slot2Cell11
def First04Slot2Tail10 : List WideExact := (word 457206180 0 0 0 0 0 0 0) :: First04Slot2Tail11
theorem First04Slot2Horner10 : horner PinnedGamma First04Slot2Tail10 = (word 1374217057 843452501 6151143 1212492720 1751110195 367555285 1023332431 1844092788) := by
  rw [First04Slot2Tail10]
  exact horner_step _ _ _ _ _ First04Slot2Horner11 First04Slot2Cell10
def First04Slot2Tail9 : List WideExact := (word 1950000821 0 0 0 0 0 0 0) :: First04Slot2Tail10
theorem First04Slot2Horner9 : horner PinnedGamma First04Slot2Tail9 = (word 1977728512 834520498 1759293451 1029701670 257912546 1964130932 2100823553 1458403346) := by
  rw [First04Slot2Tail9]
  exact horner_step _ _ _ _ _ First04Slot2Horner10 First04Slot2Cell9
def First04Slot2Tail8 : List WideExact := (word 1226932374 0 0 0 0 0 0 0) :: First04Slot2Tail9
theorem First04Slot2Horner8 : horner PinnedGamma First04Slot2Tail8 = (word 500876934 441299774 1316652708 477599978 1321799838 1005000988 171212 958922279) := by
  rw [First04Slot2Tail8]
  exact horner_step _ _ _ _ _ First04Slot2Horner9 First04Slot2Cell8
def First04Slot2Tail7 : List WideExact := (word 1319616680 0 0 0 0 0 0 0) :: First04Slot2Tail8
theorem First04Slot2Horner7 : horner PinnedGamma First04Slot2Tail7 = (word 327067754 1046363769 966127752 1938974258 1431481041 1648154228 1424701426 1386911476) := by
  rw [First04Slot2Tail7]
  exact horner_step _ _ _ _ _ First04Slot2Horner8 First04Slot2Cell7
def First04Slot2Tail6 : List WideExact := (word 658384409 0 0 0 0 0 0 0) :: First04Slot2Tail7
theorem First04Slot2Horner6 : horner PinnedGamma First04Slot2Tail6 = (word 1058325920 1812402382 1216136805 862265570 501204273 1897126257 1113946235 1675063926) := by
  rw [First04Slot2Tail6]
  exact horner_step _ _ _ _ _ First04Slot2Horner7 First04Slot2Cell6
def First04Slot2Tail5 : List WideExact := (word 1894025331 0 0 0 0 0 0 0) :: First04Slot2Tail6
theorem First04Slot2Horner5 : horner PinnedGamma First04Slot2Tail5 = (word 1174726216 332252053 238669304 1321427855 1652290372 208940823 1890973347 129454995) := by
  rw [First04Slot2Tail5]
  exact horner_step _ _ _ _ _ First04Slot2Horner6 First04Slot2Cell5
def First04Slot2Tail4 : List WideExact := (word 2034039953 0 0 0 0 0 0 0) :: First04Slot2Tail5
theorem First04Slot2Horner4 : horner PinnedGamma First04Slot2Tail4 = (word 159594554 895462404 343909794 1339027438 604184798 1750965307 2001236587 437912007) := by
  rw [First04Slot2Tail4]
  exact horner_step _ _ _ _ _ First04Slot2Horner5 First04Slot2Cell4
def First04Slot2Tail3 : List WideExact := (word 1643114735 0 0 0 0 0 0 0) :: First04Slot2Tail4
theorem First04Slot2Horner3 : horner PinnedGamma First04Slot2Tail3 = (word 1961696671 360956502 1692962149 335311006 1501950961 1661426606 1267925533 1204641830) := by
  rw [First04Slot2Tail3]
  exact horner_step _ _ _ _ _ First04Slot2Horner4 First04Slot2Cell3
def First04Slot2Tail2 : List WideExact := (word 53304762 0 0 0 0 0 0 0) :: First04Slot2Tail3
theorem First04Slot2Horner2 : horner PinnedGamma First04Slot2Tail2 = (word 1481662430 427660143 1475918431 4320654 1799936196 138605926 1009661574 190167797) := by
  rw [First04Slot2Tail2]
  exact horner_step _ _ _ _ _ First04Slot2Horner3 First04Slot2Cell2
def First04Slot2Tail1 : List WideExact := (word 971773559 0 0 0 0 0 0 0) :: First04Slot2Tail2
theorem First04Slot2Horner1 : horner PinnedGamma First04Slot2Tail1 = (word 1246146552 540640360 1568497863 2030494609 596479667 1961632454 1802302693 708725365) := by
  rw [First04Slot2Tail1]
  exact horner_step _ _ _ _ _ First04Slot2Horner2 First04Slot2Cell1
def First04Slot2Tail0 : List WideExact := (word 1742529648 0 0 0 0 0 0 0) :: First04Slot2Tail1
theorem First04Slot2Horner0 : horner PinnedGamma First04Slot2Tail0 = (word 1804043985 926704965 1338899116 1293813812 1676501886 1029277785 864460104 1525616631) := by
  rw [First04Slot2Tail0]
  exact horner_step _ _ _ _ _ First04Slot2Horner1 First04Slot2Cell0
theorem First04Slot2Spine : List.ofFn First04Slot2 = First04Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First04Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨208154,by omega⟩ : Fin 262144) 2) = (word 1804043985 926704965 1338899116 1293813812 1676501886 1029277785 864460104 1525616631) := by
  rw [first_batched_horner,First04Word2,First04Slot2Spine,First04Slot2Horner0]
#print axioms First04Slot2Actual
end AspisRefine.PinnedArithmetic
