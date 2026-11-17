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
theorem First04Slot1Cell28 : (word 1904901346 45982724 393394356 276322086 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1904901346 45982724 393394356 276322086 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First04Slot1Cell27 : (word 1074197527 302747736 1280316451 1761897778 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1904901346 45982724 393394356 276322086 0 0 0 0) = (word 863292292 1424951027 2141806088 243627749 1628554762 306904984 840058379 16494614) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2564838300712207827) 863292292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3717400509854863056) 1424951027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3387788966490123725) 2141806088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2535326497483711196) 243627749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3780179331882810340) 1628554762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3987601335756088068) 306904984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1746253899940652212) 840058379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2071944874646151760) 16494614 2147483647).mpr (by norm_num)
theorem First04Slot1Cell26 : (word 995433694 2014536191 708541578 2054068767 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 863292292 1424951027 2141806088 243627749 1628554762 306904984 840058379 16494614) = (word 219816571 421975831 2064647376 1131118347 1333369899 80826633 1605636221 1542543194) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (7385105009230204600) 219816571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18064743536904969729) 421975831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6545246177030651743) 2064647376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9859016174464334102) 1131118347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5230200926875077658) 1333369899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12783018025142223537) 80826633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7535974483518668481) 1605636221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8006672245696398176) 1542543194 2147483647).mpr (by norm_num)
theorem First04Slot1Cell25 : (word 1071864536 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 219816571 421975831 2064647376 1131118347 1333369899 80826633 1605636221 1542543194) = (word 1230077736 167892309 205460277 1305004233 1903408075 526338893 1347822573 25511633) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1777650572646123849) 1230077736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25083112201938508290) 167892309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3569163225766208798) 205460277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10653492719954373225) 1305004233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (257128486078034382) 1903408075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16192992241913768445) 526338893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5444042806529876927) 1347822573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10808460006987828374) 25511633 2147483647).mpr (by norm_num)
theorem First04Slot1Cell24 : (word 1361360177 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1230077736 167892309 205460277 1305004233 1903408075 526338893 1347822573 25511633) = (word 1527402588 1793611506 199992076 167471018 768624441 1543881964 969255219 843370537) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1873068679056153672) 1527402588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15759762298144325200) 1793611506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5428032870264546501) 199992076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9652030178353060618) 167471018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5616305843804702311) 768624441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11012906395935333601) 1543881964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3688425073043428115) 969255219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7467613348058643099) 843370537 2147483647).mpr (by norm_num)
theorem First04Slot1Cell23 : (word 441436294 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1527402588 1793611506 199992076 167471018 768624441 1543881964 969255219 843370537) = (word 712309345 975442902 1665796009 1226236220 761793492 1763433842 2075053145 858911983) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3179045192993770521) 712309345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14847390892654527775) 975442902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-231087479477501609) 1665796009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11537734944924784543) 1226236220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-633389503373079392) 761793492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14704629723937976265) 1763433842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (921132328277623400) 2075053145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7885226349648285121) 858911983 2147483647).mpr (by norm_num)
theorem First04Slot1Cell22 : (word 1240239269 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 712309345 975442902 1665796009 1226236220 761793492 1763433842 2075053145 858911983) = (word 774483007 673028413 1218534358 1456863185 1412510401 499968207 1127516030 1825298786) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1441857699205697504) 774483007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26571971615012708971) 673028413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1030985442486633534) 1218534358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14432311965214980422) 1456863185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1090817219009083851) 1412510401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19384976716056386959) 499968207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3349645348052917785) 1127516030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12703066061805134545) 1825298786 2147483647).mpr (by norm_num)
theorem First04Slot1Cell21 : (word 2140982732 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 774483007 673028413 1218534358 1456863185 1412510401 499968207 1127516030 1825298786) = (word 659626599 995569654 32144761 149396770 417790010 649172314 1546210748 445911502) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7638511974232097088) 659626599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22542269874451429865) 995569654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1364406861889784793) 32144761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11783641180994522798) 149396770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2746326512568317170) 417790010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16180330614029380456) 649172314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2336810183437403334) 1546210748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11328855280737039894) 445911502 2147483647).mpr (by norm_num)
theorem First04Slot1Cell20 : (word 1333148652 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 659626599 995569654 32144761 149396770 417790010 649172314 1546210748 445911502) = (word 425002800 1341746066 1776948633 651963567 1141989712 1511358683 619635659 1698667574) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (598726728347996573) 425002800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12872048315393639443) 1341746066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (767006056539762102) 1776948633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7425128418305734340) 651963567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1719599859349513060) 1141989712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10945030596804239916) 1511358683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1711281888010666028) 619635659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4771195502640380454) 1698667574 2147483647).mpr (by norm_num)
theorem First04Slot1Cell19 : (word 1310751810 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 425002800 1341746066 1776948633 651963567 1141989712 1511358683 619635659 1698667574) = (word 1839264545 371486215 599214698 1581097633 390708304 1226856648 1475102691 1055540306) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7142459715352580691) 1839264545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20830618340076157947) 371486215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-796200059257445917) 599214698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12623373495324060671) 1581097633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4633741819700153450) 390708304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16207880841228217668) 1226856648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2220507073249714445) 1475102691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11681364848703253871) 1055540306 2147483647).mpr (by norm_num)
theorem First04Slot1Cell18 : (word 465943339 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1839264545 371486215 599214698 1581097633 390708304 1226856648 1475102691 1055540306) = (word 406918663 759547454 25971206 203483339 1878813906 1227935634 1980096658 1923293825) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5160209893298629338) 406918663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20096929057818050874) 759547454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (801849378540801664) 25971206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11586520959851018735) 203483339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (533630882644017127) 1878813906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15849031032415890446) 1227935634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (588756339139707656) 1980096658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10370154978022965371) 1923293825 2147483647).mpr (by norm_num)
theorem First04Slot1Cell17 : (word 1739108308 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 406918663 759547454 25971206 203483339 1878813906 1227935634 1980096658 1923293825) = (word 1682916049 1342825901 1528063158 2005973635 2146669885 1764354748 727941525 634752081) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5754507426333753637) 1682916049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21399736073399279745) 1342825901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (633605752971221648) 1528063158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12543811797165512132) 2005973635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1098915530901563149) 2146669885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17165752651061127308) 1764354748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2733401997201212496) 727941525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9283651731662126127) 634752081 2147483647).mpr (by norm_num)
theorem First04Slot1Cell16 : (word 1860522248 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1682916049 1342825901 1528063158 2005973635 2146669885 1764354748 727941525 634752081) = (word 308761754 1220244044 2067359508 439650506 1340532906 1514067456 1832545451 878798807) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4309928599659006193) 308761754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24006031431114315132) 1220244044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3268791634052988348) 2067359508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16618804419717288867) 439650506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (598273683228453677) 1340532906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18205950857054111308) 1514067456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2995892482859029501) 1832545451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14592217312139245354) 878798807 2147483647).mpr (by norm_num)
theorem First04Slot1Cell15 : (word 147754824 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 308761754 1220244044 2067359508 439650506 1340532906 1514067456 1832545451 878798807) = (word 920215921 2115704347 288023360 2009240677 1072209800 1413845285 2106117479 31580164) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1740582378529213578) 920215921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25583387528980213572) 2115704347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2673967945141662692) 288023360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13739609813705869242) 2009240677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1941647879525655197) 1072209800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18476213263066737917) 1413845285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5819858136344836383) 2106117479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11653147969119668053) 31580164 2147483647).mpr (by norm_num)
theorem First04Slot1Cell14 : (word 136869751 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 920215921 2115704347 288023360 2009240677 1072209800 1413845285 2106117479 31580164) = (word 1207745494 714422303 2109574076 1672409307 760740003 1682962099 50026561 1706806428) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2867746656666432353) 1207745494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23614179221957010003) 714422303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (317274894736763921) 2109574076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15372534195041764362) 1672409307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (738906586337360227) 760740003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18524445608608521323) 1682962099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (523611679896034344) 50026561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11679256782769860678) 1706806428 2147483647).mpr (by norm_num)
theorem First04Slot1Cell13 : (word 820233279 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1207745494 714422303 2109574076 1672409307 760740003 1682962099 50026561 1706806428) = (word 1388707639 1348362903 566083184 1458772185 1842855583 863703808 24330196 356823382) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10427204496996188745) 1388707639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20830784790363029958) 1348362903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-994826907770263029) 566083184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12841057057730323999) 1458772185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5428900264784009553) 1842855583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15671185997004315064) 863703808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (588757200472367288) 24330196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13641695728960183641) 356823382 2147483647).mpr (by norm_num)
theorem First04Slot1Cell12 : (word 1174995428 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1388707639 1348362903 566083184 1458772185 1842855583 863703808 24330196 356823382) = (word 1783211111 1230374756 1861996642 1019635496 2032188090 309033123 1211285595 956030270) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4287684410665633557) 1783211111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13381147863282565430) 1230374756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2447138908464470180) 1861996642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11027649171295452713) 1019635496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-440319963344313324) 2032188090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11033603419035992301) 309033123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1251500838006181272) 1211285595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9098180224443836369) 956030270 2147483647).mpr (by norm_num)
theorem First04Slot1Cell11 : (word 451288633 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1783211111 1230374756 1861996642 1019635496 2032188090 309033123 1211285595 956030270) = (word 92530628 1745170947 1170079855 1538924828 1461398017 1461719549 101709470 1651033689) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1959870602288181224) 92530628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24418438462554095918) 1745170947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6844942364629385933) 1170079855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13401420113513762796) 1538924828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4047626657350224897) 1461398017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18006943830902114805) 1461719549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6877000463299899300) 101709470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11422198495484914768) 1651033689 2147483647).mpr (by norm_num)
theorem First04Slot1Cell10 : (word 866599989 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 92530628 1745170947 1170079855 1538924828 1461398017 1461719549 101709470 1651033689) = (word 862331125 1674903910 2139070313 937423691 191268452 170238107 56084809 2132563620) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13124549689511925304) 862331125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18768853945838487281) 1674903910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3023653435931363078) 2139070313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13188718658757621708) 937423691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8581575640856770162) 191268452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14719937112482131703) 170238107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-937623293305946081) 56084809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12397468627211847314) 2132563620 2147483647).mpr (by norm_num)
theorem First04Slot1Cell9 : (word 1494676753 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 862331125 1674903910 2139070313 937423691 191268452 170238107 56084809 2132563620) = (word 1855332586 1625432439 321989213 2067076125 253164967 1602038174 391006330 56295932) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9405090578642677497) 1855332586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18878948678534635995) 1625432439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1262254648598067662) 321989213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9560945941265414337) 2067076125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7355900629169877259) 253164967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14856003329202776313) 1602038174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1201897179723221566) 391006330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10319585378401382790) 56295932 2147483647).mpr (by norm_num)
theorem First04Slot1Cell8 : (word 1252775699 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1855332586 1625432439 321989213 2067076125 253164967 1602038174 391006330 56295932) = (word 1772045369 784750098 1473018365 791881889 1349524093 1216022535 143350618 1365450453) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6893558604021566903) 1772045369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14043121209684522339) 784750098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1450613822559636182) 1473018365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11866653270113354769) 791881889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2075940427666650078) 1349524093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12760997471263043799) 1216022535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2498605525312928684) 143350618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10035167628980057919) 1365450453 2147483647).mpr (by norm_num)
theorem First04Slot1Cell7 : (word 1289987855 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1772045369 784750098 1473018365 791881889 1349524093 1216022535 143350618 1365450453) = (word 1963597917 433359280 936874936 1303311757 1609015397 877801202 832860713 1852074407) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4802466827280730972) 1963597917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17226580514873430594) 433359280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2330047668776834995) 936874936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11477437967880870784) 1303311757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-969860371368974813) 1609015397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14143981543797761634) 877801202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2852481945512204218) 832860713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10529704577608080537) 1852074407 2147483647).mpr (by norm_num)
theorem First04Slot1Cell6 : (word 1766392785 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1963597917 433359280 936874936 1303311757 1609015397 877801202 832860713 1852074407) = (word 1945085511 722048762 1232075093 1138755082 967523581 1022939850 40585808 1812372941) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7228608776967683826) 1945085511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21139619201900318627) 722048762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2747901764340217124) 1232075093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12650467011860696214) 1138755082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-811842149385258686) 967523581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16662231981366479709) 1022939850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2522653399563289218) 40585808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11518126205758171207) 1812372941 2147483647).mpr (by norm_num)
theorem First04Slot1Cell5 : (word 892024865 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1945085511 722048762 1232075093 1138755082 967523581 1022939850 40585808 1812372941) = (word 1802808671 1085372169 1176333218 755430567 430159599 586961473 1429595555 608421710) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8925217834306491892) 1802808671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17059320289935209519) 1085372169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (725444939482845946) 1176333218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11097105861691393708) 755430567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3481198957759881484) 430159599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14349226058265849880) 586961473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (996104677568292297) 1429595555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10760529370865573477) 608421710 2147483647).mpr (by norm_num)
theorem First04Slot1Cell4 : (word 113942827 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1802808671 1085372169 1176333218 755430567 430159599 586961473 1429595555 608421710) = (word 462459483 519410007 1146694243 2115132424 1972192193 1317815950 463622397 379795477) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1684469386289590884) 462459483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19145880763754211096) 519410007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3359117924208816762) 1146694243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10302543828558438905) 2115132424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3321927111745834378) 1972192193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15296934579810141347) 1317815950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3682458160375586973) 463622397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8413069104375710854) 379795477 2147483647).mpr (by norm_num)
theorem First04Slot1Cell3 : (word 1567386384 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 462459483 519410007 1146694243 2115132424 1972192193 1317815950 463622397 379795477) = (word 1547966274 1993011623 1500699730 1493641733 1044242503 172862393 337583771 286164364) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5370308815175389672) 1547966274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18006085748507673207) 1993011623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1886991174142720863) 1500699730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12100221303876610990) 1493641733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-781395987302316211) 1044242503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11815369317747026976) 172862393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1498721140997492923) 337583771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11598748345272661300) 286164364 2147483647).mpr (by norm_num)
theorem First04Slot1Cell2 : (word 1572523302 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1547966274 1993011623 1500699730 1493641733 1044242503 172862393 337583771 286164364) = (word 142511076 1885844616 1667012839 941750129 608879083 1912333674 1121870414 1497104812) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1050051513908224904) 142511076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17170476616989811072) 1885844616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3253151222488731981) 1667012839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10858491079037009721) 941750129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (244288102384991347) 608879083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13442212695338334964) 1912333674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2754078758274955834) 1121870414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9479658644512373515) 1497104812 2147483647).mpr (by norm_num)
theorem First04Slot1Cell1 : (word 933428794 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 142511076 1885844616 1667012839 941750129 608879083 1912333674 1121870414 1497104812) = (word 145094071 413046030 1666543089 1283725214 2037507486 1839397839 1037898050 334488119) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8140044415292640190) 145094071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23264616072729692908) 413046030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3039416855431100160) 1666543089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14169265900699346708) 1283725214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5839478283682061633) 2037507486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18356413197447385780) 1839397839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (717931484621560703) 1037898050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12697573175102419750) 334488119 2147483647).mpr (by norm_num)
theorem First04Slot1Cell0 : (word 135572358 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 145094071 413046030 1666543089 1283725214 2037507486 1839397839 1037898050 334488119) = (word 1379759048 752222331 361334254 427123042 788635140 1200613513 1099831139 932050808) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-697038429118646963) 1379759048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20909755522325495997) 752222331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2870408079816395788) 361334254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12996115950221552684) 427123042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1773808485902185261) 788635140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13770410769266721089) 1200613513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4140610076826225032) 1099831139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11830439093872993308) 932050808 2147483647).mpr (by norm_num)
def First04Slot1Tail29 : List WideExact := []
theorem First04Slot1Horner29 : horner PinnedGamma First04Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First04Slot1Tail28 : List WideExact := (word 1904901346 45982724 393394356 276322086 0 0 0 0) :: First04Slot1Tail29
theorem First04Slot1Horner28 : horner PinnedGamma First04Slot1Tail28 = (word 1904901346 45982724 393394356 276322086 0 0 0 0) := by
  rw [First04Slot1Tail28]
  exact horner_step _ _ _ _ _ First04Slot1Horner29 First04Slot1Cell28
def First04Slot1Tail27 : List WideExact := (word 1074197527 302747736 1280316451 1761897778 0 0 0 0) :: First04Slot1Tail28
theorem First04Slot1Horner27 : horner PinnedGamma First04Slot1Tail27 = (word 863292292 1424951027 2141806088 243627749 1628554762 306904984 840058379 16494614) := by
  rw [First04Slot1Tail27]
  exact horner_step _ _ _ _ _ First04Slot1Horner28 First04Slot1Cell27
def First04Slot1Tail26 : List WideExact := (word 995433694 2014536191 708541578 2054068767 0 0 0 0) :: First04Slot1Tail27
theorem First04Slot1Horner26 : horner PinnedGamma First04Slot1Tail26 = (word 219816571 421975831 2064647376 1131118347 1333369899 80826633 1605636221 1542543194) := by
  rw [First04Slot1Tail26]
  exact horner_step _ _ _ _ _ First04Slot1Horner27 First04Slot1Cell26
def First04Slot1Tail25 : List WideExact := (word 1071864536 0 0 0 0 0 0 0) :: First04Slot1Tail26
theorem First04Slot1Horner25 : horner PinnedGamma First04Slot1Tail25 = (word 1230077736 167892309 205460277 1305004233 1903408075 526338893 1347822573 25511633) := by
  rw [First04Slot1Tail25]
  exact horner_step _ _ _ _ _ First04Slot1Horner26 First04Slot1Cell25
def First04Slot1Tail24 : List WideExact := (word 1361360177 0 0 0 0 0 0 0) :: First04Slot1Tail25
theorem First04Slot1Horner24 : horner PinnedGamma First04Slot1Tail24 = (word 1527402588 1793611506 199992076 167471018 768624441 1543881964 969255219 843370537) := by
  rw [First04Slot1Tail24]
  exact horner_step _ _ _ _ _ First04Slot1Horner25 First04Slot1Cell24
def First04Slot1Tail23 : List WideExact := (word 441436294 0 0 0 0 0 0 0) :: First04Slot1Tail24
theorem First04Slot1Horner23 : horner PinnedGamma First04Slot1Tail23 = (word 712309345 975442902 1665796009 1226236220 761793492 1763433842 2075053145 858911983) := by
  rw [First04Slot1Tail23]
  exact horner_step _ _ _ _ _ First04Slot1Horner24 First04Slot1Cell23
def First04Slot1Tail22 : List WideExact := (word 1240239269 0 0 0 0 0 0 0) :: First04Slot1Tail23
theorem First04Slot1Horner22 : horner PinnedGamma First04Slot1Tail22 = (word 774483007 673028413 1218534358 1456863185 1412510401 499968207 1127516030 1825298786) := by
  rw [First04Slot1Tail22]
  exact horner_step _ _ _ _ _ First04Slot1Horner23 First04Slot1Cell22
def First04Slot1Tail21 : List WideExact := (word 2140982732 0 0 0 0 0 0 0) :: First04Slot1Tail22
theorem First04Slot1Horner21 : horner PinnedGamma First04Slot1Tail21 = (word 659626599 995569654 32144761 149396770 417790010 649172314 1546210748 445911502) := by
  rw [First04Slot1Tail21]
  exact horner_step _ _ _ _ _ First04Slot1Horner22 First04Slot1Cell21
def First04Slot1Tail20 : List WideExact := (word 1333148652 0 0 0 0 0 0 0) :: First04Slot1Tail21
theorem First04Slot1Horner20 : horner PinnedGamma First04Slot1Tail20 = (word 425002800 1341746066 1776948633 651963567 1141989712 1511358683 619635659 1698667574) := by
  rw [First04Slot1Tail20]
  exact horner_step _ _ _ _ _ First04Slot1Horner21 First04Slot1Cell20
def First04Slot1Tail19 : List WideExact := (word 1310751810 0 0 0 0 0 0 0) :: First04Slot1Tail20
theorem First04Slot1Horner19 : horner PinnedGamma First04Slot1Tail19 = (word 1839264545 371486215 599214698 1581097633 390708304 1226856648 1475102691 1055540306) := by
  rw [First04Slot1Tail19]
  exact horner_step _ _ _ _ _ First04Slot1Horner20 First04Slot1Cell19
def First04Slot1Tail18 : List WideExact := (word 465943339 0 0 0 0 0 0 0) :: First04Slot1Tail19
theorem First04Slot1Horner18 : horner PinnedGamma First04Slot1Tail18 = (word 406918663 759547454 25971206 203483339 1878813906 1227935634 1980096658 1923293825) := by
  rw [First04Slot1Tail18]
  exact horner_step _ _ _ _ _ First04Slot1Horner19 First04Slot1Cell18
def First04Slot1Tail17 : List WideExact := (word 1739108308 0 0 0 0 0 0 0) :: First04Slot1Tail18
theorem First04Slot1Horner17 : horner PinnedGamma First04Slot1Tail17 = (word 1682916049 1342825901 1528063158 2005973635 2146669885 1764354748 727941525 634752081) := by
  rw [First04Slot1Tail17]
  exact horner_step _ _ _ _ _ First04Slot1Horner18 First04Slot1Cell17
def First04Slot1Tail16 : List WideExact := (word 1860522248 0 0 0 0 0 0 0) :: First04Slot1Tail17
theorem First04Slot1Horner16 : horner PinnedGamma First04Slot1Tail16 = (word 308761754 1220244044 2067359508 439650506 1340532906 1514067456 1832545451 878798807) := by
  rw [First04Slot1Tail16]
  exact horner_step _ _ _ _ _ First04Slot1Horner17 First04Slot1Cell16
def First04Slot1Tail15 : List WideExact := (word 147754824 0 0 0 0 0 0 0) :: First04Slot1Tail16
theorem First04Slot1Horner15 : horner PinnedGamma First04Slot1Tail15 = (word 920215921 2115704347 288023360 2009240677 1072209800 1413845285 2106117479 31580164) := by
  rw [First04Slot1Tail15]
  exact horner_step _ _ _ _ _ First04Slot1Horner16 First04Slot1Cell15
def First04Slot1Tail14 : List WideExact := (word 136869751 0 0 0 0 0 0 0) :: First04Slot1Tail15
theorem First04Slot1Horner14 : horner PinnedGamma First04Slot1Tail14 = (word 1207745494 714422303 2109574076 1672409307 760740003 1682962099 50026561 1706806428) := by
  rw [First04Slot1Tail14]
  exact horner_step _ _ _ _ _ First04Slot1Horner15 First04Slot1Cell14
def First04Slot1Tail13 : List WideExact := (word 820233279 0 0 0 0 0 0 0) :: First04Slot1Tail14
theorem First04Slot1Horner13 : horner PinnedGamma First04Slot1Tail13 = (word 1388707639 1348362903 566083184 1458772185 1842855583 863703808 24330196 356823382) := by
  rw [First04Slot1Tail13]
  exact horner_step _ _ _ _ _ First04Slot1Horner14 First04Slot1Cell13
def First04Slot1Tail12 : List WideExact := (word 1174995428 0 0 0 0 0 0 0) :: First04Slot1Tail13
theorem First04Slot1Horner12 : horner PinnedGamma First04Slot1Tail12 = (word 1783211111 1230374756 1861996642 1019635496 2032188090 309033123 1211285595 956030270) := by
  rw [First04Slot1Tail12]
  exact horner_step _ _ _ _ _ First04Slot1Horner13 First04Slot1Cell12
def First04Slot1Tail11 : List WideExact := (word 451288633 0 0 0 0 0 0 0) :: First04Slot1Tail12
theorem First04Slot1Horner11 : horner PinnedGamma First04Slot1Tail11 = (word 92530628 1745170947 1170079855 1538924828 1461398017 1461719549 101709470 1651033689) := by
  rw [First04Slot1Tail11]
  exact horner_step _ _ _ _ _ First04Slot1Horner12 First04Slot1Cell11
def First04Slot1Tail10 : List WideExact := (word 866599989 0 0 0 0 0 0 0) :: First04Slot1Tail11
theorem First04Slot1Horner10 : horner PinnedGamma First04Slot1Tail10 = (word 862331125 1674903910 2139070313 937423691 191268452 170238107 56084809 2132563620) := by
  rw [First04Slot1Tail10]
  exact horner_step _ _ _ _ _ First04Slot1Horner11 First04Slot1Cell10
def First04Slot1Tail9 : List WideExact := (word 1494676753 0 0 0 0 0 0 0) :: First04Slot1Tail10
theorem First04Slot1Horner9 : horner PinnedGamma First04Slot1Tail9 = (word 1855332586 1625432439 321989213 2067076125 253164967 1602038174 391006330 56295932) := by
  rw [First04Slot1Tail9]
  exact horner_step _ _ _ _ _ First04Slot1Horner10 First04Slot1Cell9
def First04Slot1Tail8 : List WideExact := (word 1252775699 0 0 0 0 0 0 0) :: First04Slot1Tail9
theorem First04Slot1Horner8 : horner PinnedGamma First04Slot1Tail8 = (word 1772045369 784750098 1473018365 791881889 1349524093 1216022535 143350618 1365450453) := by
  rw [First04Slot1Tail8]
  exact horner_step _ _ _ _ _ First04Slot1Horner9 First04Slot1Cell8
def First04Slot1Tail7 : List WideExact := (word 1289987855 0 0 0 0 0 0 0) :: First04Slot1Tail8
theorem First04Slot1Horner7 : horner PinnedGamma First04Slot1Tail7 = (word 1963597917 433359280 936874936 1303311757 1609015397 877801202 832860713 1852074407) := by
  rw [First04Slot1Tail7]
  exact horner_step _ _ _ _ _ First04Slot1Horner8 First04Slot1Cell7
def First04Slot1Tail6 : List WideExact := (word 1766392785 0 0 0 0 0 0 0) :: First04Slot1Tail7
theorem First04Slot1Horner6 : horner PinnedGamma First04Slot1Tail6 = (word 1945085511 722048762 1232075093 1138755082 967523581 1022939850 40585808 1812372941) := by
  rw [First04Slot1Tail6]
  exact horner_step _ _ _ _ _ First04Slot1Horner7 First04Slot1Cell6
def First04Slot1Tail5 : List WideExact := (word 892024865 0 0 0 0 0 0 0) :: First04Slot1Tail6
theorem First04Slot1Horner5 : horner PinnedGamma First04Slot1Tail5 = (word 1802808671 1085372169 1176333218 755430567 430159599 586961473 1429595555 608421710) := by
  rw [First04Slot1Tail5]
  exact horner_step _ _ _ _ _ First04Slot1Horner6 First04Slot1Cell5
def First04Slot1Tail4 : List WideExact := (word 113942827 0 0 0 0 0 0 0) :: First04Slot1Tail5
theorem First04Slot1Horner4 : horner PinnedGamma First04Slot1Tail4 = (word 462459483 519410007 1146694243 2115132424 1972192193 1317815950 463622397 379795477) := by
  rw [First04Slot1Tail4]
  exact horner_step _ _ _ _ _ First04Slot1Horner5 First04Slot1Cell4
def First04Slot1Tail3 : List WideExact := (word 1567386384 0 0 0 0 0 0 0) :: First04Slot1Tail4
theorem First04Slot1Horner3 : horner PinnedGamma First04Slot1Tail3 = (word 1547966274 1993011623 1500699730 1493641733 1044242503 172862393 337583771 286164364) := by
  rw [First04Slot1Tail3]
  exact horner_step _ _ _ _ _ First04Slot1Horner4 First04Slot1Cell3
def First04Slot1Tail2 : List WideExact := (word 1572523302 0 0 0 0 0 0 0) :: First04Slot1Tail3
theorem First04Slot1Horner2 : horner PinnedGamma First04Slot1Tail2 = (word 142511076 1885844616 1667012839 941750129 608879083 1912333674 1121870414 1497104812) := by
  rw [First04Slot1Tail2]
  exact horner_step _ _ _ _ _ First04Slot1Horner3 First04Slot1Cell2
def First04Slot1Tail1 : List WideExact := (word 933428794 0 0 0 0 0 0 0) :: First04Slot1Tail2
theorem First04Slot1Horner1 : horner PinnedGamma First04Slot1Tail1 = (word 145094071 413046030 1666543089 1283725214 2037507486 1839397839 1037898050 334488119) := by
  rw [First04Slot1Tail1]
  exact horner_step _ _ _ _ _ First04Slot1Horner2 First04Slot1Cell1
def First04Slot1Tail0 : List WideExact := (word 135572358 0 0 0 0 0 0 0) :: First04Slot1Tail1
theorem First04Slot1Horner0 : horner PinnedGamma First04Slot1Tail0 = (word 1379759048 752222331 361334254 427123042 788635140 1200613513 1099831139 932050808) := by
  rw [First04Slot1Tail0]
  exact horner_step _ _ _ _ _ First04Slot1Horner1 First04Slot1Cell0
theorem First04Slot1Spine : List.ofFn First04Slot1 = First04Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First04Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨208154,by omega⟩ : Fin 262144) 1) = (word 1379759048 752222331 361334254 427123042 788635140 1200613513 1099831139 932050808) := by
  rw [first_batched_horner,First04Word1,First04Slot1Spine,First04Slot1Horner0]
#print axioms First04Slot1Actual
end AspisRefine.PinnedArithmetic
