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
theorem First10Slot1Cell28 : (word 276015046 1438503971 189821015 497840011 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 276015046 1438503971 189821015 497840011 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First10Slot1Cell27 : (word 393688820 445721177 1612215419 922411512 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 276015046 1438503971 189821015 497840011 0 0 0 0) = (word 814919815 1667286274 503689983 2078043081 253049610 1594819669 1136959056 1763297554) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2131163642346240867) 814919815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4060337894583063911) 1667286274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1026968488850833460) 503689983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3461834073725901898) 2078043081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2299041066035911071) 253049610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4192511593825791531) 1594819669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-833972560903644783) 1136959056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2492018784704851279) 1763297554 2147483647).mpr (by norm_num)
theorem First10Slot1Cell26 : (word 911654610 1206566582 620099061 1859804154 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 814919815 1667286274 503689983 2078043081 253049610 1594819669 1136959056 1763297554) = (word 431942513 17740675 1548742587 1534746799 1351757876 2098486759 1506044461 534776670) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14895084155847386189) 431942513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22048202459746716890) 17740675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4973290497455338892) 1548742587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14083219665041429846) 1534746799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8255552560116176169) 1351757876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18145909570657971370) 2098486759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3351455384223485949) 1506044461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12890036417150505908) 534776670 2147483647).mpr (by norm_num)
theorem First10Slot1Cell25 : (word 896944535 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 431942513 17740675 1548742587 1534746799 1351757876 2098486759 1506044461 534776670) = (word 2062299923 14371884 1344121245 1667496350 1326690262 550876659 586669729 2078659066) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2072633978594843053) 2062299923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22867971874180339106) 14371884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1659879561246769736) 1344121245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13282881275480730962) 1667496350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1693454117282969790) 1326690262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15334957872957376528) 550876659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3008552232719667711) 586669729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12478822005707797753) 2078659066 2147483647).mpr (by norm_num)
theorem First10Slot1Cell24 : (word 1596151457 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2062299923 14371884 1344121245 1667496350 1326690262 550876659 586669729 2078659066) = (word 183424012 349233529 353626319 1967304583 1866246302 1241709603 1824092280 717468276) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8580278839914700712) 183424012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21430658333683934473) 349233529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2855167562312104260) 353626319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11623110893946504184) 1967304583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1615577475057449234) 1866246302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15978199208121797908) 1241709603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2351108600135929559) 1824092280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11946055483601837595) 717468276 2147483647).mpr (by norm_num)
theorem First10Slot1Cell23 : (word 1800407492 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 183424012 349233529 353626319 1967304583 1866246302 1241709603 1824092280 717468276) = (word 109229625 1140976720 1016388015 895751534 1939830160 1879207048 1739542550 224251721) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5247155033947636318) 109229625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22074420036449188905) 1140976720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1341921186524032324) 1016388015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12920307447931324181) 895751534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (318970895547042019) 1939830160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14907395806460838276) 1879207048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1461554043772885189) 1739542550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11221691330371970472) 224251721 2147483647).mpr (by norm_num)
theorem First10Slot1Cell22 : (word 189120345 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 109229625 1140976720 1016388015 895751534 1939830160 1879207048 1739542550 224251721) = (word 185248393 134384259 1140181698 844741604 262090267 1278351996 79912251 1707420097) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (623326619288578565) 185248393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21941412624993578350) 134384259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2208266585778101565) 1140181698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14025093518319645539) 844741604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2413521033918289131) 262090267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15896799723134684218) 1278351996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3926471059591142394) 79912251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10962688261960406007) 1707420097 2147483647).mpr (by norm_num)
theorem First10Slot1Cell21 : (word 1668936619 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 185248393 134384259 1140181698 844741604 262090267 1278351996 79912251 1707420097) = (word 1179037428 482079892 326059758 944940609 1176712443 930994342 638895482 1961700772) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10536776747180164041) 1179037428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12765694408107113910) 482079892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3131610956109793772) 326059758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7421572756909929484) 944940609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6522207239079835944) 1176712443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9586440945443411493) 930994342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1000120358250541616) 638895482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8455513055088682237) 1961700772 2147483647).mpr (by norm_num)
theorem First10Slot1Cell20 : (word 548375560 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1179037428 482079892 326059758 944940609 1176712443 930994342 638895482 1961700772) = (word 1469229051 1331987444 1999760096 919466832 2132087618 1631324836 1992753337 612521739) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10140213891124873828) 1469229051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16191398068971484781) 1331987444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-463266768890257351) 1999760096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10222733226834726884) 919466832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4010820167026627930) 2132087618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13468302471737245479) 1631324836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (114903113832763694) 1992753337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9189690839523240135) 612521739 2147483647).mpr (by norm_num)
theorem First10Slot1Cell19 : (word 1047934335 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1469229051 1331987444 1999760096 919466832 2132087618 1631324836 1992753337 612521739) = (word 1046539779 1958972518 80395310 1091350241 401332424 1402708561 1257204744 1561364058) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3816716010332981256) 1046539779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29197419251207464998) 1958972518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6005412319979091661) 80395310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17055538113824803780) 1091350241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5590214496946944984) 401332424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21657947842874615980) 1402708561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7370976017421794498) 1257204744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13820872001062261408) 1561364058 2147483647).mpr (by norm_num)
theorem First10Slot1Cell18 : (word 1352135603 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1046539779 1958972518 80395310 1091350241 401332424 1402708561 1257204744 1561364058) = (word 1021122830 442845031 456454335 1967878251 734107328 435973204 468557993 23291551) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10593513619626620394) 1021122830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19004636505754384119) 442845031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3542499054530860802) 456454335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12876088767846896482) 1967878251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5699449438381892380) 734107328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17218557140161214293) 435973204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1883618231278269884) 468557993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10168980091051471765) 23291551 2147483647).mpr (by norm_num)
theorem First10Slot1Cell17 : (word 1025966353 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1021122830 442845031 456454335 1967878251 734107328 435973204 468557993 23291551) = (word 907983834 702369832 158328960 320731789 695664307 566821382 990447056 717929987) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3612080614471099336) 907983834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11847665730718176698) 702369832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1470415203964287699) 158328960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7596867298019966318) 320731789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (320742847484525276) 695664307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8147119964452044066) 566821382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-155470513607953144) 990447056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7350172795185700756) 717929987 2147483647).mpr (by norm_num)
theorem First10Slot1Cell16 : (word 1646729747 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 907983834 702369832 158328960 320731789 695664307 566821382 990447056 717929987) = (word 379859266 932902438 78388631 359823412 571121871 1681470176 73334833 1229792702) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1504644183646317290) 379859266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11710481576475425854) 932902438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1161953474622779528) 78388631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7149279109854775617) 359823412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (730801428813183169) 571121871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9952194068823841617) 1681470176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1545619351052793592) 73334833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5234239417946055604) 1229792702 2147483647).mpr (by norm_num)
theorem First10Slot1Cell15 : (word 1662741391 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 379859266 932902438 78388631 359823412 571121871 1681470176 73334833 1229792702) = (word 1135993004 1202762090 1053876346 781195792 2031756389 393535651 563364341 599209902) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9677225582625115271) 1135993004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8871932922579505519) 1202762090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3815201319296859327) 1053876346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8142020906480537678) 781195792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5930165976934743686) 2031756389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8974187387141714142) 393535651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2098097273516842325) 563364341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6753583287966637885) 599209902 2147483647).mpr (by norm_num)
theorem First10Slot1Cell14 : (word 24582311 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1135993004 1202762090 1053876346 781195792 2031756389 393535651 563364341 599209902) = (word 725090062 297282879 291329030 487291352 1329159765 1598816589 2248435 357719425) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (65238870293770814) 725090062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16286724821929953629) 297282879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4691832779894413801) 291329030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10496210194344143543) 487291352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1967047768750991177) 1329159765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12406856847509683240) 1598816589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4465463663631878108) 2248435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8449461369405527245) 357719425 2147483647).mpr (by norm_num)
theorem First10Slot1Cell13 : (word 1307177689 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 725090062 297282879 291329030 487291352 1329159765 1598816589 2248435 357719425) = (word 1853849096 643082678 779377775 2010758665 340324462 1362439906 887683663 312201812) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3362795057457031523) 1853849096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7900964567739068129) 643082678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (550169129851497630) 779377775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7790105551226123925) 2010758665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-249930101469688669) 340324462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6913147710318334067) 1362439906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (647480021403851523) 887683663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6329505608708782769) 312201812 2147483647).mpr (by norm_num)
theorem First10Slot1Cell12 : (word 522714660 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1853849096 643082678 779377775 2010758665 340324462 1362439906 887683663 312201812) = (word 1347898611 203040076 1394504880 1079532416 1773602248 1808359443 858509553 1252474817) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4357157695367232350) 1347898611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17255428585891230600) 203040076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (761664948647133240) 1394504880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11283246070192935540) 1079532416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (622092835687156098) 1773602248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13505431023209382949) 1808359443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-203497714194726623) 858509553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10381928403975484926) 1252474817 2147483647).mpr (by norm_num)
theorem First10Slot1Cell11 : (word 9637197 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1347898611 203040076 1394504880 1079532416 1773602248 1808359443 858509553 1252474817) = (word 861946768 31506726 1237052416 1348202537 675761691 1477270620 158034089 1895809126) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4209062799739751373) 861946768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21168494657169362345) 31506726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2662678401220113460) 1237052416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13394572024195958675) 1348202537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (680480821154689716) 675761691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15846961363088174477) 1477270620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3434126730986158214) 158034089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12197828232786016279) 1895809126 2147483647).mpr (by norm_num)
theorem First10Slot1Cell10 : (word 117890824 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 861946768 31506726 1237052416 1348202537 675761691 1477270620 158034089 1895809126) = (word 1278583068 917097675 619434307 51932448 1873245534 1074815517 490963354 822566712) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11711999838759918407) 1278583068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16490209057848152382) 917097675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1917306288134219498) 619434307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10020919556852515489) 51932448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5765577094458353404) 1873245534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12444977984549781254) 1074815517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-603661992745187233) 490963354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10899909280337419195) 822566712 2147483647).mpr (by norm_num)
theorem First10Slot1Cell9 : (word 403046313 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1278583068 917097675 619434307 51932448 1873245534 1074815517 490963354 822566712) = (word 891854191 93504742 1494841017 1942555977 1983585589 509936694 779913739 406384189) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-602439094896610364) 891854191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13405754393345468339) 93504742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3387319555982695512) 1494841017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10034382030646966962) 1942555977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1705938971535716428) 1983585589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11680372848151689667) 509936694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3771363350170002450) 779913739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7350830201895527421) 406384189 2147483647).mpr (by norm_num)
theorem First10Slot1Cell8 : (word 297653823 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 891854191 93504742 1494841017 1942555977 1983585589 509936694 779913739 406384189) = (word 121874796 1428896010 1081103982 1467191823 1884024949 524782792 494996903 1365927803) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-993882502888579286) 121874796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19490298759667274268) 1428896010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5169601738423147429) 1081103982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10759205675689234672) 1467191823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2762679259244653609) 1884024949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12059021023833689424) 524782792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4158116979239541485) 494996903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10664494826347207780) 1365927803 2147483647).mpr (by norm_num)
theorem First10Slot1Cell7 : (word 1179561430 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 121874796 1428896010 1081103982 1467191823 1884024949 524782792 494996903 1365927803) = (word 300618834 635590045 962568942 1684217218 1161802440 918447207 1737284294 872131743) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8345414531919589138) 300618834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18930961053597680651) 635590045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (443056738826159979) 962568942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11613523055636910624) 1684217218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4693216200291581613) 1161802440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13657303035077815012) 918447207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1493004178004143103) 1737284294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10687394066751630350) 872131743 2147483647).mpr (by norm_num)
theorem First10Slot1Cell6 : (word 1486239607 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 300618834 635590045 962568942 1684217218 1161802440 918447207 1737284294 872131743) = (word 1407672881 972123053 687549314 1526549940 1698487492 13947114 954426924 1554883300) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4113738888469200475) 1407672881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22480050712611851679) 972123053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1077063856835406788) 687549314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11881743206791278773) 1526549940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-247408252082795070) 1698487492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15397982078611198634) 13947114 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1995656663633192921) 954426924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10818924159458119291) 1554883300 2147483647).mpr (by norm_num)
theorem First10Slot1Cell5 : (word 2118091543 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1407672881 972123053 687549314 1526549940 1698487492 13947114 954426924 1554883300) = (word 1740813104 934329465 1104385113 2094120738 1307552638 1467549275 79883326 1818395684) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6478045618147165304) 1740813104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20216859409723117419) 934329465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2946927917949019569) 1104385113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11386922387649121271) 2094120738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1224760014780097284) 1307552638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15319929465484763388) 1467549275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2373512094837512932) 79883326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10088971230185787488) 1818395684 2147483647).mpr (by norm_num)
theorem First10Slot1Cell4 : (word 706400316 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1740813104 934329465 1104385113 2094120738 1307552638 1467549275 79883326 1818395684) = (word 683314570 1162302088 693532145 441259776 622661493 631744183 1028417633 137796660) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13317144428404896217) 683314570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20217439653590058501) 1162302088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-767227906309885600) 693532145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13980936647781420896) 441259776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5758933887259197650) 622661493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16279690305786969739) 631744183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-800688879471057672) 1028417633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13664704628744325957) 137796660 2147483647).mpr (by norm_num)
theorem First10Slot1Cell3 : (word 819923917 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 683314570 1162302088 693532145 441259776 622661493 631744183 1028417633 137796660) = (word 302379902 1750284320 126776778 2139144358 368371177 71075678 2113962469 1922164445) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1554801143100370096) 302379902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12963040966759368182) 1750284320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1743062311178682858) 126776778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7819250690457969279) 2139144358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1841392158085022998) 368371177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10325501354413747663) 71075678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2455171914895423027) 2113962469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5822170926656578468) 1922164445 2147483647).mpr (by norm_num)
theorem First10Slot1Cell2 : (word 398659573 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 302379902 1750284320 126776778 2139144358 368371177 71075678 2113962469 1922164445) = (word 537465598 1968849115 1292086175 415171075 135735194 1531305426 1465081251 1715731670) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12515676724451979688) 537465598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24663848390683726327) 1968849115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3120569311490431453) 1292086175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12322418143660799481) 415171075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6687450658591450754) 135735194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18720369077820171475) 1531305426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1836893826551166964) 1465081251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10922310911513087237) 1715731670 2147483647).mpr (by norm_num)
theorem First10Slot1Cell1 : (word 1909643819 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 537465598 1968849115 1292086175 415171075 135735194 1531305426 1465081251 1715731670) = (word 963256532 1332588284 397987453 1612891170 1352436721 1422191898 871973396 1955659849) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6842511146867156965) 963256532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22345650854799231193) 1332588284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2918492692487212602) 397987453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12878220527263646067) 1612891170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4951432135634676087) 1352436721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18773369543202184402) 1422191898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (880675700112600656) 871973396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10811348612793876407) 1955659849 2147483647).mpr (by norm_num)
theorem First10Slot1Cell0 : (word 620049820 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 963256532 1332588284 397987453 1612891170 1352436721 1422191898 871973396 1955659849) = (word 1233990618 1431935592 38545075 491659409 266634739 1510480928 598551754 2050186969) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13314998436708354834) 1233990618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20983727669547843613) 1431935592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2229246995171907747) 38545075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14060120144480237312) 491659409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6404019264149008093) 266634739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17290915451670152225) 1510480928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1154027783967143654) 598551754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12353266582528729556) 2050186969 2147483647).mpr (by norm_num)
def First10Slot1Tail29 : List WideExact := []
theorem First10Slot1Horner29 : horner PinnedGamma First10Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First10Slot1Tail28 : List WideExact := (word 276015046 1438503971 189821015 497840011 0 0 0 0) :: First10Slot1Tail29
theorem First10Slot1Horner28 : horner PinnedGamma First10Slot1Tail28 = (word 276015046 1438503971 189821015 497840011 0 0 0 0) := by
  rw [First10Slot1Tail28]
  exact horner_step _ _ _ _ _ First10Slot1Horner29 First10Slot1Cell28
def First10Slot1Tail27 : List WideExact := (word 393688820 445721177 1612215419 922411512 0 0 0 0) :: First10Slot1Tail28
theorem First10Slot1Horner27 : horner PinnedGamma First10Slot1Tail27 = (word 814919815 1667286274 503689983 2078043081 253049610 1594819669 1136959056 1763297554) := by
  rw [First10Slot1Tail27]
  exact horner_step _ _ _ _ _ First10Slot1Horner28 First10Slot1Cell27
def First10Slot1Tail26 : List WideExact := (word 911654610 1206566582 620099061 1859804154 0 0 0 0) :: First10Slot1Tail27
theorem First10Slot1Horner26 : horner PinnedGamma First10Slot1Tail26 = (word 431942513 17740675 1548742587 1534746799 1351757876 2098486759 1506044461 534776670) := by
  rw [First10Slot1Tail26]
  exact horner_step _ _ _ _ _ First10Slot1Horner27 First10Slot1Cell26
def First10Slot1Tail25 : List WideExact := (word 896944535 0 0 0 0 0 0 0) :: First10Slot1Tail26
theorem First10Slot1Horner25 : horner PinnedGamma First10Slot1Tail25 = (word 2062299923 14371884 1344121245 1667496350 1326690262 550876659 586669729 2078659066) := by
  rw [First10Slot1Tail25]
  exact horner_step _ _ _ _ _ First10Slot1Horner26 First10Slot1Cell25
def First10Slot1Tail24 : List WideExact := (word 1596151457 0 0 0 0 0 0 0) :: First10Slot1Tail25
theorem First10Slot1Horner24 : horner PinnedGamma First10Slot1Tail24 = (word 183424012 349233529 353626319 1967304583 1866246302 1241709603 1824092280 717468276) := by
  rw [First10Slot1Tail24]
  exact horner_step _ _ _ _ _ First10Slot1Horner25 First10Slot1Cell24
def First10Slot1Tail23 : List WideExact := (word 1800407492 0 0 0 0 0 0 0) :: First10Slot1Tail24
theorem First10Slot1Horner23 : horner PinnedGamma First10Slot1Tail23 = (word 109229625 1140976720 1016388015 895751534 1939830160 1879207048 1739542550 224251721) := by
  rw [First10Slot1Tail23]
  exact horner_step _ _ _ _ _ First10Slot1Horner24 First10Slot1Cell23
def First10Slot1Tail22 : List WideExact := (word 189120345 0 0 0 0 0 0 0) :: First10Slot1Tail23
theorem First10Slot1Horner22 : horner PinnedGamma First10Slot1Tail22 = (word 185248393 134384259 1140181698 844741604 262090267 1278351996 79912251 1707420097) := by
  rw [First10Slot1Tail22]
  exact horner_step _ _ _ _ _ First10Slot1Horner23 First10Slot1Cell22
def First10Slot1Tail21 : List WideExact := (word 1668936619 0 0 0 0 0 0 0) :: First10Slot1Tail22
theorem First10Slot1Horner21 : horner PinnedGamma First10Slot1Tail21 = (word 1179037428 482079892 326059758 944940609 1176712443 930994342 638895482 1961700772) := by
  rw [First10Slot1Tail21]
  exact horner_step _ _ _ _ _ First10Slot1Horner22 First10Slot1Cell21
def First10Slot1Tail20 : List WideExact := (word 548375560 0 0 0 0 0 0 0) :: First10Slot1Tail21
theorem First10Slot1Horner20 : horner PinnedGamma First10Slot1Tail20 = (word 1469229051 1331987444 1999760096 919466832 2132087618 1631324836 1992753337 612521739) := by
  rw [First10Slot1Tail20]
  exact horner_step _ _ _ _ _ First10Slot1Horner21 First10Slot1Cell20
def First10Slot1Tail19 : List WideExact := (word 1047934335 0 0 0 0 0 0 0) :: First10Slot1Tail20
theorem First10Slot1Horner19 : horner PinnedGamma First10Slot1Tail19 = (word 1046539779 1958972518 80395310 1091350241 401332424 1402708561 1257204744 1561364058) := by
  rw [First10Slot1Tail19]
  exact horner_step _ _ _ _ _ First10Slot1Horner20 First10Slot1Cell19
def First10Slot1Tail18 : List WideExact := (word 1352135603 0 0 0 0 0 0 0) :: First10Slot1Tail19
theorem First10Slot1Horner18 : horner PinnedGamma First10Slot1Tail18 = (word 1021122830 442845031 456454335 1967878251 734107328 435973204 468557993 23291551) := by
  rw [First10Slot1Tail18]
  exact horner_step _ _ _ _ _ First10Slot1Horner19 First10Slot1Cell18
def First10Slot1Tail17 : List WideExact := (word 1025966353 0 0 0 0 0 0 0) :: First10Slot1Tail18
theorem First10Slot1Horner17 : horner PinnedGamma First10Slot1Tail17 = (word 907983834 702369832 158328960 320731789 695664307 566821382 990447056 717929987) := by
  rw [First10Slot1Tail17]
  exact horner_step _ _ _ _ _ First10Slot1Horner18 First10Slot1Cell17
def First10Slot1Tail16 : List WideExact := (word 1646729747 0 0 0 0 0 0 0) :: First10Slot1Tail17
theorem First10Slot1Horner16 : horner PinnedGamma First10Slot1Tail16 = (word 379859266 932902438 78388631 359823412 571121871 1681470176 73334833 1229792702) := by
  rw [First10Slot1Tail16]
  exact horner_step _ _ _ _ _ First10Slot1Horner17 First10Slot1Cell16
def First10Slot1Tail15 : List WideExact := (word 1662741391 0 0 0 0 0 0 0) :: First10Slot1Tail16
theorem First10Slot1Horner15 : horner PinnedGamma First10Slot1Tail15 = (word 1135993004 1202762090 1053876346 781195792 2031756389 393535651 563364341 599209902) := by
  rw [First10Slot1Tail15]
  exact horner_step _ _ _ _ _ First10Slot1Horner16 First10Slot1Cell15
def First10Slot1Tail14 : List WideExact := (word 24582311 0 0 0 0 0 0 0) :: First10Slot1Tail15
theorem First10Slot1Horner14 : horner PinnedGamma First10Slot1Tail14 = (word 725090062 297282879 291329030 487291352 1329159765 1598816589 2248435 357719425) := by
  rw [First10Slot1Tail14]
  exact horner_step _ _ _ _ _ First10Slot1Horner15 First10Slot1Cell14
def First10Slot1Tail13 : List WideExact := (word 1307177689 0 0 0 0 0 0 0) :: First10Slot1Tail14
theorem First10Slot1Horner13 : horner PinnedGamma First10Slot1Tail13 = (word 1853849096 643082678 779377775 2010758665 340324462 1362439906 887683663 312201812) := by
  rw [First10Slot1Tail13]
  exact horner_step _ _ _ _ _ First10Slot1Horner14 First10Slot1Cell13
def First10Slot1Tail12 : List WideExact := (word 522714660 0 0 0 0 0 0 0) :: First10Slot1Tail13
theorem First10Slot1Horner12 : horner PinnedGamma First10Slot1Tail12 = (word 1347898611 203040076 1394504880 1079532416 1773602248 1808359443 858509553 1252474817) := by
  rw [First10Slot1Tail12]
  exact horner_step _ _ _ _ _ First10Slot1Horner13 First10Slot1Cell12
def First10Slot1Tail11 : List WideExact := (word 9637197 0 0 0 0 0 0 0) :: First10Slot1Tail12
theorem First10Slot1Horner11 : horner PinnedGamma First10Slot1Tail11 = (word 861946768 31506726 1237052416 1348202537 675761691 1477270620 158034089 1895809126) := by
  rw [First10Slot1Tail11]
  exact horner_step _ _ _ _ _ First10Slot1Horner12 First10Slot1Cell11
def First10Slot1Tail10 : List WideExact := (word 117890824 0 0 0 0 0 0 0) :: First10Slot1Tail11
theorem First10Slot1Horner10 : horner PinnedGamma First10Slot1Tail10 = (word 1278583068 917097675 619434307 51932448 1873245534 1074815517 490963354 822566712) := by
  rw [First10Slot1Tail10]
  exact horner_step _ _ _ _ _ First10Slot1Horner11 First10Slot1Cell10
def First10Slot1Tail9 : List WideExact := (word 403046313 0 0 0 0 0 0 0) :: First10Slot1Tail10
theorem First10Slot1Horner9 : horner PinnedGamma First10Slot1Tail9 = (word 891854191 93504742 1494841017 1942555977 1983585589 509936694 779913739 406384189) := by
  rw [First10Slot1Tail9]
  exact horner_step _ _ _ _ _ First10Slot1Horner10 First10Slot1Cell9
def First10Slot1Tail8 : List WideExact := (word 297653823 0 0 0 0 0 0 0) :: First10Slot1Tail9
theorem First10Slot1Horner8 : horner PinnedGamma First10Slot1Tail8 = (word 121874796 1428896010 1081103982 1467191823 1884024949 524782792 494996903 1365927803) := by
  rw [First10Slot1Tail8]
  exact horner_step _ _ _ _ _ First10Slot1Horner9 First10Slot1Cell8
def First10Slot1Tail7 : List WideExact := (word 1179561430 0 0 0 0 0 0 0) :: First10Slot1Tail8
theorem First10Slot1Horner7 : horner PinnedGamma First10Slot1Tail7 = (word 300618834 635590045 962568942 1684217218 1161802440 918447207 1737284294 872131743) := by
  rw [First10Slot1Tail7]
  exact horner_step _ _ _ _ _ First10Slot1Horner8 First10Slot1Cell7
def First10Slot1Tail6 : List WideExact := (word 1486239607 0 0 0 0 0 0 0) :: First10Slot1Tail7
theorem First10Slot1Horner6 : horner PinnedGamma First10Slot1Tail6 = (word 1407672881 972123053 687549314 1526549940 1698487492 13947114 954426924 1554883300) := by
  rw [First10Slot1Tail6]
  exact horner_step _ _ _ _ _ First10Slot1Horner7 First10Slot1Cell6
def First10Slot1Tail5 : List WideExact := (word 2118091543 0 0 0 0 0 0 0) :: First10Slot1Tail6
theorem First10Slot1Horner5 : horner PinnedGamma First10Slot1Tail5 = (word 1740813104 934329465 1104385113 2094120738 1307552638 1467549275 79883326 1818395684) := by
  rw [First10Slot1Tail5]
  exact horner_step _ _ _ _ _ First10Slot1Horner6 First10Slot1Cell5
def First10Slot1Tail4 : List WideExact := (word 706400316 0 0 0 0 0 0 0) :: First10Slot1Tail5
theorem First10Slot1Horner4 : horner PinnedGamma First10Slot1Tail4 = (word 683314570 1162302088 693532145 441259776 622661493 631744183 1028417633 137796660) := by
  rw [First10Slot1Tail4]
  exact horner_step _ _ _ _ _ First10Slot1Horner5 First10Slot1Cell4
def First10Slot1Tail3 : List WideExact := (word 819923917 0 0 0 0 0 0 0) :: First10Slot1Tail4
theorem First10Slot1Horner3 : horner PinnedGamma First10Slot1Tail3 = (word 302379902 1750284320 126776778 2139144358 368371177 71075678 2113962469 1922164445) := by
  rw [First10Slot1Tail3]
  exact horner_step _ _ _ _ _ First10Slot1Horner4 First10Slot1Cell3
def First10Slot1Tail2 : List WideExact := (word 398659573 0 0 0 0 0 0 0) :: First10Slot1Tail3
theorem First10Slot1Horner2 : horner PinnedGamma First10Slot1Tail2 = (word 537465598 1968849115 1292086175 415171075 135735194 1531305426 1465081251 1715731670) := by
  rw [First10Slot1Tail2]
  exact horner_step _ _ _ _ _ First10Slot1Horner3 First10Slot1Cell2
def First10Slot1Tail1 : List WideExact := (word 1909643819 0 0 0 0 0 0 0) :: First10Slot1Tail2
theorem First10Slot1Horner1 : horner PinnedGamma First10Slot1Tail1 = (word 963256532 1332588284 397987453 1612891170 1352436721 1422191898 871973396 1955659849) := by
  rw [First10Slot1Tail1]
  exact horner_step _ _ _ _ _ First10Slot1Horner2 First10Slot1Cell1
def First10Slot1Tail0 : List WideExact := (word 620049820 0 0 0 0 0 0 0) :: First10Slot1Tail1
theorem First10Slot1Horner0 : horner PinnedGamma First10Slot1Tail0 = (word 1233990618 1431935592 38545075 491659409 266634739 1510480928 598551754 2050186969) := by
  rw [First10Slot1Tail0]
  exact horner_step _ _ _ _ _ First10Slot1Horner1 First10Slot1Cell0
theorem First10Slot1Spine : List.ofFn First10Slot1 = First10Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First10Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨3649,by omega⟩ : Fin 262144) 1) = (word 1233990618 1431935592 38545075 491659409 266634739 1510480928 598551754 2050186969) := by
  rw [first_batched_horner,First10Word1,First10Slot1Spine,First10Slot1Horner0]
#print axioms First10Slot1Actual
end AspisRefine.PinnedArithmetic
