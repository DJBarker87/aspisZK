import AspisPinnedSecondValue00
import AspisPinnedSecondValue01
import AspisPinnedSecondValue02
import AspisPinnedSecondValue03
import AspisPinnedSecondValue04
import AspisPinnedSecondValue05
import AspisPinnedSecondValue06
import AspisPinnedSecondValue07
import AspisPinnedSecondValue08
import AspisPinnedSecondValue09
import AspisPinnedSecondValue10
import AspisPinnedSecondValue11
import AspisPinnedSecondValue12
import AspisPinnedSecondValue13
import AspisPinnedSecondValue14
import AspisPinnedSecondValue15
import AspisPinnedSecondValue16
import AspisPinnedSecondValue17
import AspisPinnedSecondValue18
import AspisPinnedSecondValue19
import AspisPinnedSecondValue20
import AspisPinnedSecondValue21
import AspisPinnedFinalInitial
import AspisPinnedRho
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned
def PinnedSecondValues : Fin 22 → WideExact := ![Second00Value,Second01Value,Second02Value,Second03Value,Second04Value,Second05Value,Second06Value,Second07Value,Second08Value,Second09Value,Second10Value,Second11Value,Second12Value,Second13Value,Second14Value,Second15Value,Second16Value,Second17Value,Second18Value,Second19Value,Second20Value,Second21Value]
theorem SecondAggregateCell21 : (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 0 0 0 0 0 0 0 0) = (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem SecondAggregateCell20 : (word 103522102 551816184 813519252 1052641604 842002380 1687878920 794133548 1468305330) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604) = (word 1371552245 2091079701 1663159237 1415087822 1832493245 588614150 1356604634 572547450) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1636138379489202090) 1371552245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4409018943549956440) 2091079701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1207238112411900528) 1663159237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4200740420268882046) 1415087822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1305785202986678091) 1832493245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8755274411895132835) 588614150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2253010777874336287) 1356604634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5058310811680435125) 572547450 2147483647).mpr (by norm_num)
theorem SecondAggregateCell19 : (word 1329382784 222218512 2033785243 138281411 1384124671 1920172728 411200272 753739830) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1371552245 2091079701 1663159237 1415087822 1832493245 588614150 1356604634 572547450) = (word 395914036 356587382 1733580854 1471468615 1854024818 1838004372 1775277639 1256520653) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-527054916074987901) 395914036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11284567676003510893) 356587382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2037794904213876960) 1733580854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6977370562532974888) 1471468615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3143353738174090574) 1854024818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6677261905074645997) 1838004372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3763773652183113187) 1775277639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4060049570870368423) 1256520653 2147483647).mpr (by norm_num)
theorem SecondAggregateCell18 : (word 2001378175 1806504964 1218734781 437093576 1841188606 355944650 654612631 2097482468) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 395914036 356587382 1733580854 1471468615 1854024818 1838004372 1775277639 1256520653) = (word 2077348202 619638505 1663327662 964551851 931454134 1307530179 1112709369 177310284) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1740584722731275626) 2077348202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7882824788381800485) 619638505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2758888997631641556) 1663327662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4272449133629427959) 964551851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1107034443799521482) 931454134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11151412390781503176) 1307530179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3087827816140391141) 1112709369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6913815999601699904) 177310284 2147483647).mpr (by norm_num)
theorem SecondAggregateCell17 : (word 1670850582 1010014687 472070420 834994035 11603419 672788693 1068551050 785190699) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 2077348202 619638505 1663327662 964551851 931454134 1307530179 1112709369 177310284) = (word 1858801528 23685332 1357686189 1832427367 1151052637 643001288 1145990646 398413341) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2780547237990503810) 1858801528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8244118078654737765) 23685332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4419687229257998704) 1357686189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5199049664882222887) 1832427367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2041587522960707915) 1151052637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6444061114144103653) 643001288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1784907117686417108) 1145990646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3126138635925766415) 398413341 2147483647).mpr (by norm_num)
theorem SecondAggregateCell16 : (word 183873725 797039291 1907039922 374958336 1072660224 840444974 1184297528 1631332739) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1858801528 23685332 1357686189 1832427367 1151052637 643001288 1145990646 398413341) = (word 1195898317 25220089 792211433 267521456 487032182 170335448 1677650409 1019303558) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-387708650643600453) 1195898317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7159441695774994275) 25220089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3820578714684315574) 792211433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5851137191602501922) 267521456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2102493577319573484) 487032182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5648344332124632666) 170335448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2639560914146931860) 1677650409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3043855960218366153) 1019303558 2147483647).mpr (by norm_num)
theorem SecondAggregateCell15 : (word 600162183 1004150003 1898952054 2042350665 178331413 891966919 196519959 1644498097) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1195898317 25220089 792211433 267521456 487032182 170335448 1677650409 1019303558) = (word 1021711817 1001543961 1751234035 626125708 2032376044 1414590394 951935049 324965587) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2407515117770221900) 1021711817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3267328945367979102) 1001543961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2671234135497732957) 1751234035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2017923133114136256) 626125708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-190108942755797228) 2032376044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6847345867226324518) 1414590394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3119769000266306952) 951935049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3278586036789105552) 324965587 2147483647).mpr (by norm_num)
theorem SecondAggregateCell14 : (word 615592895 15809023 665358887 1234114155 520663026 945974853 1130826782 425960655) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1021711817 1001543961 1751234035 626125708 2032376044 1414590394 951935049 324965587) = (word 2128724046 468759909 1620367297 1394744770 1540674077 1419574085 779430101 1939856436) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1758234998111255930) 2128724046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8383763524710464608) 468759909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3201917173919767128) 1620367297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3991583128007751256) 1394744770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3436400178816596634) 1540674077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6794620612506963039) 1419574085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2520132467101436564) 779430101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4521187400170529851) 1939856436 2147483647).mpr (by norm_num)
theorem SecondAggregateCell13 : (word 325744468 1407298342 790750450 340961474 1092486081 2079755631 113928515 943771597) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 2128724046 468759909 1620367297 1394744770 1540674077 1419574085 779430101 1939856436) = (word 1348646233 1357175857 608699134 2056325295 575178701 2032916776 1353380447 2146078725) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1584822087210884804) 1348646233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8374529195592925266) 1357175857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4362834121520592372) 608699134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5879687427984938894) 2056325295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2596781714795936198) 575178701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8047970160604845238) 2032916776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (984076567898139014) 1353380447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7034082303495005912) 2146078725 2147483647).mpr (by norm_num)
theorem SecondAggregateCell12 : (word 1995432488 1197322934 1269172932 799097891 1767775710 448565611 1257166944 1207507681) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1348646233 1357175857 608699134 2056325295 575178701 2032916776 1353380447 2146078725) = (word 1763066561 860145926 206848836 721900213 184448679 1568211361 1617393366 2125943530) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3495156081861536093) 1763066561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7475589237631846249) 860145926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (463407345376398903) 206848836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6929810108309311372) 721900213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4600922737862378403) 184448679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10798851402189671770) 1568211361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (335237276396778953) 1617393366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7397900253428585662) 2125943530 2147483647).mpr (by norm_num)
theorem SecondAggregateCell11 : (word 1109477822 621119828 2062178790 335301057 1874421353 852753409 464367077 1438381432) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1763066561 860145926 206848836 721900213 184448679 1568211361 1617393366 2125943530) = (word 1605298280 41606904 644974022 1575162959 629726880 708638020 1177044568 2142845557) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1045283290210875694) 1605298280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3862254845319177812) 41606904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1188767207261393618) 644974022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4097232833924988211) 1575162959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4764975187226915327) 629726880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10533462413001372863) 708638020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (865231708845534985) 1177044568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6582702505275445338) 2142845557 2147483647).mpr (by norm_num)
theorem SecondAggregateCell10 : (word 73850973 1512786475 1354976546 978061208 1162880606 93818781 106879124 1161687966) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1605298280 41606904 644974022 1575162959 629726880 708638020 1177044568 2142845557) = (word 182526435 1001537151 1775246687 1625979227 214094345 1562105751 807533949 380382689) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-964690746149458910) 182526435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4616374551755943450) 1001537151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2284284112345320647) 1775246687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4844393612252085429) 1625979227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4155837776826477845) 214094345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7778643852880330968) 1562105751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1343919250197503645) 807533949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5923542729610158187) 380382689 2147483647).mpr (by norm_num)
theorem SecondAggregateCell09 : (word 1956344604 747442863 921946222 1433925204 859222483 1316046851 655671270 141447514) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 182526435 1001537151 1775246687 1625979227 214094345 1562105751 807533949 380382689) = (word 427520552 1907877520 489051322 638197816 1055633105 1668281250 2114992736 628606345) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2827799280461796586) 427520552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9329152979372623909) 1907877520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1916526110581233674) 489051322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5080740795255179916) 638197816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-407629525137223525) 1055633105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5952603521138829543) 1668281250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (93022284964119508) 2114992736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2968492598216580340) 628606345 2147483647).mpr (by norm_num)
theorem SecondAggregateCell08 : (word 570425125 877717184 1681535596 2143976683 599190620 2105302793 1981669021 1469045258) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 427520552 1907877520 489051322 638197816 1055633105 1668281250 2114992736 628606345) = (word 1706168888 590335546 123376084 1179086443 1781226942 1047625823 2049544240 302956823) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1316039298570971197) 1706168888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6044691331843469502) 590335546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-717027184538985810) 123376084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3909138584883909825) 1179086443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1983033023291003312) 1781226942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10763533651534806709) 1047625823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3280948459503945141) 2049544240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4908501291339202880) 302956823 2147483647).mpr (by norm_num)
theorem SecondAggregateCell07 : (word 339883781 263221736 1029043887 395866124 970200055 2008268271 676483113 927944998) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1706168888 590335546 123376084 1179086443 1781226942 1047625823 2049544240 302956823) = (word 1940316240 1307532273 518507610 1426079997 117542162 2125285442 652486909 508216220) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-437249697476134686) 1940316240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3633207157078875807) 1307532273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1040797745541315656) 518507610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4577376813939165457) 1426079997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4518297834547125551) 117542162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9294047527541611081) 2125285442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4685656709628596501) 652486909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4288806314248828510) 508216220 2147483647).mpr (by norm_num)
theorem SecondAggregateCell06 : (word 903852170 989730682 2035735498 188053152 1997041464 1843260913 216490113 507303059) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1940316240 1307532273 518507610 1426079997 117542162 2125285442 652486909 508216220) = (word 1746486857 525487044 1885781824 642918631 1659939192 41173328 611610235 966602487) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-556838008942372678) 1746486857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6584370181476288556) 525487044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1248274981087950922) 1885781824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6218629963193000676) 642918631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1399192038682491657) 1659939192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6664262216247399156) 41173328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-903508575840092414) 611610235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3668664248496144786) 966602487 2147483647).mpr (by norm_num)
theorem SecondAggregateCell05 : (word 1871235493 1438779094 859633452 1872893375 1453742752 292540782 305429706 1137109041) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1746486857 525487044 1885781824 642918631 1659939192 41173328 611610235 966602487) = (word 918080364 1499322119 1864449187 1918203153 32240195 1861519841 1113808855 569308797) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3439028285861070697) 918080364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8210770635504799294) 1499322119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4702616125787808700) 1864449187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4259559800294831853) 1918203153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (941181023109805044) 32240195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3794887497006202300) 1861519841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2532802221521156976) 1113808855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3731954695017190513) 569308797 2147483647).mpr (by norm_num)
theorem SecondAggregateCell04 : (word 1418445092 1378656075 1464953795 983404781 2138705617 1599852646 1232394739 1172822871) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 918080364 1499322119 1864449187 1918203153 32240195 1861519841 1113808855 569308797) = (word 798711827 727384612 858523412 871845294 313646129 2053513833 1619020090 1794160731) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2418450697533292475) 798711827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11201145128611091926) 727384612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2287261928217644510) 858523412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6926303901171381318) 871845294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1073939215588218817) 313646129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7601753542309211460) 2053513833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (105710105333410731) 1619020090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3603862184371273019) 1794160731 2147483647).mpr (by norm_num)
theorem SecondAggregateCell03 : (word 1301268736 973868797 745407954 1794627248 1279816938 771873924 926527610 1844115350) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 798711827 727384612 858523412 871845294 313646129 2053513833 1619020090 1794160731) = (word 457069029 1638500211 1393858861 517377128 1521241795 813135471 86074773 1626593540) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-383188340039415443) 457069029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5369164503783264796) 1638500211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1433282414771995559) 1393858861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3571928167108212971) 517377128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3714337883842919419) 1521241795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11105040085827807279) 813135471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (677157943956072053) 86074773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6611530071833450975) 1626593540 2147483647).mpr (by norm_num)
theorem SecondAggregateCell02 : (word 462680340 1570271038 660158978 457191543 940602843 952627933 628761115 2013234363) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 457069029 1638500211 1393858861 517377128 1521241795 813135471 86074773 1626593540) = (word 1319906669 395822553 978320640 1087069176 1947311683 1009894594 55141375 2032213781) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (320565395092565087) 1319906669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8140264504990086903) 395822553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1337197061764981175) 978320640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3788485604814392524) 1087069176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2279857786196526228) 1947311683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4411018140222462336) 1009894594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (367558132082523046) 55141375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5473115314125818962) 2032213781 2147483647).mpr (by norm_num)
theorem SecondAggregateCell01 : (word 1762909811 1406850504 200549924 22584666 239232189 1336553358 418791650 1579445220) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1319906669 395822553 978320640 1087069176 1947311683 1009894594 55141375 2032213781) = (word 1644620933 1270478740 112627787 464170088 1626717753 763110890 952504329 2133937200) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (233904538951151269) 1644620933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5582689139591385904) 1270478740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2461671596421764542) 112627787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4170176878003079386) 464170088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2821432859980121420) 1626717753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5360233157074708121) 763110890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (417016083677117491) 952504329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6854913288932570509) 2133937200 2147483647).mpr (by norm_num)
theorem SecondAggregateCell00 : (word 45534200 388976976 996211071 609319471 1590644068 936657628 1433054058 1416526162) + (word 1891420045 413190407 1093543573 967485479 0 0 0 0) * (word 1644620933 1270478740 112627787 464170088 1626717753 763110890 952504329 2133937200) = (word 1151200365 961482142 1434184190 963563793 7981083 1119608418 321284348 25805835) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1317334551895061206) 1151200365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3989748051258519600) 961482142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (590530746349252819) 1434184190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3904948062389042667) 963563793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2539487483021366034) 7981083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7602733972886860248) 1119608418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1960451441008873622) 321284348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6838058061341290722) 25805835 2147483647).mpr (by norm_num)
attribute [local irreducible] horner
def SecondAggregateTail22 : List WideExact := []
theorem SecondAggregateHorner22 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail22 = (word 0 0 0 0 0 0 0 0) := by rw [SecondAggregateTail22,horner]; rfl
def SecondAggregateTail21 : List WideExact := (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604) :: SecondAggregateTail22
theorem SecondAggregateHorner21 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail21 = (word 1040057053 385749726 529247356 1350300937 1342666760 1606872357 1401204602 752424604) := by
  rw [SecondAggregateTail21]
  exact horner_step _ _ _ _ _ SecondAggregateHorner22 SecondAggregateCell21
def SecondAggregateTail20 : List WideExact := (word 103522102 551816184 813519252 1052641604 842002380 1687878920 794133548 1468305330) :: SecondAggregateTail21
theorem SecondAggregateHorner20 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail20 = (word 1371552245 2091079701 1663159237 1415087822 1832493245 588614150 1356604634 572547450) := by
  rw [SecondAggregateTail20]
  exact horner_step _ _ _ _ _ SecondAggregateHorner21 SecondAggregateCell20
def SecondAggregateTail19 : List WideExact := (word 1329382784 222218512 2033785243 138281411 1384124671 1920172728 411200272 753739830) :: SecondAggregateTail20
theorem SecondAggregateHorner19 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail19 = (word 395914036 356587382 1733580854 1471468615 1854024818 1838004372 1775277639 1256520653) := by
  rw [SecondAggregateTail19]
  exact horner_step _ _ _ _ _ SecondAggregateHorner20 SecondAggregateCell19
def SecondAggregateTail18 : List WideExact := (word 2001378175 1806504964 1218734781 437093576 1841188606 355944650 654612631 2097482468) :: SecondAggregateTail19
theorem SecondAggregateHorner18 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail18 = (word 2077348202 619638505 1663327662 964551851 931454134 1307530179 1112709369 177310284) := by
  rw [SecondAggregateTail18]
  exact horner_step _ _ _ _ _ SecondAggregateHorner19 SecondAggregateCell18
def SecondAggregateTail17 : List WideExact := (word 1670850582 1010014687 472070420 834994035 11603419 672788693 1068551050 785190699) :: SecondAggregateTail18
theorem SecondAggregateHorner17 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail17 = (word 1858801528 23685332 1357686189 1832427367 1151052637 643001288 1145990646 398413341) := by
  rw [SecondAggregateTail17]
  exact horner_step _ _ _ _ _ SecondAggregateHorner18 SecondAggregateCell17
def SecondAggregateTail16 : List WideExact := (word 183873725 797039291 1907039922 374958336 1072660224 840444974 1184297528 1631332739) :: SecondAggregateTail17
theorem SecondAggregateHorner16 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail16 = (word 1195898317 25220089 792211433 267521456 487032182 170335448 1677650409 1019303558) := by
  rw [SecondAggregateTail16]
  exact horner_step _ _ _ _ _ SecondAggregateHorner17 SecondAggregateCell16
def SecondAggregateTail15 : List WideExact := (word 600162183 1004150003 1898952054 2042350665 178331413 891966919 196519959 1644498097) :: SecondAggregateTail16
theorem SecondAggregateHorner15 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail15 = (word 1021711817 1001543961 1751234035 626125708 2032376044 1414590394 951935049 324965587) := by
  rw [SecondAggregateTail15]
  exact horner_step _ _ _ _ _ SecondAggregateHorner16 SecondAggregateCell15
def SecondAggregateTail14 : List WideExact := (word 615592895 15809023 665358887 1234114155 520663026 945974853 1130826782 425960655) :: SecondAggregateTail15
theorem SecondAggregateHorner14 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail14 = (word 2128724046 468759909 1620367297 1394744770 1540674077 1419574085 779430101 1939856436) := by
  rw [SecondAggregateTail14]
  exact horner_step _ _ _ _ _ SecondAggregateHorner15 SecondAggregateCell14
def SecondAggregateTail13 : List WideExact := (word 325744468 1407298342 790750450 340961474 1092486081 2079755631 113928515 943771597) :: SecondAggregateTail14
theorem SecondAggregateHorner13 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail13 = (word 1348646233 1357175857 608699134 2056325295 575178701 2032916776 1353380447 2146078725) := by
  rw [SecondAggregateTail13]
  exact horner_step _ _ _ _ _ SecondAggregateHorner14 SecondAggregateCell13
def SecondAggregateTail12 : List WideExact := (word 1995432488 1197322934 1269172932 799097891 1767775710 448565611 1257166944 1207507681) :: SecondAggregateTail13
theorem SecondAggregateHorner12 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail12 = (word 1763066561 860145926 206848836 721900213 184448679 1568211361 1617393366 2125943530) := by
  rw [SecondAggregateTail12]
  exact horner_step _ _ _ _ _ SecondAggregateHorner13 SecondAggregateCell12
def SecondAggregateTail11 : List WideExact := (word 1109477822 621119828 2062178790 335301057 1874421353 852753409 464367077 1438381432) :: SecondAggregateTail12
theorem SecondAggregateHorner11 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail11 = (word 1605298280 41606904 644974022 1575162959 629726880 708638020 1177044568 2142845557) := by
  rw [SecondAggregateTail11]
  exact horner_step _ _ _ _ _ SecondAggregateHorner12 SecondAggregateCell11
def SecondAggregateTail10 : List WideExact := (word 73850973 1512786475 1354976546 978061208 1162880606 93818781 106879124 1161687966) :: SecondAggregateTail11
theorem SecondAggregateHorner10 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail10 = (word 182526435 1001537151 1775246687 1625979227 214094345 1562105751 807533949 380382689) := by
  rw [SecondAggregateTail10]
  exact horner_step _ _ _ _ _ SecondAggregateHorner11 SecondAggregateCell10
def SecondAggregateTail9 : List WideExact := (word 1956344604 747442863 921946222 1433925204 859222483 1316046851 655671270 141447514) :: SecondAggregateTail10
theorem SecondAggregateHorner9 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail9 = (word 427520552 1907877520 489051322 638197816 1055633105 1668281250 2114992736 628606345) := by
  rw [SecondAggregateTail9]
  exact horner_step _ _ _ _ _ SecondAggregateHorner10 SecondAggregateCell09
def SecondAggregateTail8 : List WideExact := (word 570425125 877717184 1681535596 2143976683 599190620 2105302793 1981669021 1469045258) :: SecondAggregateTail9
theorem SecondAggregateHorner8 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail8 = (word 1706168888 590335546 123376084 1179086443 1781226942 1047625823 2049544240 302956823) := by
  rw [SecondAggregateTail8]
  exact horner_step _ _ _ _ _ SecondAggregateHorner9 SecondAggregateCell08
def SecondAggregateTail7 : List WideExact := (word 339883781 263221736 1029043887 395866124 970200055 2008268271 676483113 927944998) :: SecondAggregateTail8
theorem SecondAggregateHorner7 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail7 = (word 1940316240 1307532273 518507610 1426079997 117542162 2125285442 652486909 508216220) := by
  rw [SecondAggregateTail7]
  exact horner_step _ _ _ _ _ SecondAggregateHorner8 SecondAggregateCell07
def SecondAggregateTail6 : List WideExact := (word 903852170 989730682 2035735498 188053152 1997041464 1843260913 216490113 507303059) :: SecondAggregateTail7
theorem SecondAggregateHorner6 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail6 = (word 1746486857 525487044 1885781824 642918631 1659939192 41173328 611610235 966602487) := by
  rw [SecondAggregateTail6]
  exact horner_step _ _ _ _ _ SecondAggregateHorner7 SecondAggregateCell06
def SecondAggregateTail5 : List WideExact := (word 1871235493 1438779094 859633452 1872893375 1453742752 292540782 305429706 1137109041) :: SecondAggregateTail6
theorem SecondAggregateHorner5 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail5 = (word 918080364 1499322119 1864449187 1918203153 32240195 1861519841 1113808855 569308797) := by
  rw [SecondAggregateTail5]
  exact horner_step _ _ _ _ _ SecondAggregateHorner6 SecondAggregateCell05
def SecondAggregateTail4 : List WideExact := (word 1418445092 1378656075 1464953795 983404781 2138705617 1599852646 1232394739 1172822871) :: SecondAggregateTail5
theorem SecondAggregateHorner4 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail4 = (word 798711827 727384612 858523412 871845294 313646129 2053513833 1619020090 1794160731) := by
  rw [SecondAggregateTail4]
  exact horner_step _ _ _ _ _ SecondAggregateHorner5 SecondAggregateCell04
def SecondAggregateTail3 : List WideExact := (word 1301268736 973868797 745407954 1794627248 1279816938 771873924 926527610 1844115350) :: SecondAggregateTail4
theorem SecondAggregateHorner3 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail3 = (word 457069029 1638500211 1393858861 517377128 1521241795 813135471 86074773 1626593540) := by
  rw [SecondAggregateTail3]
  exact horner_step _ _ _ _ _ SecondAggregateHorner4 SecondAggregateCell03
def SecondAggregateTail2 : List WideExact := (word 462680340 1570271038 660158978 457191543 940602843 952627933 628761115 2013234363) :: SecondAggregateTail3
theorem SecondAggregateHorner2 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail2 = (word 1319906669 395822553 978320640 1087069176 1947311683 1009894594 55141375 2032213781) := by
  rw [SecondAggregateTail2]
  exact horner_step _ _ _ _ _ SecondAggregateHorner3 SecondAggregateCell02
def SecondAggregateTail1 : List WideExact := (word 1762909811 1406850504 200549924 22584666 239232189 1336553358 418791650 1579445220) :: SecondAggregateTail2
theorem SecondAggregateHorner1 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail1 = (word 1644620933 1270478740 112627787 464170088 1626717753 763110890 952504329 2133937200) := by
  rw [SecondAggregateTail1]
  exact horner_step _ _ _ _ _ SecondAggregateHorner2 SecondAggregateCell01
def SecondAggregateTail0 : List WideExact := (word 45534200 388976976 996211071 609319471 1590644068 936657628 1433054058 1416526162) :: SecondAggregateTail1
theorem SecondAggregateHorner0 : horner (LiteralOpeningView.eK PinnedRho) SecondAggregateTail0 = (word 1151200365 961482142 1434184190 963563793 7981083 1119608418 321284348 25805835) := by
  rw [SecondAggregateTail0]
  exact horner_step _ _ _ _ _ SecondAggregateHorner1 SecondAggregateCell00
theorem SecondAggregateSpine : List.ofFn PinnedSecondValues = SecondAggregateTail0 := by rfl
theorem SecondAggregateValue : AspisFuture.StageD.rhs2Of LiteralOpeningView.eK PinnedRho PinnedSecondValues = FinalRhs2 := by
  rw [rhs2_horner,SecondAggregateSpine,SecondAggregateHorner0,FinalRhs2]
theorem SecondAggregateInput00 : PinnedSecondValues ⟨0,by omega⟩ = Second00Value := by rfl
theorem SecondAggregateInput01 : PinnedSecondValues ⟨1,by omega⟩ = Second01Value := by rfl
theorem SecondAggregateInput02 : PinnedSecondValues ⟨2,by omega⟩ = Second02Value := by rfl
theorem SecondAggregateInput03 : PinnedSecondValues ⟨3,by omega⟩ = Second03Value := by rfl
theorem SecondAggregateInput04 : PinnedSecondValues ⟨4,by omega⟩ = Second04Value := by rfl
theorem SecondAggregateInput05 : PinnedSecondValues ⟨5,by omega⟩ = Second05Value := by rfl
theorem SecondAggregateInput06 : PinnedSecondValues ⟨6,by omega⟩ = Second06Value := by rfl
theorem SecondAggregateInput07 : PinnedSecondValues ⟨7,by omega⟩ = Second07Value := by rfl
theorem SecondAggregateInput08 : PinnedSecondValues ⟨8,by omega⟩ = Second08Value := by rfl
theorem SecondAggregateInput09 : PinnedSecondValues ⟨9,by omega⟩ = Second09Value := by rfl
theorem SecondAggregateInput10 : PinnedSecondValues ⟨10,by omega⟩ = Second10Value := by rfl
theorem SecondAggregateInput11 : PinnedSecondValues ⟨11,by omega⟩ = Second11Value := by rfl
theorem SecondAggregateInput12 : PinnedSecondValues ⟨12,by omega⟩ = Second12Value := by rfl
theorem SecondAggregateInput13 : PinnedSecondValues ⟨13,by omega⟩ = Second13Value := by rfl
theorem SecondAggregateInput14 : PinnedSecondValues ⟨14,by omega⟩ = Second14Value := by rfl
theorem SecondAggregateInput15 : PinnedSecondValues ⟨15,by omega⟩ = Second15Value := by rfl
theorem SecondAggregateInput16 : PinnedSecondValues ⟨16,by omega⟩ = Second16Value := by rfl
theorem SecondAggregateInput17 : PinnedSecondValues ⟨17,by omega⟩ = Second17Value := by rfl
theorem SecondAggregateInput18 : PinnedSecondValues ⟨18,by omega⟩ = Second18Value := by rfl
theorem SecondAggregateInput19 : PinnedSecondValues ⟨19,by omega⟩ = Second19Value := by rfl
theorem SecondAggregateInput20 : PinnedSecondValues ⟨20,by omega⟩ = Second20Value := by rfl
theorem SecondAggregateInput21 : PinnedSecondValues ⟨21,by omega⟩ = Second21Value := by rfl
attribute [local irreducible] words PinnedOpeningPayloads PinnedSecondValues
theorem selected_second_values (view : LiteralOpeningView.View) :
  QueryResidualBridge.values
    (SelectedOpeningData.data PinnedOpeningPayloads view.word (words pinnedParsed pinnedQueries).final
      view.functionals view.baseFunctional PinnedGamma PinnedKappa Opening0Point Opening1Point)
    pinnedQueries = PinnedSecondValues := by
  funext j
  fin_cases j
  · rw [SecondAggregateInput00]
    exact Second00Actual
  · rw [SecondAggregateInput01]
    exact Second01Actual
  · rw [SecondAggregateInput02]
    exact Second02Actual
  · rw [SecondAggregateInput03]
    exact Second03Actual
  · rw [SecondAggregateInput04]
    exact Second04Actual
  · rw [SecondAggregateInput05]
    exact Second05Actual
  · rw [SecondAggregateInput06]
    exact Second06Actual
  · rw [SecondAggregateInput07]
    exact Second07Actual
  · rw [SecondAggregateInput08]
    exact Second08Actual
  · rw [SecondAggregateInput09]
    exact Second09Actual
  · rw [SecondAggregateInput10]
    exact Second10Actual
  · rw [SecondAggregateInput11]
    exact Second11Actual
  · rw [SecondAggregateInput12]
    exact Second12Actual
  · rw [SecondAggregateInput13]
    exact Second13Actual
  · rw [SecondAggregateInput14]
    exact Second14Actual
  · rw [SecondAggregateInput15]
    exact Second15Actual
  · rw [SecondAggregateInput16]
    exact Second16Actual
  · rw [SecondAggregateInput17]
    exact Second17Actual
  · rw [SecondAggregateInput18]
    exact Second18Actual
  · rw [SecondAggregateInput19]
    exact Second19Actual
  · rw [SecondAggregateInput20]
    exact Second20Actual
  · rw [SecondAggregateInput21]
    exact Second21Actual
theorem selected_second_rhs2 (view : LiteralOpeningView.View) :
  AspisFuture.StageD.rhs2Of LiteralOpeningView.eK PinnedRho
    (QueryResidualBridge.values
      (SelectedOpeningData.data PinnedOpeningPayloads view.word (words pinnedParsed pinnedQueries).final
        view.functionals view.baseFunctional PinnedGamma PinnedKappa Opening0Point Opening1Point)
      pinnedQueries) = FinalRhs2 := by
  rw [selected_second_values]
  exact SecondAggregateValue
#print axioms SecondAggregateValue
#print axioms selected_second_values
#print axioms selected_second_rhs2
end AspisRefine.PinnedArithmetic
