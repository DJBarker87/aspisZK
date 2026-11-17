import AspisPinnedFirst05Slot0
import AspisPinnedFirst05Slot1
import AspisPinnedFirst05Slot2
import AspisPinnedFirst05Slot3
import AspisPinnedFirstGeometry05
import AspisPinnedSecondValue05
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
open AspisV5FriConcreteEncoderCommutation
def First05FoldCoefficients : Fin 4 → WideExact := ![(word 51644586 882331029 1934210639 348473635 635736865 740115249 809874982 1942465911),(word 2121124698 1796382875 1204698834 2100215579 975242428 1199564275 1998464929 1862673496),(word 1808477133 1814640166 120902494 897223237 543331118 660182338 1602602902 828260120),(word 1811808618 199248744 1064989515 1818614494 724751083 306072205 1755624920 963736876)]
def First05FoldFibre : Fin 4 → WideExact := ![(word 572299233 1522176502 896141410 1997590981 581494432 379068774 160405251 1749217932),(word 1267623169 1169371112 130259172 1250137112 1299781774 1344807236 1984331602 1033687992),(word 88196212 89806259 1479904264 89732921 14951110 1026172750 107882706 1407611522),(word 425943377 747970243 935570416 203917173 646720144 210412236 986880369 1431862551)]
theorem First05FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨79656,by omega⟩ = First05FoldFibre := by
  funext t
  fin_cases t
  · exact First05Slot0Actual
  · exact First05Slot1Actual
  · exact First05Slot2Actual
  · exact First05Slot3Actual
theorem First05FoldPlus0 : (word 51644586 882331029 1934210639 348473635 635736865 740115249 809874982 1942465911) + (word 1909467497 0 0 0 0 0 0 0) * (word 1808477133 1814640166 120902494 897223237 543331118 660182338 1602602902 828260120) = (word 919961201 1345773807 513200291 550122223 940638103 861938005 2146110250 1391452962) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3453228304582890687) 919961201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3464996416610015531) 1345773807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (230859384533448157) 513200291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1713218608953101424) 550122223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1037473110565408511) 940638103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1260596717244583235) 861938005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3060118152776751276) 2146110250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1581535780143785551) 1391452962 2147483647).mpr (by norm_num)
theorem First05FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1909467497 0 0 0 0 0 0 0) * (word 1808477133 1814640166 120902494 897223237 543331118 660182338 1602602902 828260120) = (word 868316615 463442778 726473299 201648588 304901238 121822756 1336235268 1596470698) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3453228304531246101) 868316615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3464996415727684502) 463442778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (230859382599237518) 726473299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1713218608604627789) 201648588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1037473109929671646) 304901238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1260596716504467986) 121822756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3060118151966876294) 1336235268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1581535778201319640) 1596470698 2147483647).mpr (by norm_num)
theorem First05FoldMinus0 : (word 51644586 882331029 1934210639 348473635 635736865 740115249 809874982 1942465911) - (word 868316615 463442778 726473299 201648588 304901238 121822756 1336235268 1596470698) = (word 1330811618 418888251 1207737340 146825047 330835627 618292493 1621123361 345995213) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-816672029) 1330811618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (418888251) 418888251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1207737340) 1207737340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (146825047) 146825047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (330835627) 330835627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (618292493) 618292493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-526360286) 1621123361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (345995213) 345995213 2147483647).mpr (by norm_num)
theorem First05FoldPlus1 : (word 2121124698 1796382875 1204698834 2100215579 975242428 1199564275 1998464929 1862673496) + (word 1909467497 0 0 0 0 0 0 0) * (word 1811808618 199248744 1064989515 1818614494 724751083 306072205 1755624920 963736876) = (word 1207711431 1832159527 1843388642 1975862775 1444563171 482719673 945285957 2099696585) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3459589668976613844) 1207711431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (380459002282456643) 1832159527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2033562864742992789) 1843388642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3472585267966317097) 1975862775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1383888637379291679) 1444563171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (584434928382185160) 482719673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3352308723661690169) 945285957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1840224242244992868) 2099696585 2147483647).mpr (by norm_num)
theorem First05FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1909467497 0 0 0 0 0 0 0) * (word 1811808618 199248744 1064989515 1818614494 724751083 306072205 1755624920 963736876) = (word 1234070380 35776652 638689808 2023130843 469320743 1430639045 1094304675 237023089) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3459589666855489146) 1234070380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (380459000486073768) 35776652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2033562863538293955) 638689808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3472585265866101518) 2023130843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1383888636404049251) 469320743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (584434927182620885) 1430639045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3352308721663225240) 1094304675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1840224240382319372) 237023089 2147483647).mpr (by norm_num)
theorem First05FoldMinus1 : (word 2121124698 1796382875 1204698834 2100215579 975242428 1199564275 1998464929 1862673496) - (word 1234070380 35776652 638689808 2023130843 469320743 1430639045 1094304675 237023089) = (word 887054318 1760606223 566009026 77084736 505921685 1916408877 904160254 1625650407) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (887054318) 887054318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1760606223) 1760606223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (566009026) 566009026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (77084736) 77084736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (505921685) 505921685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-231074770) 1916408877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (904160254) 904160254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1625650407) 1625650407 2147483647).mpr (by norm_num)
theorem First05FoldEvaluation0 : (word 919961201 1345773807 513200291 550122223 940638103 861938005 2146110250 1391452962) + (word 1781398348 0 0 0 0 0 0 0) * (word 1207711431 1832159527 1843388642 1975862775 1444563171 482719673 945285957 2099696585) = (word 572299233 1522176502 896141410 1997590981 581494432 379068774 160405251 1749217932) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2151415148964077189) 572299233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3263805956016035203) 1522176502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3283809482093963707) 896141410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3519798683809817923) 1997590981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2573342447341679611) 581494432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (859916028891238209) 379068774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1683930844333509286) 160405251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3740396029211694542) 1749217932 2147483647).mpr (by norm_num)
theorem First05FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1781398348 0 0 0 0 0 0 0) * (word 1207711431 1832159527 1843388642 1975862775 1444563171 482719673 945285957 2099696585) = (word 1799821679 176402695 382941119 1447468758 1788339976 1664614416 161778648 357764970) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2151415148044115988) 1799821679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3263805954670261396) 176402695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3283809481580763416) 382941119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3519798683259695700) 1447468758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2573342446401041508) 1788339976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (859916028029300204) 1664614416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1683930842187399036) 161778648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3740396027820241580) 357764970 2147483647).mpr (by norm_num)
theorem First05FoldEvaluation1 : (word 919961201 1345773807 513200291 550122223 940638103 861938005 2146110250 1391452962) - (word 1799821679 176402695 382941119 1447468758 1788339976 1664614416 161778648 357764970) = (word 1267623169 1169371112 130259172 1250137112 1299781774 1344807236 1984331602 1033687992) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-879860478) 1267623169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1169371112) 1169371112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (130259172) 130259172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-897346535) 1250137112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-847701873) 1299781774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-802676411) 1344807236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1984331602) 1984331602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1033687992) 1033687992 2147483647).mpr (by norm_num)
theorem First05FoldEvaluation2 : (word 1330811618 418888251 1207737340 146825047 330835627 618292493 1621123361 345995213) + (word 366085299 0 0 0 0 0 0 0) * (word 887054318 1760606223 566009026 77084736 505921685 1916408877 904160254 1625650407) = (word 88196212 89806259 1479904264 89732921 14951110 1026172750 107882706 1407611522) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (324737546565082700) 88196212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (644532055987103928) 89806259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (207207584727646114) 1479904264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28219588773721111) 89732921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (185210491654644442) 14951110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (701569117361091716) 1026172750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (330999778550629307) 107882706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (595126715662061906) 1407611522 2147483647).mpr (by norm_num)
theorem First05FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 366085299 0 0 0 0 0 0 0) * (word 887054318 1760606223 566009026 77084736 505921685 1916408877 904160254 1625650407) = (word 904868241 1818401655 272166924 2090391521 1831599130 407880257 634242992 1061616309) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (324737545234271082) 904868241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (644532055568215677) 1818401655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (207207583519908774) 272166924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28219588626896064) 2090391521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (185210491323808815) 1831599130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (701569116742799223) 407880257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (330999776929505946) 634242992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (595126715316066693) 1061616309 2147483647).mpr (by norm_num)
theorem First05FoldEvaluation3 : (word 1330811618 418888251 1207737340 146825047 330835627 618292493 1621123361 345995213) - (word 904868241 1818401655 272166924 2090391521 1831599130 407880257 634242992 1061616309) = (word 425943377 747970243 935570416 203917173 646720144 210412236 986880369 1431862551) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (425943377) 425943377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1399513404) 747970243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (935570416) 935570416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1943566474) 203917173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1500763503) 646720144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (210412236) 210412236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (986880369) 986880369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-715621096) 1431862551 2147483647).mpr (by norm_num)
theorem First05FoldNegY : -(word 1781398348 0 0 0 0 0 0 0) = (word 366085299 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-1781398348) 366085299 2147483647).mpr (by norm_num)
theorem First05FoldEvaluation : FirstFold.fibreEvaluate ⟨79656,by omega⟩ First05FoldCoefficients = First05FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry05X,FirstGeometry05Y,First05FoldNegY]
  unfold First05FoldCoefficients
  rw [radix4_evaluate_normalized,First05FoldPlus0,First05FoldPlus1]
  have p0 : (word 1909467497 0 0 0 0 0 0 0) * (word 1808477133 1814640166 120902494 897223237 543331118 660182338 1602602902 828260120) = (word 868316615 463442778 726473299 201648588 304901238 121822756 1336235268 1596470698) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First05FoldProduct0
  have p1 : (word 1909467497 0 0 0 0 0 0 0) * (word 1811808618 199248744 1064989515 1818614494 724751083 306072205 1755624920 963736876) = (word 1234070380 35776652 638689808 2023130843 469320743 1430639045 1094304675 237023089) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First05FoldProduct1
  rw [p0,p1,First05FoldMinus0,First05FoldMinus1]
  have ep1 : (word 1781398348 0 0 0 0 0 0 0) * (word 1207711431 1832159527 1843388642 1975862775 1444563171 482719673 945285957 2099696585) = (word 1799821679 176402695 382941119 1447468758 1788339976 1664614416 161778648 357764970) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First05FoldEvalProduct1
  have ep3 : (word 366085299 0 0 0 0 0 0 0) * (word 887054318 1760606223 566009026 77084736 505921685 1916408877 904160254 1625650407) = (word 904868241 1818401655 272166924 2090391521 1831599130 407880257 634242992 1061616309) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First05FoldEvalProduct3
  rw [First05FoldEvaluation0,First05FoldEvaluation2,ep1,ep3,First05FoldEvaluation1,First05FoldEvaluation3]
  rfl
theorem First05FoldHornerCell3 : (word 1811808618 199248744 1064989515 1818614494 724751083 306072205 1755624920 963736876) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1811808618 199248744 1064989515 1818614494 724751083 306072205 1755624920 963736876) := by
  exact horner_zero_cell _ _
theorem First05FoldHornerCell2 : (word 1808477133 1814640166 120902494 897223237 543331118 660182338 1602602902 828260120) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1811808618 199248744 1064989515 1818614494 724751083 306072205 1755624920 963736876) = (word 1167305097 754616471 86789564 1836384652 110580811 567803589 1628928056 1975970140) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8845937001449794761) 1167305097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19724048649559653654) 754616471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2635308950596006709) 86789564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11880454972463467478) 1836384652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5628764301799843093) 110580811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14338568584385418865) 567803589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (190668273565348007) 1628928056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10234515104862719700) 1975970140 2147483647).mpr (by norm_num)
theorem First05FoldHornerCell1 : (word 2121124698 1796382875 1204698834 2100215579 975242428 1199564275 1998464929 1862673496) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1167305097 754616471 86789564 1836384652 110580811 567803589 1628928056 1975970140) = (word 1533444124 1996444376 285763978 1111038896 1824740418 112612530 1772176134 320066503) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-17352696205950791002) 1533444124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13272573807423128505) 1996444376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10301457972526273423) 285763978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8886133134481249708) 1111038896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10738899844420350645) 1824740418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11873030003080519916) 112612530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3641093111235426095) 1772176134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8395468976885231274) 320066503 2147483647).mpr (by norm_num)
theorem First05FoldHornerCell0 : (word 51644586 882331029 1934210639 348473635 635736865 740115249 809874982 1942465911) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1533444124 1996444376 285763978 1111038896 1824740418 112612530 1772176134 320066503) = (word 1688224733 545283144 1169499431 2023233691 717031942 1755927179 1053556043 59303756) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6961453064836850373) 1688224733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22352450457253225917) 545283144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1771561902516676228) 1169499431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16397193227146037214) 2023233691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1780968542767966993) 717031942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12131601703135943575) 1755927179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-144511193677116000) 1053556043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7669715286004092021) 59303756 2147483647).mpr (by norm_num)
def First05FoldTail4 : List WideExact := []
theorem First05FoldHorner4 : horner Opening0Point First05FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First05FoldTail3 : List WideExact := (word 1811808618 199248744 1064989515 1818614494 724751083 306072205 1755624920 963736876) :: First05FoldTail4
theorem First05FoldHorner3 : horner Opening0Point First05FoldTail3 = (word 1811808618 199248744 1064989515 1818614494 724751083 306072205 1755624920 963736876) := by
  rw [First05FoldTail3]
  exact horner_step _ _ _ _ _ First05FoldHorner4 First05FoldHornerCell3
def First05FoldTail2 : List WideExact := (word 1808477133 1814640166 120902494 897223237 543331118 660182338 1602602902 828260120) :: First05FoldTail3
theorem First05FoldHorner2 : horner Opening0Point First05FoldTail2 = (word 1167305097 754616471 86789564 1836384652 110580811 567803589 1628928056 1975970140) := by
  rw [First05FoldTail2]
  exact horner_step _ _ _ _ _ First05FoldHorner3 First05FoldHornerCell2
def First05FoldTail1 : List WideExact := (word 2121124698 1796382875 1204698834 2100215579 975242428 1199564275 1998464929 1862673496) :: First05FoldTail2
theorem First05FoldHorner1 : horner Opening0Point First05FoldTail1 = (word 1533444124 1996444376 285763978 1111038896 1824740418 112612530 1772176134 320066503) := by
  rw [First05FoldTail1]
  exact horner_step _ _ _ _ _ First05FoldHorner2 First05FoldHornerCell1
def First05FoldTail0 : List WideExact := (word 51644586 882331029 1934210639 348473635 635736865 740115249 809874982 1942465911) :: First05FoldTail1
theorem First05FoldHorner0 : horner Opening0Point First05FoldTail0 = (word 1688224733 545283144 1169499431 2023233691 717031942 1755927179 1053556043 59303756) := by
  rw [First05FoldTail0]
  exact horner_step _ _ _ _ _ First05FoldHorner1 First05FoldHornerCell0
theorem First05FoldSpine : List.ofFn First05FoldCoefficients = First05FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First05FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨5,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨5,by omega⟩) := by
  have hc := first_channels _ (⟨79656,by omega⟩ : Fin 262144) First05FoldCoefficients (First05FoldWords.trans First05FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨79656,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First05FoldSpine,First05FoldHorner0]
  have hv := congrFun Second05Fibre (0 : Fin 4)
  exact hv.symm
#print axioms First05FoldWords
#print axioms First05FoldEvaluation
#print axioms First05FoldActual
end AspisRefine.PinnedArithmetic
