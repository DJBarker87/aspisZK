import AspisPinnedFirst20Slot0
import AspisPinnedFirst20Slot1
import AspisPinnedFirst20Slot2
import AspisPinnedFirst20Slot3
import AspisPinnedFirstGeometry20
import AspisPinnedSecondValue20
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
def First20FoldCoefficients : Fin 4 → WideExact := ![(word 867226723 746610039 1205920972 1876824607 235693116 1548108859 1964067289 287984184),(word 1722777173 1741180504 277765376 1661480289 1730908819 1247555142 1911891302 2028727872),(word 1753187037 317656203 1274639761 505100819 1445435570 1835395501 1890134532 1975115018),(word 603434032 1982979246 604828425 264162332 20883613 951941681 1301346005 534245589)]
def First20FoldFibre : Fin 4 → WideExact := ![(word 1593217703 1756555464 1920864022 1715125784 620553233 630590763 304542557 1191273966),(word 709210235 1612485647 649529171 2132862461 2379899 332379847 310661673 258998742),(word 1810666200 389217614 1954060416 1095649022 1884416590 1371090185 1225693886 1769132344),(word 1503296401 1375665078 299230279 416177514 582906389 1710890994 1720403746 80015331)]
theorem First20FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨71479,by omega⟩ = First20FoldFibre := by
  funext t
  fin_cases t
  · exact First20Slot0Actual
  · exact First20Slot1Actual
  · exact First20Slot2Actual
  · exact First20Slot3Actual
theorem First20FoldPlus0 : (word 867226723 746610039 1205920972 1876824607 235693116 1548108859 1964067289 287984184) + (word 267416613 0 0 0 0 0 0 0) * (word 1753187037 317656203 1274639761 505100819 1445435570 1835395501 1890134532 1975115018) = (word 1151213969 610778732 211454773 850252299 311466566 481485305 307602115 725136354) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (468831340257272404) 1151213969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (84946546651310478) 610778732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (340859848887670465) 211454773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (135072352117330654) 850252299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (386533484674817526) 311466566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (490815249940966972) 481485305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (505453376625847405) 307602115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (528178568686978218) 725136354 2147483647).mpr (by norm_num)
theorem First20FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 267416613 0 0 0 0 0 0 0) * (word 1753187037 317656203 1274639761 505100819 1445435570 1835395501 1890134532 1975115018) = (word 283987246 2011652340 1153017448 1120911339 75773450 1080860093 491018473 437152170) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (468831339390045681) 283987246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (84946545904700439) 2011652340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (340859847681749493) 1153017448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (135072350240506047) 1120911339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (386533484439124410) 75773450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (490815248392858113) 1080860093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (505453374661780116) 491018473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (528178568398994034) 437152170 2147483647).mpr (by norm_num)
theorem First20FoldMinus0 : (word 867226723 746610039 1205920972 1876824607 235693116 1548108859 1964067289 287984184) - (word 283987246 2011652340 1153017448 1120911339 75773450 1080860093 491018473 437152170) = (word 583239477 882441346 52903524 755913268 159919666 467248766 1473048816 1998315661) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (583239477) 583239477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1265042301) 882441346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (52903524) 52903524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (755913268) 755913268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (159919666) 159919666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (467248766) 467248766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1473048816) 1473048816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-149167986) 1998315661 2147483647).mpr (by norm_num)
theorem First20FoldPlus1 : (word 1722777173 1741180504 277765376 1661480289 1730908819 1247555142 1911891302 2028727872) + (word 267416613 0 0 0 0 0 0 0) * (word 603434032 1982979246 604828425 264162332 20883613 951941681 1301346005 534245589) = (word 352041081 953412632 142266054 508448097 1073267620 1293801070 1142557005 854155531) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (161368286729150789) 352041081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (530281595355794302) 953412632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (161741169137389901) 142266054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (70641397767101805) 508448097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5584626786571588) 1073267620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (254565021354101595) 1293801070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (348001542910072367) 1142557005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (142866147949297929) 854155531 2147483647).mpr (by norm_num)
theorem First20FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 267416613 0 0 0 0 0 0 0) * (word 603434032 1982979246 604828425 264162332 20883613 951941681 1301346005 534245589) = (word 776747555 1359715775 2011984325 994451455 1489842448 46245928 1378149350 972911306) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (161368285006373616) 776747555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (530281593614613798) 1359715775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (161741168859624525) 2011984325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (70641396105621516) 994451455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5584625055662769) 1489842448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (254565020106546453) 46245928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (348001540998181065) 1378149350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (142866145920570057) 972911306 2147483647).mpr (by norm_num)
theorem First20FoldMinus1 : (word 1722777173 1741180504 277765376 1661480289 1730908819 1247555142 1911891302 2028727872) - (word 776747555 1359715775 2011984325 994451455 1489842448 46245928 1378149350 972911306) = (word 946029618 381464729 413264698 667028834 241066371 1201309214 533741952 1055816566) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (946029618) 946029618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (381464729) 381464729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1734218949) 413264698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (667028834) 667028834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (241066371) 241066371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1201309214) 1201309214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (533741952) 533741952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1055816566) 1055816566 2147483647).mpr (by norm_num)
theorem First20FoldEvaluation0 : (word 1151213969 610778732 211454773 850252299 311466566 481485305 307602115 725136354) + (word 965155246 0 0 0 0 0 0 0) * (word 352041081 953412632 142266054 508448097 1073267620 1293801070 1142557005 854155531) = (word 1593217703 1756555464 1920864022 1715125784 620553233 630590763 304542557 1191273966) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (339774297285874895) 1593217703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (920191203988246204) 1756555464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (137308828557274057) 1920864022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (490731348988519161) 1715125784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1035869874116401086) 620553233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1248718890472398525) 630590763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1102744887537400345) 304542557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (824392692369701980) 1191273966 2147483647).mpr (by norm_num)
theorem First20FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 965155246 0 0 0 0 0 0 0) * (word 352041081 953412632 142266054 508448097 1073267620 1293801070 1142557005 854155531) = (word 442003734 1145776732 1709409249 864873485 309086667 149105458 2144424089 466137612) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (339774296134660926) 442003734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (920191203377467472) 1145776732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (137308828345819284) 1709409249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (490731348138266862) 864873485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1035869873804934520) 309086667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1248718889990913220) 149105458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1102744887229798230) 2144424089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (824392691644565626) 466137612 2147483647).mpr (by norm_num)
theorem First20FoldEvaluation1 : (word 1151213969 610778732 211454773 850252299 311466566 481485305 307602115 725136354) - (word 442003734 1145776732 1709409249 864873485 309086667 149105458 2144424089 466137612) = (word 709210235 1612485647 649529171 2132862461 2379899 332379847 310661673 258998742) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (709210235) 709210235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-534998000) 1612485647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1497954476) 649529171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-14621186) 2132862461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2379899) 2379899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (332379847) 332379847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1836821974) 310661673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (258998742) 258998742 2147483647).mpr (by norm_num)
theorem First20FoldEvaluation2 : (word 583239477 882441346 52903524 755913268 159919666 467248766 1473048816 1998315661) + (word 1182328401 0 0 0 0 0 0 0) * (word 946029618 381464729 413264698 667028834 241066371 1201309214 533741952 1055816566) = (word 1810666200 389217614 1954060416 1095649022 1884416590 1371090185 1225693886 1769132344) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1118517686131820295) 1810666200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (451016583958909675) 389217614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (488614589628991422) 1954060416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (788647135480027702) 1095649022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (285019617119222437) 1884416590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1420342002562435580) 1371090185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (631058270127827568) 1225693886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1248321914226406627) 1769132344 2147483647).mpr (by norm_num)
theorem First20FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1182328401 0 0 0 0 0 0 0) * (word 946029618 381464729 413264698 667028834 241066371 1201309214 533741952 1055816566) = (word 1227426723 1654259915 1901156892 339735754 1724496924 903841419 1900128717 1918300330) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1118517685548580818) 1227426723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (451016583076468329) 1654259915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (488614589576087898) 1901156892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (788647134724114434) 339735754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (285019616959302771) 1724496924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1420342002095186814) 903841419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (631058268654778752) 1900128717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1248321912228090966) 1918300330 2147483647).mpr (by norm_num)
theorem First20FoldEvaluation3 : (word 583239477 882441346 52903524 755913268 159919666 467248766 1473048816 1998315661) - (word 1227426723 1654259915 1901156892 339735754 1724496924 903841419 1900128717 1918300330) = (word 1503296401 1375665078 299230279 416177514 582906389 1710890994 1720403746 80015331) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-644187246) 1503296401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-771818569) 1375665078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1848253368) 299230279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (416177514) 416177514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1564577258) 582906389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-436592653) 1710890994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-427079901) 1720403746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (80015331) 80015331 2147483647).mpr (by norm_num)
theorem First20FoldNegY : -(word 965155246 0 0 0 0 0 0 0) = (word 1182328401 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-965155246) 1182328401 2147483647).mpr (by norm_num)
theorem First20FoldEvaluation : FirstFold.fibreEvaluate ⟨71479,by omega⟩ First20FoldCoefficients = First20FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry20X,FirstGeometry20Y,First20FoldNegY]
  unfold First20FoldCoefficients
  rw [radix4_evaluate_normalized,First20FoldPlus0,First20FoldPlus1]
  have p0 : (word 267416613 0 0 0 0 0 0 0) * (word 1753187037 317656203 1274639761 505100819 1445435570 1835395501 1890134532 1975115018) = (word 283987246 2011652340 1153017448 1120911339 75773450 1080860093 491018473 437152170) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First20FoldProduct0
  have p1 : (word 267416613 0 0 0 0 0 0 0) * (word 603434032 1982979246 604828425 264162332 20883613 951941681 1301346005 534245589) = (word 776747555 1359715775 2011984325 994451455 1489842448 46245928 1378149350 972911306) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First20FoldProduct1
  rw [p0,p1,First20FoldMinus0,First20FoldMinus1]
  have ep1 : (word 965155246 0 0 0 0 0 0 0) * (word 352041081 953412632 142266054 508448097 1073267620 1293801070 1142557005 854155531) = (word 442003734 1145776732 1709409249 864873485 309086667 149105458 2144424089 466137612) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First20FoldEvalProduct1
  have ep3 : (word 1182328401 0 0 0 0 0 0 0) * (word 946029618 381464729 413264698 667028834 241066371 1201309214 533741952 1055816566) = (word 1227426723 1654259915 1901156892 339735754 1724496924 903841419 1900128717 1918300330) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First20FoldEvalProduct3
  rw [First20FoldEvaluation0,First20FoldEvaluation2,ep1,ep3,First20FoldEvaluation1,First20FoldEvaluation3]
  rfl
theorem First20FoldHornerCell3 : (word 603434032 1982979246 604828425 264162332 20883613 951941681 1301346005 534245589) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 603434032 1982979246 604828425 264162332 20883613 951941681 1301346005 534245589) := by
  exact horner_zero_cell _ _
theorem First20FoldHornerCell2 : (word 1753187037 317656203 1274639761 505100819 1445435570 1835395501 1890134532 1975115018) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 603434032 1982979246 604828425 264162332 20883613 951941681 1301346005 534245589) = (word 1319506019 163406734 1264978893 840081697 1214441776 2010250986 1403592732 1001894241) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5972694224101139482) 1319506019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10633171746781145296) 163406734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5978105444859442620) 1264978893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9480958081915182806) 840081697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4462073331197421235) 1214441776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12050197667848663306) 2010250986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2769697071454158403) 1403592732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5685327387939242778) 1001894241 2147483647).mpr (by norm_num)
theorem First20FoldHornerCell1 : (word 1722777173 1741180504 277765376 1661480289 1730908819 1247555142 1911891302 2028727872) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1319506019 163406734 1264978893 840081697 1214441776 2010250986 1403592732 1001894241) = (word 1671884394 1773496321 1263672291 1488275937 2019485563 135394129 2068583710 666704168) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12912057210476388948) 1671884394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15487659504968333176) 1773496321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5405343353303113171) 1263672291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11217221108201563018) 1488275937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3487918857703780626) 2019485563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16872193522525392402) 135394129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1048025193499683430) 2068583710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12054828259723338824) 666704168 2147483647).mpr (by norm_num)
theorem First20FoldHornerCell0 : (word 867226723 746610039 1205920972 1876824607 235693116 1548108859 1964067289 287984184) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1671884394 1773496321 1263672291 1488275937 2019485563 135394129 2068583710 666704168) = (word 2061788922 38071859 656236101 1287196094 887181103 1432278893 1244384249 410263093) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7845580304648070547) 2061788922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28522109902289577599) 38071859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1770709044931919037) 656236101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18057819200088737780) 1287196094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4347355996347489874) 887181103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17345511770163220814) 1432278893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (978203739032993213) 1244384249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10988995659040988042) 410263093 2147483647).mpr (by norm_num)
def First20FoldTail4 : List WideExact := []
theorem First20FoldHorner4 : horner Opening0Point First20FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First20FoldTail3 : List WideExact := (word 603434032 1982979246 604828425 264162332 20883613 951941681 1301346005 534245589) :: First20FoldTail4
theorem First20FoldHorner3 : horner Opening0Point First20FoldTail3 = (word 603434032 1982979246 604828425 264162332 20883613 951941681 1301346005 534245589) := by
  rw [First20FoldTail3]
  exact horner_step _ _ _ _ _ First20FoldHorner4 First20FoldHornerCell3
def First20FoldTail2 : List WideExact := (word 1753187037 317656203 1274639761 505100819 1445435570 1835395501 1890134532 1975115018) :: First20FoldTail3
theorem First20FoldHorner2 : horner Opening0Point First20FoldTail2 = (word 1319506019 163406734 1264978893 840081697 1214441776 2010250986 1403592732 1001894241) := by
  rw [First20FoldTail2]
  exact horner_step _ _ _ _ _ First20FoldHorner3 First20FoldHornerCell2
def First20FoldTail1 : List WideExact := (word 1722777173 1741180504 277765376 1661480289 1730908819 1247555142 1911891302 2028727872) :: First20FoldTail2
theorem First20FoldHorner1 : horner Opening0Point First20FoldTail1 = (word 1671884394 1773496321 1263672291 1488275937 2019485563 135394129 2068583710 666704168) := by
  rw [First20FoldTail1]
  exact horner_step _ _ _ _ _ First20FoldHorner2 First20FoldHornerCell1
def First20FoldTail0 : List WideExact := (word 867226723 746610039 1205920972 1876824607 235693116 1548108859 1964067289 287984184) :: First20FoldTail1
theorem First20FoldHorner0 : horner Opening0Point First20FoldTail0 = (word 2061788922 38071859 656236101 1287196094 887181103 1432278893 1244384249 410263093) := by
  rw [First20FoldTail0]
  exact horner_step _ _ _ _ _ First20FoldHorner1 First20FoldHornerCell0
theorem First20FoldSpine : List.ofFn First20FoldCoefficients = First20FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First20FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨20,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨20,by omega⟩) := by
  have hc := first_channels _ (⟨71479,by omega⟩ : Fin 262144) First20FoldCoefficients (First20FoldWords.trans First20FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨71479,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First20FoldSpine,First20FoldHorner0]
  have hv := congrFun Second20Fibre (3 : Fin 4)
  exact hv.symm
#print axioms First20FoldWords
#print axioms First20FoldEvaluation
#print axioms First20FoldActual
end AspisRefine.PinnedArithmetic
