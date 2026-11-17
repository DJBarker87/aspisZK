import AspisPinnedFirst07Slot0
import AspisPinnedFirst07Slot1
import AspisPinnedFirst07Slot2
import AspisPinnedFirst07Slot3
import AspisPinnedFirstGeometry07
import AspisPinnedSecondValue07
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
def First07FoldCoefficients : Fin 4 → WideExact := ![(word 1582370261 440496724 591467675 1891536488 1409860484 353429019 1940020059 1811680782),(word 1294755653 93984047 232765270 420935336 596065872 806151515 1112659734 1750894700),(word 669392075 1339269700 255040973 1190242330 262789292 677521075 1265009166 1377798817),(word 2047969035 1958106211 1883091856 1923043657 1134303207 1495349400 1820978003 1684210079)]
def First07FoldFibre : Fin 4 → WideExact := ![(word 2056276278 1534790549 169731092 747991997 1671715735 1856511748 1088183008 2092077920),(word 1129942233 2083294924 883923051 1278660805 699718488 253398453 453670332 869128646),(word 1220211335 1744220304 389607751 96959876 1974504131 101017472 1679783860 698906538),(word 1923051198 694648413 922608806 1147565980 1293503582 1350272050 243475742 1439126377)]
theorem First07FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨202807,by omega⟩ = First07FoldFibre := by
  funext t
  fin_cases t
  · exact First07Slot0Actual
  · exact First07Slot1Actual
  · exact First07Slot2Actual
  · exact First07Slot3Actual
theorem First07FoldPlus0 : (word 1582370261 440496724 591467675 1891536488 1409860484 353429019 1940020059 1811680782) + (word 1861772247 0 0 0 0 0 0 0) * (word 669392075 1339269700 255040973 1190242330 262789292 677521075 1265009166 1377798817) = (word 519367432 735300913 1600568895 1013326401 111975288 2128696924 770926670 1480603283) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1246255589179112786) 519367432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2493415159148512624) 735300913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (474828205970744006) 1600568895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2215960139090151998) 1013326401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (489253812064239608) 111975288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1261389934546034544) 2128696924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2355158959399436061) 770926670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2565147601251712581) 1480603283 2147483647).mpr (by norm_num)
theorem First07FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1861772247 0 0 0 0 0 0 0) * (word 669392075 1339269700 255040973 1190242330 262789292 677521075 1265009166 1377798817) = (word 1084480818 294804189 1009101220 1269273560 849598451 1775267905 978390258 1816406148) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1246255587596742525) 1084480818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2493415158708015900) 294804189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (474828205379276331) 1009101220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2215960137198615510) 1269273560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (489253810654379124) 849598451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1261389934192605525) 1775267905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2355158957459416002) 978390258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2565147599440031799) 1816406148 2147483647).mpr (by norm_num)
theorem First07FoldMinus0 : (word 1582370261 440496724 591467675 1891536488 1409860484 353429019 1940020059 1811680782) - (word 1084480818 294804189 1009101220 1269273560 849598451 1775267905 978390258 1816406148) = (word 497889443 145692535 1729850102 622262928 560262033 725644761 961629801 2142758281) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (497889443) 497889443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (145692535) 145692535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-417633545) 1729850102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (622262928) 622262928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (560262033) 560262033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1421838886) 725644761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (961629801) 961629801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4725366) 2142758281 2147483647).mpr (by norm_num)
theorem First07FoldPlus1 : (word 1294755653 93984047 232765270 420935336 596065872 806151515 1112659734 1750894700) + (word 1861772247 0 0 0 0 0 0 0) * (word 2047969035 1958106211 1883091856 1923043657 1134303207 1495349400 1820978003 1684210079) = (word 261751741 1014262310 1659964078 2037042663 1833106950 1415296905 1084799208 1009993083) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3812851913373127298) 261751741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3645547800412110164) 1014262310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3505888156285285702) 1659964078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3580269310792922615) 2037042663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2111814231071762001) 1833106950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2784000013294253315) 1415296905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3390246309495542475) 1084799208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3135615584950772213) 1009993083 2147483647).mpr (by norm_num)
theorem First07FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1861772247 0 0 0 0 0 0 0) * (word 2047969035 1958106211 1883091856 1923043657 1134303207 1495349400 1820978003 1684210079) = (word 1114479735 920278263 1427198808 1616107327 1237041078 609145390 2119623121 1406582030) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3812851912078371645) 1114479735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3645547800318126117) 920278263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3505888156052520432) 1427198808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3580269310371987279) 1616107327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2111814230475696129) 1237041078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2784000012488101800) 609145390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3390246308382882741) 2119623121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3135615583199877513) 1406582030 2147483647).mpr (by norm_num)
theorem First07FoldMinus1 : (word 1294755653 93984047 232765270 420935336 596065872 806151515 1112659734 1750894700) - (word 1114479735 920278263 1427198808 1616107327 1237041078 609145390 2119623121 1406582030) = (word 180275918 1321189431 953050109 952311656 1506508441 197006125 1140520260 344312670) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (180275918) 180275918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-826294216) 1321189431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1194433538) 953050109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1195171991) 952311656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-640975206) 1506508441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (197006125) 197006125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1006963387) 1140520260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (344312670) 344312670 2147483647).mpr (by norm_num)
theorem First07FoldEvaluation0 : (word 519367432 735300913 1600568895 1013326401 111975288 2128696924 770926670 1480603283) + (word 187808102 0 0 0 0 0 0 0) * (word 261751741 1014262310 1659964078 2037042663 1833106950 1415296905 1084799208 1009993083) = (word 2056276278 1534790549 169731092 747991997 1671715735 1856511748 1088183008 2092077920) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (49159098191773014) 2056276278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (190486680106536533) 1534790549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (311754704477928851) 169731092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (382573117244382027) 747991997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (344272337154484188) 1671715735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (265804227623221234) 1856511748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (203734081076509886) 1088183008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (189684885431961749) 2092077920 2147483647).mpr (by norm_num)
theorem First07FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 187808102 0 0 0 0 0 0 0) * (word 261751741 1014262310 1659964078 2037042663 1833106950 1415296905 1084799208 1009993083) = (word 1536908846 799489636 716645844 1882149243 1559740447 1875298471 317256338 611474637) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (49159097672405582) 1536908846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (190486679371235620) 799489636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (311754702877359956) 716645844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (382573116231055626) 1882149243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (344272337042508900) 1559740447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (265804225494524310) 1875298471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (203734080305583216) 317256338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (189684883951358466) 611474637 2147483647).mpr (by norm_num)
theorem First07FoldEvaluation1 : (word 519367432 735300913 1600568895 1013326401 111975288 2128696924 770926670 1480603283) - (word 1536908846 799489636 716645844 1882149243 1559740447 1875298471 317256338 611474637) = (word 1129942233 2083294924 883923051 1278660805 699718488 253398453 453670332 869128646) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1017541414) 1129942233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-64188723) 2083294924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (883923051) 883923051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-868822842) 1278660805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1447765159) 699718488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (253398453) 253398453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (453670332) 453670332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (869128646) 869128646 2147483647).mpr (by norm_num)
theorem First07FoldEvaluation2 : (word 497889443 145692535 1729850102 622262928 560262033 725644761 961629801 2142758281) + (word 1959675545 0 0 0 0 0 0 0) * (word 180275918 1321189431 953050109 952311656 1506508441 197006125 1140520260 344312670) = (word 1220211335 1744220304 389607751 96959876 1974504131 101017472 1679783860 698906538) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (353282308354914753) 1220211335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2589102618388857430) 1744220304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1867668993496734507) 389607751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1866221864103915448) 96959876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2952267750724037378) 1974504131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (386068086103357886) 101017472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2235049663060671501) 1679783860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (674741121375413431) 698906538 2147483647).mpr (by norm_num)
theorem First07FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1959675545 0 0 0 0 0 0 0) * (word 180275918 1321189431 953050109 952311656 1506508441 197006125 1140520260 344312670) = (word 722321892 1598527769 807241296 1622180595 1414242098 1522856358 718154059 703631904) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (353282307857025310) 722321892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2589102618243164895) 1598527769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1867668991766884405) 807241296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1866221863481652520) 1622180595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2952267750163775345) 1414242098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (386068085377713125) 1522856358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2235049662099041700) 718154059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (674741119232655150) 703631904 2147483647).mpr (by norm_num)
theorem First07FoldEvaluation3 : (word 497889443 145692535 1729850102 622262928 560262033 725644761 961629801 2142758281) - (word 722321892 1598527769 807241296 1622180595 1414242098 1522856358 718154059 703631904) = (word 1923051198 694648413 922608806 1147565980 1293503582 1350272050 243475742 1439126377) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-224432449) 1923051198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1452835234) 694648413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (922608806) 922608806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-999917667) 1147565980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-853980065) 1293503582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-797211597) 1350272050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (243475742) 243475742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1439126377) 1439126377 2147483647).mpr (by norm_num)
theorem First07FoldNegY : -(word 187808102 0 0 0 0 0 0 0) = (word 1959675545 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-187808102) 1959675545 2147483647).mpr (by norm_num)
theorem First07FoldEvaluation : FirstFold.fibreEvaluate ⟨202807,by omega⟩ First07FoldCoefficients = First07FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry07X,FirstGeometry07Y,First07FoldNegY]
  unfold First07FoldCoefficients
  rw [radix4_evaluate_normalized,First07FoldPlus0,First07FoldPlus1]
  have p0 : (word 1861772247 0 0 0 0 0 0 0) * (word 669392075 1339269700 255040973 1190242330 262789292 677521075 1265009166 1377798817) = (word 1084480818 294804189 1009101220 1269273560 849598451 1775267905 978390258 1816406148) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First07FoldProduct0
  have p1 : (word 1861772247 0 0 0 0 0 0 0) * (word 2047969035 1958106211 1883091856 1923043657 1134303207 1495349400 1820978003 1684210079) = (word 1114479735 920278263 1427198808 1616107327 1237041078 609145390 2119623121 1406582030) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First07FoldProduct1
  rw [p0,p1,First07FoldMinus0,First07FoldMinus1]
  have ep1 : (word 187808102 0 0 0 0 0 0 0) * (word 261751741 1014262310 1659964078 2037042663 1833106950 1415296905 1084799208 1009993083) = (word 1536908846 799489636 716645844 1882149243 1559740447 1875298471 317256338 611474637) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First07FoldEvalProduct1
  have ep3 : (word 1959675545 0 0 0 0 0 0 0) * (word 180275918 1321189431 953050109 952311656 1506508441 197006125 1140520260 344312670) = (word 722321892 1598527769 807241296 1622180595 1414242098 1522856358 718154059 703631904) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First07FoldEvalProduct3
  rw [First07FoldEvaluation0,First07FoldEvaluation2,ep1,ep3,First07FoldEvaluation1,First07FoldEvaluation3]
  rfl
theorem First07FoldHornerCell3 : (word 2047969035 1958106211 1883091856 1923043657 1134303207 1495349400 1820978003 1684210079) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 2047969035 1958106211 1883091856 1923043657 1134303207 1495349400 1820978003 1684210079) := by
  exact horner_zero_cell _ _
theorem First07FoldHornerCell2 : (word 669392075 1339269700 255040973 1190242330 262789292 677521075 1265009166 1377798817) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 2047969035 1958106211 1883091856 1923043657 1134303207 1495349400 1820978003 1684210079) = (word 1638759031 1692802671 1932650818 2094322020 1822912349 103464452 492936290 1014905242) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-16287871108109974673) 1638759031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25294374605203883786) 1692802671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7678039950682641772) 1932650818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16520927242785165770) 2094322020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-12817882512589326376) 1822912349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23057398552765534811) 103464452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3051482358183906698) 492936290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16057402122090546504) 1014905242 2147483647).mpr (by norm_num)
theorem First07FoldHornerCell1 : (word 1294755653 93984047 232765270 420935336 596065872 806151515 1112659734 1750894700) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1638759031 1692802671 1932650818 2094322020 1822912349 103464452 492936290 1014905242) = (word 1612593124 938761727 681923110 1158634581 1591238589 1933937444 490469699 771039409) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9355920446831458290) 1612593124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23654484833798268088) 938761727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-173110427776755665) 681923110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12021827228324275196) 1158634581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-12727389181876508209) 1591238589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14031381177581081972) 1933937444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2068927885100935382) 490469699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12468488149882056924) 771039409 2147483647).mpr (by norm_num)
theorem First07FoldHornerCell0 : (word 1582370261 440496724 591467675 1891536488 1409860484 353429019 1940020059 1811680782) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1612593124 938761727 681923110 1158634581 1591238589 1933937444 490469699 771039409) = (word 231980179 1599618572 1710407967 958835855 1915410503 37352825 1433390616 1941141231) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14223385308881553473) 231980179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12460369921643117872) 1599618572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3835777132556347626) 1710407967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10545021707838015950) 958835855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5952913410182818125) 1915410503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11740521968403515497) 37352825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1940738479972576044) 1433390616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11410368704148400938) 1941141231 2147483647).mpr (by norm_num)
def First07FoldTail4 : List WideExact := []
theorem First07FoldHorner4 : horner Opening0Point First07FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First07FoldTail3 : List WideExact := (word 2047969035 1958106211 1883091856 1923043657 1134303207 1495349400 1820978003 1684210079) :: First07FoldTail4
theorem First07FoldHorner3 : horner Opening0Point First07FoldTail3 = (word 2047969035 1958106211 1883091856 1923043657 1134303207 1495349400 1820978003 1684210079) := by
  rw [First07FoldTail3]
  exact horner_step _ _ _ _ _ First07FoldHorner4 First07FoldHornerCell3
def First07FoldTail2 : List WideExact := (word 669392075 1339269700 255040973 1190242330 262789292 677521075 1265009166 1377798817) :: First07FoldTail3
theorem First07FoldHorner2 : horner Opening0Point First07FoldTail2 = (word 1638759031 1692802671 1932650818 2094322020 1822912349 103464452 492936290 1014905242) := by
  rw [First07FoldTail2]
  exact horner_step _ _ _ _ _ First07FoldHorner3 First07FoldHornerCell2
def First07FoldTail1 : List WideExact := (word 1294755653 93984047 232765270 420935336 596065872 806151515 1112659734 1750894700) :: First07FoldTail2
theorem First07FoldHorner1 : horner Opening0Point First07FoldTail1 = (word 1612593124 938761727 681923110 1158634581 1591238589 1933937444 490469699 771039409) := by
  rw [First07FoldTail1]
  exact horner_step _ _ _ _ _ First07FoldHorner2 First07FoldHornerCell1
def First07FoldTail0 : List WideExact := (word 1582370261 440496724 591467675 1891536488 1409860484 353429019 1940020059 1811680782) :: First07FoldTail1
theorem First07FoldHorner0 : horner Opening0Point First07FoldTail0 = (word 231980179 1599618572 1710407967 958835855 1915410503 37352825 1433390616 1941141231) := by
  rw [First07FoldTail0]
  exact horner_step _ _ _ _ _ First07FoldHorner1 First07FoldHornerCell0
theorem First07FoldSpine : List.ofFn First07FoldCoefficients = First07FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First07FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨7,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨7,by omega⟩) := by
  have hc := first_channels _ (⟨202807,by omega⟩ : Fin 262144) First07FoldCoefficients (First07FoldWords.trans First07FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨202807,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First07FoldSpine,First07FoldHorner0]
  have hv := congrFun Second07Fibre (3 : Fin 4)
  exact hv.symm
#print axioms First07FoldWords
#print axioms First07FoldEvaluation
#print axioms First07FoldActual
end AspisRefine.PinnedArithmetic
