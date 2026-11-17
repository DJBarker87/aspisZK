import AspisPinnedFirst17Slot0
import AspisPinnedFirst17Slot1
import AspisPinnedFirst17Slot2
import AspisPinnedFirst17Slot3
import AspisPinnedFirstGeometry17
import AspisPinnedSecondValue17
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
def First17FoldCoefficients : Fin 4 → WideExact := ![(word 616187719 462546141 257442934 1347557514 1725512318 1723450855 435277397 791455410),(word 938378229 1632325989 1909054615 562592935 1325293652 782577409 2096672699 1905302836),(word 584505482 210762797 469389280 1276438904 360065104 227522263 591434727 1570751882),(word 217775792 1757377117 1769873719 281500737 709614674 1960213231 803036766 1110096789)]
def First17FoldFibre : Fin 4 → WideExact := ![(word 1801790623 1437372232 873517308 8911913 1006426543 712969626 571730468 1082018886),(word 1700071463 947815423 666701632 552488740 1525834888 1298545472 1211331745 1069903605),(word 1775515774 433022447 1306169448 317788836 2024400829 1664183106 2123006087 1098582017),(word 1482340310 1179458109 330866995 216073273 197903365 1070621569 2130008582 2062800779)]
theorem First17FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨58591,by omega⟩ = First17FoldFibre := by
  funext t
  fin_cases t
  · exact First17Slot0Actual
  · exact First17Slot1Actual
  · exact First17Slot2Actual
  · exact First17Slot3Actual
theorem First17FoldPlus0 : (word 616187719 462546141 257442934 1347557514 1725512318 1723450855 435277397 791455410) + (word 757564219 0 0 0 0 0 0 0) * (word 584505482 210762797 469389280 1276438904 360065104 227522263 591434727 1570751882) = (word 1750931043 118852004 770109470 1354442150 192388892 1005757549 1965272930 2219422) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (442800439588736277) 1750931043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (159666354166106684) 118852004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (355592523567615254) 770109470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (966984442757533490) 1354442150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (272772441026426094) 192388892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (172362727198158452) 1005757549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (448049787484510610) 1965272930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1189945423521565568) 2219422 2147483647).mpr (by norm_num)
theorem First17FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 757564219 0 0 0 0 0 0 0) * (word 584505482 210762797 469389280 1276438904 360065104 227522263 591434727 1570751882) = (word 1134743324 1803789510 512666536 6884636 614360221 1429790341 1529995533 1358247659) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (442800438972548558) 1134743324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (159666353703560543) 1803789510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (355592523310172320) 512666536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (966984441409975976) 6884636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (272772439300913776) 614360221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (172362725474707597) 1429790341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (448049787049233213) 1529995533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1189945422730110158) 1358247659 2147483647).mpr (by norm_num)
theorem First17FoldMinus0 : (word 616187719 462546141 257442934 1347557514 1725512318 1723450855 435277397 791455410) - (word 1134743324 1803789510 512666536 6884636 614360221 1429790341 1529995533 1358247659) = (word 1628928042 806240278 1892260045 1340672878 1111152097 293660514 1052765511 1580691398) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-518555605) 1628928042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1341243369) 806240278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-255223602) 1892260045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1340672878) 1340672878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1111152097) 1111152097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (293660514) 293660514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1094718136) 1052765511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-566792249) 1580691398 2147483647).mpr (by norm_num)
theorem First17FoldPlus1 : (word 938378229 1632325989 1909054615 562592935 1325293652 782577409 2096672699 1905302836) + (word 757564219 0 0 0 0 0 0 0) * (word 217775792 1757377117 1769873719 281500737 709614674 1960213231 803036766 1110096789) = (word 1736410583 1729030082 745705864 75646723 1772214057 1134315889 1132208920 1802603097) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (164979148721964677) 1736410583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1331326024760902612) 1729030082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1340793003571915076) 745705864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (213254886535922338) 75646723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (537578687625043258) 1772214057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1484987406198558998) 1134315889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (608351922559748453) 1132208920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (840969608878495627) 1802603097 2147483647).mpr (by norm_num)
theorem First17FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 757564219 0 0 0 0 0 0 0) * (word 217775792 1757377117 1769873719 281500737 709614674 1960213231 803036766 1110096789) = (word 798032354 96704093 984134896 1660537435 446920405 351738480 1183019868 2044783908) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (164979147783586448) 798032354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1331326023128576623) 96704093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1340793001662860461) 984134896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (213254885973329403) 1660537435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (537578686299749606) 446920405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1484987405415981589) 351738480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (608351920463075754) 1183019868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (840969606973192791) 2044783908 2147483647).mpr (by norm_num)
theorem First17FoldMinus1 : (word 938378229 1632325989 1909054615 562592935 1325293652 782577409 2096672699 1905302836) - (word 798032354 96704093 984134896 1660537435 446920405 351738480 1183019868 2044783908) = (word 140345875 1535621896 924919719 1049539147 878373247 430838929 913652831 2008002575) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (140345875) 140345875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1535621896) 1535621896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (924919719) 924919719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1097944500) 1049539147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (878373247) 878373247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (430838929) 430838929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (913652831) 913652831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-139481072) 2008002575 2147483647).mpr (by norm_num)
theorem First17FoldEvaluation0 : (word 1750931043 118852004 770109470 1354442150 192388892 1005757549 1965272930 2219422) + (word 54171518 0 0 0 0 0 0 0) * (word 1736410583 1729030082 745705864 75646723 1772214057 1134315889 1132208920 1802603097) = (word 1801790623 1437372232 873517308 8911913 1006426543 712969626 571730468 1082018886) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (94063998903306037) 1801790623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (93664184328456480) 1437372232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (40396019404491022) 873517308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4097899171077664) 8911913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (96003525881017418) 1006426543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (61447614604407051) 712969626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (61333477854813490) 571730468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (97649746118210668) 1082018886 2147483647).mpr (by norm_num)
theorem First17FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 54171518 0 0 0 0 0 0 0) * (word 1736410583 1729030082 745705864 75646723 1772214057 1134315889 1132208920 1802603097) = (word 50859580 1318520228 103407838 801953410 814037651 1854695724 753941185 1079799464) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (94063997152374994) 50859580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (93664184209604476) 1318520228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (40396018634381552) 103407838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4097897816635514) 801953410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (96003525688628526) 814037651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (61447613598649502) 1854695724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (61333475889540560) 753941185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (97649746115991246) 1079799464 2147483647).mpr (by norm_num)
theorem First17FoldEvaluation1 : (word 1750931043 118852004 770109470 1354442150 192388892 1005757549 1965272930 2219422) - (word 50859580 1318520228 103407838 801953410 814037651 1854695724 753941185 1079799464) = (word 1700071463 947815423 666701632 552488740 1525834888 1298545472 1211331745 1069903605) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1700071463) 1700071463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1199668224) 947815423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (666701632) 666701632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (552488740) 552488740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-621648759) 1525834888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-848938175) 1298545472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1211331745) 1211331745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1077580042) 1069903605 2147483647).mpr (by norm_num)
theorem First17FoldEvaluation2 : (word 1628928042 806240278 1892260045 1340672878 1111152097 293660514 1052765511 1580691398) + (word 2093312129 0 0 0 0 0 0 0) * (word 140345875 1535621896 924919719 1049539147 878373247 430838929 913652831 2008002575) = (word 1775515774 433022447 1306169448 317788836 2024400829 1664183106 2123006087 1098582017) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (293787724021545917) 1775515774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3214535941261016862) 433022447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1936145668026231796) 1306169448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2197013027616086841) 317788836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1838709372845364960) 2024400829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (901880356014730355) 1664183106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1912560553880252710) 2123006087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4203376146891423573) 1098582017 2147483647).mpr (by norm_num)
theorem First17FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 2093312129 0 0 0 0 0 0 0) * (word 140345875 1535621896 924919719 1049539147 878373247 430838929 913652831 2008002575) = (word 146587732 1774265816 1561393050 1124599605 913248732 1370522592 1070240576 1665374266) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (293787722392617875) 146587732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3214535940454776584) 1774265816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1936145666133971751) 1561393050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2197013026275413963) 1124599605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1838709371734212863) 913248732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (901880355721069841) 1370522592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1912560552827487199) 1070240576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4203376145310732175) 1665374266 2147483647).mpr (by norm_num)
theorem First17FoldEvaluation3 : (word 1628928042 806240278 1892260045 1340672878 1111152097 293660514 1052765511 1580691398) - (word 146587732 1774265816 1561393050 1124599605 913248732 1370522592 1070240576 1665374266) = (word 1482340310 1179458109 330866995 216073273 197903365 1070621569 2130008582 2062800779) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1482340310) 1482340310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-968025538) 1179458109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (330866995) 330866995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (216073273) 216073273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (197903365) 197903365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1076862078) 1070621569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-17475065) 2130008582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-84682868) 2062800779 2147483647).mpr (by norm_num)
theorem First17FoldNegY : -(word 54171518 0 0 0 0 0 0 0) = (word 2093312129 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-54171518) 2093312129 2147483647).mpr (by norm_num)
theorem First17FoldEvaluation : FirstFold.fibreEvaluate ⟨58591,by omega⟩ First17FoldCoefficients = First17FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry17X,FirstGeometry17Y,First17FoldNegY]
  unfold First17FoldCoefficients
  rw [radix4_evaluate_normalized,First17FoldPlus0,First17FoldPlus1]
  have p0 : (word 757564219 0 0 0 0 0 0 0) * (word 584505482 210762797 469389280 1276438904 360065104 227522263 591434727 1570751882) = (word 1134743324 1803789510 512666536 6884636 614360221 1429790341 1529995533 1358247659) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First17FoldProduct0
  have p1 : (word 757564219 0 0 0 0 0 0 0) * (word 217775792 1757377117 1769873719 281500737 709614674 1960213231 803036766 1110096789) = (word 798032354 96704093 984134896 1660537435 446920405 351738480 1183019868 2044783908) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First17FoldProduct1
  rw [p0,p1,First17FoldMinus0,First17FoldMinus1]
  have ep1 : (word 54171518 0 0 0 0 0 0 0) * (word 1736410583 1729030082 745705864 75646723 1772214057 1134315889 1132208920 1802603097) = (word 50859580 1318520228 103407838 801953410 814037651 1854695724 753941185 1079799464) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First17FoldEvalProduct1
  have ep3 : (word 2093312129 0 0 0 0 0 0 0) * (word 140345875 1535621896 924919719 1049539147 878373247 430838929 913652831 2008002575) = (word 146587732 1774265816 1561393050 1124599605 913248732 1370522592 1070240576 1665374266) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First17FoldEvalProduct3
  rw [First17FoldEvaluation0,First17FoldEvaluation2,ep1,ep3,First17FoldEvaluation1,First17FoldEvaluation3]
  rfl
theorem First17FoldHornerCell3 : (word 217775792 1757377117 1769873719 281500737 709614674 1960213231 803036766 1110096789) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 217775792 1757377117 1769873719 281500737 709614674 1960213231 803036766 1110096789) := by
  exact horner_zero_cell _ _
theorem First17FoldHornerCell2 : (word 584505482 210762797 469389280 1276438904 360065104 227522263 591434727 1570751882) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 217775792 1757377117 1769873719 281500737 709614674 1960213231 803036766 1110096789) = (word 453092753 1753555515 1140949748 746088592 578362277 1456644309 1992241438 1919287258) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11294008498637346980) 453092753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12877295288369967756) 1753555515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7697148739854202123) 1140949748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8738038469931100460) 746088592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8774517912904675646) 578362277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16721332299428686478) 1456644309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2107848370411250951) 1992241438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10216348471189207612) 1919287258 2147483647).mpr (by norm_num)
theorem First17FoldHornerCell1 : (word 938378229 1632325989 1909054615 562592935 1325293652 782577409 2096672699 1905302836) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 453092753 1753555515 1140949748 746088592 578362277 1456644309 1992241438 1919287258) = (word 899706725 427491014 1200433777 323103779 603921993 826464026 837498186 1762493354) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-16233828248353195783) 899706725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17764226979599258143) 427491014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-12271326888300498936) 1200433777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11975391101962938012) 323103779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9417957299032048941) 603921993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19477195797398358610) 826464026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1982243216989100877) 837498186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10373817008710950002) 1762493354 2147483647).mpr (by norm_num)
theorem First17FoldHornerCell0 : (word 616187719 462546141 257442934 1347557514 1725512318 1723450855 435277397 791455410) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 899706725 427491014 1200433777 323103779 603921993 826464026 837498186 1762493354) = (word 1814049183 1788289697 1512601199 1772455516 1141161567 1857052918 827602415 1132004696) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10121997761960128434) 1814049183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10706261330709353142) 1788289697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6469371360694494107) 1512601199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4967006862693683586) 1772455516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6747461581295298689) 1141161567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14759863097921715809) 1857052918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526063314577018455) 827602415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9048614014976966740) 1132004696 2147483647).mpr (by norm_num)
def First17FoldTail4 : List WideExact := []
theorem First17FoldHorner4 : horner Opening0Point First17FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First17FoldTail3 : List WideExact := (word 217775792 1757377117 1769873719 281500737 709614674 1960213231 803036766 1110096789) :: First17FoldTail4
theorem First17FoldHorner3 : horner Opening0Point First17FoldTail3 = (word 217775792 1757377117 1769873719 281500737 709614674 1960213231 803036766 1110096789) := by
  rw [First17FoldTail3]
  exact horner_step _ _ _ _ _ First17FoldHorner4 First17FoldHornerCell3
def First17FoldTail2 : List WideExact := (word 584505482 210762797 469389280 1276438904 360065104 227522263 591434727 1570751882) :: First17FoldTail3
theorem First17FoldHorner2 : horner Opening0Point First17FoldTail2 = (word 453092753 1753555515 1140949748 746088592 578362277 1456644309 1992241438 1919287258) := by
  rw [First17FoldTail2]
  exact horner_step _ _ _ _ _ First17FoldHorner3 First17FoldHornerCell2
def First17FoldTail1 : List WideExact := (word 938378229 1632325989 1909054615 562592935 1325293652 782577409 2096672699 1905302836) :: First17FoldTail2
theorem First17FoldHorner1 : horner Opening0Point First17FoldTail1 = (word 899706725 427491014 1200433777 323103779 603921993 826464026 837498186 1762493354) := by
  rw [First17FoldTail1]
  exact horner_step _ _ _ _ _ First17FoldHorner2 First17FoldHornerCell1
def First17FoldTail0 : List WideExact := (word 616187719 462546141 257442934 1347557514 1725512318 1723450855 435277397 791455410) :: First17FoldTail1
theorem First17FoldHorner0 : horner Opening0Point First17FoldTail0 = (word 1814049183 1788289697 1512601199 1772455516 1141161567 1857052918 827602415 1132004696) := by
  rw [First17FoldTail0]
  exact horner_step _ _ _ _ _ First17FoldHorner1 First17FoldHornerCell0
theorem First17FoldSpine : List.ofFn First17FoldCoefficients = First17FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First17FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨17,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨17,by omega⟩) := by
  have hc := first_channels _ (⟨58591,by omega⟩ : Fin 262144) First17FoldCoefficients (First17FoldWords.trans First17FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨58591,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First17FoldSpine,First17FoldHorner0]
  have hv := congrFun Second17Fibre (3 : Fin 4)
  exact hv.symm
#print axioms First17FoldWords
#print axioms First17FoldEvaluation
#print axioms First17FoldActual
end AspisRefine.PinnedArithmetic
