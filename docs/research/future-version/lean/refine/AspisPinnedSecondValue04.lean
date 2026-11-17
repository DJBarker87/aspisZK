import AspisPinnedSecondGeometry04
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup03
import AspisPinnedOpeningDigits30
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes
def Second04Leaf : Fin 4 → WideExact := ![(word 2110853160 2136747683 1296254084 1618570350 1034216314 620989063 1140194373 572611144),(word 1216826012 1596922989 1761575165 2053170166 2043071514 2071250313 1678206748 1090908828),(word 1506057721 1646339187 1117887330 182795958 1661369238 1891049458 240452117 363337669),(word 799453305 1400099189 1154769049 612985512 109127715 1134957433 667590330 1298412970)]
def Second04Coefficients : Fin 4 → WideExact := ![(word 334555726 1695027262 1332621407 43138673 1748817107 892690655 931610892 294446741),(word 1015050640 374669629 885600718 2009935019 1912887357 1721998187 574248063 597068426),(word 188552062 1112162772 2137500390 664808534 245268677 1552601942 2068200875 1790096483),(word 26247431 600679539 1769668172 375721565 1023195183 1563870320 1647988313 1409497941)]
theorem Second04Selected : selectedPosition pinnedQueries 2 52038 = some 4 := by rfl
theorem Second04Packed : packed pinnedParsed pinnedQueries 2 52038 = some (slice proofBytes 14055 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 52038 4 Second04Selected
theorem Second04Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 14055 128) = some Second04Leaf := by
  rw [leaf2_4Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second04Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨52038,by omega⟩ : Fin 65536) t)) = Second04Leaf :=
  selected_final_fibre _ _ _ _ _ Second04Packed Second04Decode
theorem Second04X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨52038,by omega⟩ = (word 813683449 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨208152,by omega⟩) = _
  rw [SecondGeometry04X0]
  rfl
theorem Second04X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨52038,by omega⟩ = (word 127186839 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨208154,by omega⟩) = _
  rw [SecondGeometry04X1]
  rfl
theorem Second04X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨52038,by omega⟩ = (word 1721215010 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨104076,by omega⟩) = _
  rw [SecondGeometry04X2]
  rfl
theorem Second04Plus0 : (word 334555726 1695027262 1332621407 43138673 1748817107 892690655 931610892 294446741) + (word 1721215010 0 0 0 0 0 0 0) * (word 188552062 1112162772 2137500390 664808534 245268677 1552601942 2068200875 1790096483) = (word 1663839586 1866835336 455172801 1835870258 1538643914 1346119688 335458737 831759986) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (324538639615406346) 1663839586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1914271258424634982) 1866835336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3679097756481475307) 455172801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1144278427540034013) 1835870258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (422160130084058877) 1538643914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2672361768018240075) 1346119688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3559818390676744642) 335458737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3081140936182256571) 831759986 2147483647).mpr (by norm_num)
theorem Second04Product0 : (word 0 0 0 0 0 0 0 0) + (word 1721215010 0 0 0 0 0 0 0) * (word 188552062 1112162772 2137500390 664808534 245268677 1552601942 2068200875 1790096483) = (word 1329283860 171808074 1270035041 1792731585 1937310454 453429033 1551331492 537313245) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (324538639280850620) 1329283860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1914271256729607720) 171808074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3679097755148853900) 1270035041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1144278427496895340) 1792731585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (422160128335241770) 1937310454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2672361767125549420) 453429033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3559818389745133750) 1551331492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3081140935887809830) 537313245 2147483647).mpr (by norm_num)
theorem Second04Minus0 : (word 334555726 1695027262 1332621407 43138673 1748817107 892690655 931610892 294446741) - (word 1329283860 171808074 1270035041 1792731585 1937310454 453429033 1551331492 537313245) = (word 1152755513 1523219188 62586366 397890735 1958990300 439261622 1527763047 1904617143) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-994728134) 1152755513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1749592912) 397890735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-188493347) 1958990300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-619720600) 1527763047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-242866504) 1904617143 2147483647).mpr (by norm_num)
theorem Second04Plus1 : (word 1015050640 374669629 885600718 2009935019 1912887357 1721998187 574248063 597068426) + (word 1721215010 0 0 0 0 0 0 0) * (word 26247431 600679539 1769668172 375721565 1023195183 1563870320 1647988313 1409497941) = (word 750792150 974625582 157275185 1534340377 1930316670 26822626 1822227599 191713607) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (45177473226189950) 750792150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1033898639101350019) 974625582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3045979421251262438) 157275185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (646697599268625669) 1534340377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1761138909052184187) 1930316670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2691757070199501387) 26822626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2836542221214426193) 1822227599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2426049013210362836) 191713607 2147483647).mpr (by norm_num)
theorem Second04Product1 : (word 0 0 0 0 0 0 0 0) + (word 1721215010 0 0 0 0 0 0 0) * (word 26247431 600679539 1769668172 375721565 1023195183 1563870320 1647988313 1409497941) = (word 1883225157 599955953 1419158114 1671889005 17429313 452308086 1247979536 1742128828) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (45177472211139310) 1883225157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1033898638726680390) 599955953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3045979420365661720) 1419158114 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (646697597258690650) 1671889005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1761138907139296830) 17429313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2691757068477503200) 452308086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2836542220640178130) 1247979536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2426049012613294410) 1742128828 2147483647).mpr (by norm_num)
theorem Second04Minus1 : (word 1015050640 374669629 885600718 2009935019 1912887357 1721998187 574248063 597068426) - (word 1883225157 599955953 1419158114 1671889005 17429313 452308086 1247979536 1742128828) = (word 1279309130 1922197323 1613926251 338046014 1895458044 1269690101 1473752174 1002423245) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-868174517) 1279309130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-225286324) 1922197323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-533557396) 1613926251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-673731473) 1473752174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1145060402) 1002423245 2147483647).mpr (by norm_num)
theorem Second04Evaluation0 : (word 1663839586 1866835336 455172801 1835870258 1538643914 1346119688 335458737 831759986) + (word 813683449 0 0 0 0 0 0 0) * (word 750792150 974625582 157275185 1534340377 1930316670 26822626 1822227599 191713607) = (word 2110853160 2136747683 1296254084 1618570350 1034216314 620989063 1140194373 572611144) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (610907147757964936) 2110853160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (793036706912227654) 2136747683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (127972215428085866) 1296254084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1248467371733190531) 1618570350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1570666727246438744) 1034216314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21825128181036762) 620989063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1482716437952767688) 1140194373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (155994189795750529) 572611144 2147483647).mpr (by norm_num)
theorem Second04EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 813683449 0 0 0 0 0 0 0) * (word 750792150 974625582 157275185 1534340377 1930316670 26822626 1822227599 191713607) = (word 447013574 269912347 841081283 1930183739 1643056047 1422353022 804735636 1888334805) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (610907146094125350) 447013574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (793036705045392318) 269912347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (127972214972913065) 841081283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1248467369897320273) 1930183739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1570666725707794830) 1643056047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21825126834917074) 1422353022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1482716437617308951) 804735636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (155994188963990543) 1888334805 2147483647).mpr (by norm_num)
theorem Second04Evaluation1 : (word 1663839586 1866835336 455172801 1835870258 1538643914 1346119688 335458737 831759986) - (word 447013574 269912347 841081283 1930183739 1643056047 1422353022 804735636 1888334805) = (word 1216826012 1596922989 1761575165 2053170166 2043071514 2071250313 1678206748 1090908828) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-385908482) 1761575165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-94313481) 2053170166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-104412133) 2043071514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-76233334) 2071250313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-469276899) 1678206748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1056574819) 1090908828 2147483647).mpr (by norm_num)
theorem Second04Evaluation2 : (word 1152755513 1523219188 62586366 397890735 1958990300 439261622 1527763047 1904617143) + (word 127186839 0 0 0 0 0 0 0) * (word 1279309130 1922197323 1613926251 338046014 1895458044 1269690101 1473752174 1002423245) = (word 1506057721 1646339187 1117887330 182795958 1661369238 1891049458 240452117 363337669) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (162711285501295583) 1506057721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (244478202969851185) 1646339187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (205270178306396955) 1117887330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (42995004355100481) 182795958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (241077319032473216) 1661369238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (161487870895042361) 1891049458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (187441882008201033) 240452117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (127495045776289698) 363337669 2147483647).mpr (by norm_num)
theorem Second04EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 127186839 0 0 0 0 0 0 0) * (word 1279309130 1922197323 1613926251 338046014 1895458044 1269690101 1473752174 1002423245) = (word 353302208 123119999 1055300964 1932388870 1849862585 1451787836 860172717 606204173) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (162711284348540070) 353302208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (244478201446631997) 123119999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (205270178243810589) 1055300964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (42995003957209746) 1932388870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (241077317073482916) 1849862585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (161487870455780739) 1451787836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (187441880480437986) 860172717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (127495043871672555) 606204173 2147483647).mpr (by norm_num)
theorem Second04Evaluation3 : (word 1152755513 1523219188 62586366 397890735 1958990300 439261622 1527763047 1904617143) - (word 353302208 123119999 1055300964 1932388870 1849862585 1451787836 860172717 606204173) = (word 799453305 1400099189 1154769049 612985512 109127715 1134957433 667590330 1298412970) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-992714598) 1154769049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1534498135) 612985512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1012526214) 1134957433 2147483647).mpr (by norm_num)
theorem Second04Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨52038,by omega⟩) (SecondFoldRestoration.x1 ⟨52038,by omega⟩)
    (SecondFoldRestoration.x2 ⟨52038,by omega⟩) Second04Coefficients = Second04Leaf := by
  rw [Second04X0,Second04X1,Second04X2]
  unfold Second04Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second04Plus0,Second04Plus1]
  have p0 : (word 1721215010 0 0 0 0 0 0 0) * (word 188552062 1112162772 2137500390 664808534 245268677 1552601942 2068200875 1790096483) = (word 1329283860 171808074 1270035041 1792731585 1937310454 453429033 1551331492 537313245) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second04Product0
  have p1 : (word 1721215010 0 0 0 0 0 0 0) * (word 26247431 600679539 1769668172 375721565 1023195183 1563870320 1647988313 1409497941) = (word 1883225157 599955953 1419158114 1671889005 17429313 452308086 1247979536 1742128828) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second04Product1
  rw [p0,p1,Second04Minus0,Second04Minus1]
  have ep1 : (word 813683449 0 0 0 0 0 0 0) * (word 750792150 974625582 157275185 1534340377 1930316670 26822626 1822227599 191713607) = (word 447013574 269912347 841081283 1930183739 1643056047 1422353022 804735636 1888334805) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second04EvalProduct1
  have ep3 : (word 127186839 0 0 0 0 0 0 0) * (word 1279309130 1922197323 1613926251 338046014 1895458044 1269690101 1473752174 1002423245) = (word 353302208 123119999 1055300964 1932388870 1849862585 1451787836 860172717 606204173) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second04EvalProduct3
  rw [Second04Evaluation0,Second04Evaluation2,ep1,ep3,Second04Evaluation1,Second04Evaluation3]
  rfl
theorem Second04HornerCell3 : (word 26247431 600679539 1769668172 375721565 1023195183 1563870320 1647988313 1409497941) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 26247431 600679539 1769668172 375721565 1023195183 1563870320 1647988313 1409497941) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second04HornerCell2 : (word 188552062 1112162772 2137500390 664808534 245268677 1552601942 2068200875 1790096483) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 26247431 600679539 1769668172 375721565 1023195183 1563870320 1647988313 1409497941) = (word 849288247 1705240980 2090908594 897979600 2014811068 600215777 485938078 2014186055) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12217665408366618588) 849288247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20337134796274393311) 1705240980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4196659779074274465) 2090908594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15750689348491326407) 897979600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1783513258052275339) 2014811068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19590907770700090169) 600215777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1797004880252393160) 485938078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9115705388573593284) 2014186055 2147483647).mpr (by norm_num)
theorem Second04HornerCell1 : (word 1015050640 374669629 885600718 2009935019 1912887357 1721998187 574248063 597068426) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 849288247 1705240980 2090908594 897979600 2014811068 600215777 485938078 2014186055) = (word 1679807993 272409023 28210682 1622382837 1862844832 1172302753 914157586 11319764) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7650528166419096666) 1679807993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24157917081593466507) 272409023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7209595379580815467) 28210682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13286401724835039488) 1622382837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5156832842811293202) 1862844832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19763880015600622411) 1172302753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-187652188222109334) 914157586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14614642490859942397) 11319764 2147483647).mpr (by norm_num)
theorem Second04HornerCell0 : (word 334555726 1695027262 1332621407 43138673 1748817107 892690655 931610892 294446741) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1679807993 272409023 28210682 1622382837 1862844832 1172302753 914157586 11319764) = (word 1418445092 1378656075 1464953795 983404781 2138705617 1599852646 1232394739 1172822871) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4970523963122682991) 1418445092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17403345218415258302) 1378656075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1742847607101832815) 1464953795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13680487897808493157) 983404781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4515390729990842697) 2138705617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10239035991355233900) 1599852646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2167340544752941175) 1232394739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8102101034857854824) 1172822871 2147483647).mpr (by norm_num)
def Second04Value : WideExact := (word 1418445092 1378656075 1464953795 983404781 2138705617 1599852646 1232394739 1172822871)
attribute [local irreducible] horner word
def Second04Tail4 : List WideExact := []
theorem Second04Horner4 : horner Opening1Point Second04Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second04Tail4,horner,word]; rfl
def Second04Tail3 : List WideExact := (word 26247431 600679539 1769668172 375721565 1023195183 1563870320 1647988313 1409497941) :: Second04Tail4
theorem Second04Horner3 : horner Opening1Point Second04Tail3 = (word 26247431 600679539 1769668172 375721565 1023195183 1563870320 1647988313 1409497941) := by
  rw [Second04Tail3]
  exact horner_step _ _ _ _ _ Second04Horner4 Second04HornerCell3
def Second04Tail2 : List WideExact := (word 188552062 1112162772 2137500390 664808534 245268677 1552601942 2068200875 1790096483) :: Second04Tail3
theorem Second04Horner2 : horner Opening1Point Second04Tail2 = (word 849288247 1705240980 2090908594 897979600 2014811068 600215777 485938078 2014186055) := by
  rw [Second04Tail2]
  exact horner_step _ _ _ _ _ Second04Horner3 Second04HornerCell2
def Second04Tail1 : List WideExact := (word 1015050640 374669629 885600718 2009935019 1912887357 1721998187 574248063 597068426) :: Second04Tail2
theorem Second04Horner1 : horner Opening1Point Second04Tail1 = (word 1679807993 272409023 28210682 1622382837 1862844832 1172302753 914157586 11319764) := by
  rw [Second04Tail1]
  exact horner_step _ _ _ _ _ Second04Horner2 Second04HornerCell1
def Second04Tail0 : List WideExact := (word 334555726 1695027262 1332621407 43138673 1748817107 892690655 931610892 294446741) :: Second04Tail1
theorem Second04Horner0 : horner Opening1Point Second04Tail0 = (word 1418445092 1378656075 1464953795 983404781 2138705617 1599852646 1232394739 1172822871) := by
  rw [Second04Tail0]
  exact horner_step _ _ _ _ _ Second04Horner1 Second04HornerCell0
theorem Second04Spine : List.ofFn Second04Coefficients = Second04Tail0 := by rfl
theorem Second04Horner : horner Opening1Point (List.ofFn Second04Coefficients) = Second04Value := by
  rw [Second04Spine,Second04Horner0,Second04Value]
attribute [local irreducible] words
theorem Second04Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨4,by omega⟩)) = Second04Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨52038,by omega⟩ : Fin 65536) Second04Coefficients
    (Second04Fibre.trans Second04Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨52038,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second04Horner]
#print axioms Second04Selected
#print axioms Second04Packed
#print axioms Second04Decode
#print axioms Second04Fibre
#print axioms Second04X0
#print axioms Second04X1
#print axioms Second04X2
#print axioms Second04Evaluation
#print axioms Second04Horner
#print axioms Second04Actual
end AspisRefine.PinnedArithmetic
