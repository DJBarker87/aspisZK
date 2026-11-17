import AspisPinnedSecondGeometry07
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
def Second07Leaf : Fin 4 → WideExact := ![(word 58743188 141392117 1987841140 31674686 1346730946 63254628 2006972515 402612891),(word 2059661246 112331554 61226723 1234070352 1811177304 1521466282 1348716955 1419959543),(word 1509335734 1788906973 1106887093 652845884 433636090 1424180793 1887392348 1745265648),(word 231980179 1599618572 1710407967 958835855 1915410503 37352825 1433390616 1941141231)]
def Second07Coefficients : Fin 4 → WideExact := ![(word 428059175 910562304 679719819 1256227606 839867799 761563632 595376285 1914115740),(word 1405132992 160569891 1578914667 1971585839 1138130696 1100113704 1211470362 880718214),(word 1933627893 1825925225 1544481717 508307176 731362170 2122285295 2139994199 353391246),(word 785158744 642605066 1648238410 1886832046 854019264 1660110328 896145841 966056330)]
theorem Second07Selected : selectedPosition pinnedQueries 2 50701 = some 7 := by rfl
theorem Second07Packed : packed pinnedParsed pinnedQueries 2 50701 = some (slice proofBytes 16551 128) := by
  rw [packed,Second07Selected]
  change some (slice (slice proofBytes 15879 832) 672 128) = _
  rw [slice_slice proofBytes 15879 832 672 128 (by omega)]
theorem Second07Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 16551 128) = some Second07Leaf := by
  rw [leaf2_7Payload]
  apply FoldedLeafCodec.decodeFolded_eq_some_iff.mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second07Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨50701,by omega⟩ : Fin 65536) t)) = Second07Leaf :=
  selected_final_fibre _ _ _ _ _ Second07Packed Second07Decode
theorem Second07X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨50701,by omega⟩ = (word 871577120 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨202804,by omega⟩) = _
  rw [SecondGeometry07X0]
  rfl
theorem Second07X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨50701,by omega⟩ = (word 144074660 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨202806,by omega⟩) = _
  rw [SecondGeometry07X1]
  rfl
theorem Second07X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨50701,by omega⟩ = (word 1116619393 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨101402,by omega⟩) = _
  rw [SecondGeometry07X2]
  rfl
theorem Second07NegX0 : (word 0 0 0 0 0 0 0 0) - (word 871577120 0 0 0 0 0 0 0) = (word 1275906527 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-871577120) 1275906527 2147483647).mpr (by norm_num)
theorem Second07Negative0 : -(word 871577120 0 0 0 0 0 0 0) = (word 1275906527 0 0 0 0 0 0 0) := by
  simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_sub] using Second07NegX0
theorem Second07NegX1 : (word 0 0 0 0 0 0 0 0) - (word 144074660 0 0 0 0 0 0 0) = (word 2003408987 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-144074660) 2003408987 2147483647).mpr (by norm_num)
theorem Second07Negative1 : -(word 144074660 0 0 0 0 0 0 0) = (word 2003408987 0 0 0 0 0 0 0) := by
  simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_sub] using Second07NegX1
theorem Second07Plus0 : (word 428059175 910562304 679719819 1256227606 839867799 761563632 595376285 1914115740) + (word 1116619393 0 0 0 0 0 0 0) * (word 1933627893 1825925225 1544481717 508307176 731362170 2122285295 2139994199 353391246) = (word 1059202217 1200603659 2098275755 632872519 1578954125 792360455 1677844735 911286217) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2159126404597588124) 1059202217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2038863517313450729) 1200603659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1724598238015857600) 2098275755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (567585651578891774) 632872519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (816653183168430609) 1578954125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2369784918637289567) 792360455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2389559024106277492) 1677844735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (394603520514149418) 911286217 2147483647).mpr (by norm_num)
theorem Second07Product0 : (word 0 0 0 0 0 0 0 0) + (word 1116619393 0 0 0 0 0 0 0) * (word 1933627893 1825925225 1544481717 508307176 731362170 2122285295 2139994199 353391246) = (word 631143042 290041355 1418555936 1524128560 739086326 30796823 1082468450 1144654124) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2159126404169528949) 631143042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2038863516402888425) 290041355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1724598237336137781) 1418555936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (567585650322664168) 1524128560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (816653182328562810) 739086326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2369784917875725935) 30796823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2389559023510901207) 1082468450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (394603518600033678) 1144654124 2147483647).mpr (by norm_num)
theorem Second07Minus0 : (word 428059175 910562304 679719819 1256227606 839867799 761563632 595376285 1914115740) - (word 631143042 290041355 1418555936 1524128560 739086326 30796823 1082468450 1144654124) = (word 1944399780 620520949 1408647530 1879582693 100781473 730766809 1660391482 769461616) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-203083867) 1944399780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-738836117) 1408647530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-267900954) 1879582693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-487092165) 1660391482 2147483647).mpr (by norm_num)
theorem Second07Plus1 : (word 1405132992 160569891 1578914667 1971585839 1138130696 1100113704 1211470362 880718214) + (word 1116619393 0 0 0 0 0 0 0) * (word 785158744 642605066 1648238410 1886832046 854019264 1660110328 896145841 966056330) = (word 464948689 919112303 94135246 2102573053 958759527 1228276351 188758272 1964155719) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (876723481539055384) 464948689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (717545278896214829) 919112303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1840454974472399797) 94135246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2106873255869053917) 2102573053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (953614473316117448) 958759527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1853711387864504608) 1228276351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1000653826228364875) 188758272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1078717233689125904) 1964155719 2147483647).mpr (by norm_num)
theorem Second07Product1 : (word 0 0 0 0 0 0 0 0) + (word 1116619393 0 0 0 0 0 0 0) * (word 785158744 642605066 1648238410 1886832046 854019264 1660110328 896145841 966056330) = (word 1207299344 758542412 662704226 130987214 1968112478 128162647 1124771557 1083437505) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (876723480133922392) 1207299344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (717545278735644938) 758542412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1840454972893485130) 662704226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2106873253897468078) 130987214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (953614472177986752) 1968112478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1853711386764390904) 128162647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1000653825016894513) 1124771557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1078717232808407690) 1083437505 2147483647).mpr (by norm_num)
theorem Second07Minus1 : (word 1405132992 160569891 1578914667 1971585839 1138130696 1100113704 1211470362 880718214) - (word 1207299344 758542412 662704226 130987214 1968112478 128162647 1124771557 1083437505) = (word 197833648 1549511126 916210441 1840598625 1317501865 971951057 86698805 1944764356) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-597972521) 1549511126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-829981782) 1317501865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-202719291) 1944764356 2147483647).mpr (by norm_num)
theorem Second07Evaluation0 : (word 1059202217 1200603659 2098275755 632872519 1578954125 792360455 1677844735 911286217) + (word 871577120 0 0 0 0 0 0 0) * (word 464948689 919112303 94135246 2102573053 958759527 1228276351 188758272 1964155719) = (word 58743188 141392117 1987841140 31674686 1346730946 63254628 2006972515 402612891) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (405238640365597897) 58743188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (801077255205911019) 141392117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82046128697447275) 1987841140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1832554566756219879) 31674686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (835632868894176365) 1346730946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1070537565361049575) 63254628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (164517392763781375) 2006972515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1711913185708835497) 402612891 2147483647).mpr (by norm_num)
theorem Second07Evaluation1 : (word 1059202217 1200603659 2098275755 632872519 1578954125 792360455 1677844735 911286217) + (word 1275906527 0 0 0 0 0 0 0) * (word 464948689 919112303 94135246 2102573053 958759527 1228276351 188758272 1964155719) = (word 2059661246 112331554 61226723 1234070352 1811177304 1521466282 1348716955 1419959543) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (593231068074395320) 2059661246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1172701387644305340) 112331554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (120107776890426397) 61226723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2682686682449889450) 1234070352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1223287539901686854) 1811177304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1567165813993003432) 1521466282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (240837912947886079) 1348716955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2506079102827764130) 1419959543 2147483647).mpr (by norm_num)
theorem Second07Evaluation2 : (word 1944399780 620520949 1408647530 1879582693 100781473 730766809 1660391482 769461616) + (word 144074660 0 0 0 0 0 0 0) * (word 197833648 1549511126 916210441 1840598625 1317501865 971951057 86698805 1944764356) = (word 1509335734 1788906973 1106887093 652845884 433636090 1424180793 1887392348 1745265648) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (28502817516559460) 1509335734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (223245289265188109) 1788906973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (132002709184172590) 1106887093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (265183622972925193) 652845884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (189818633350022373) 433636090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (140033518804682429) 1424180793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12491102513172782) 1887392348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (280191264140280576) 1745265648 2147483647).mpr (by norm_num)
theorem Second07Evaluation3 : (word 1944399780 620520949 1408647530 1879582693 100781473 730766809 1660391482 769461616) + (word 2003408987 0 0 0 0 0 0 0) * (word 197833648 1549511126 916210441 1840598625 1317501865 971951057 86698805 1944764356) = (word 231980179 1599618572 1710407967 958835855 1915410503 37352825 1433390616 1941141231) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (396341710278594356) 231980179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3104304515905410311) 1599618572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1835544232891280797) 1710407967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3687471828664425568) 958835855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2639495076831042228) 1915410503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1947215483248716068) 37352825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (173693166759552017) 1433390616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3896158389177128988) 1941141231 2147483647).mpr (by norm_num)
theorem Second07Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨50701,by omega⟩) (SecondFoldRestoration.x1 ⟨50701,by omega⟩)
    (SecondFoldRestoration.x2 ⟨50701,by omega⟩) Second07Coefficients = Second07Leaf := by
  rw [Second07X0,Second07X1,Second07X2]
  unfold Second07Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second07Plus0,Second07Plus1,Second07Negative0,Second07Negative1]
  have p0 : (word 1116619393 0 0 0 0 0 0 0) * (word 1933627893 1825925225 1544481717 508307176 731362170 2122285295 2139994199 353391246) = (word 631143042 290041355 1418555936 1524128560 739086326 30796823 1082468450 1144654124) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second07Product0
  have p1 : (word 1116619393 0 0 0 0 0 0 0) * (word 785158744 642605066 1648238410 1886832046 854019264 1660110328 896145841 966056330) = (word 1207299344 758542412 662704226 130987214 1968112478 128162647 1124771557 1083437505) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second07Product1
  rw [p0,p1,Second07Minus0,Second07Minus1,Second07Evaluation0,Second07Evaluation1,Second07Evaluation2,Second07Evaluation3]
  rfl
theorem Second07HornerCell3 : (word 785158744 642605066 1648238410 1886832046 854019264 1660110328 896145841 966056330) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 785158744 642605066 1648238410 1886832046 854019264 1660110328 896145841 966056330) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second07HornerCell2 : (word 1933627893 1825925225 1544481717 508307176 731362170 2122285295 2139994199 353391246) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 785158744 642605066 1648238410 1886832046 854019264 1660110328 896145841 966056330) = (word 1853505609 1538802586 461932754 1218865492 58589285 596194677 860578627 1326130240) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14297415775163547624) 1853505609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17482703750173437625) 1538802586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3149170255445574618) 461932754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14336715051098565775) 1218865492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9564016641038979756) 58589285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20041069999371638650) 596194677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-682703435128223340) 860578627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10586518314252855196) 1326130240 2147483647).mpr (by norm_num)
theorem Second07HornerCell1 : (word 1405132992 160569891 1578914667 1971585839 1138130696 1100113704 1211470362 880718214) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1853505609 1538802586 461932754 1218865492 58589285 596194677 860578627 1326130240) = (word 714684222 590135561 1126078471 1765340819 415650131 1473449961 2142938025 623863259) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7629661320041908136) 714684222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9884515568694004723) 590135561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6649066124725252900) 1126078471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12805604418012294099) 1765340819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10061975193845435497) 415650131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12285217242552424427) 1473449961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-395964775131503771) 2142938025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11239602332230039630) 623863259 2147483647).mpr (by norm_num)
theorem Second07HornerCell0 : (word 428059175 910562304 679719819 1256227606 839867799 761563632 595376285 1914115740) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 714684222 590135561 1126078471 1765340819 415650131 1473449961 2142938025 623863259) = (word 339883781 263221736 1029043887 395866124 970200055 2008268271 676483113 927944998) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12414805225861892561) 339883781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17424482928902016021) 263221736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-476260521246589049) 1029043887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19722014694424385609) 395866124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8864455584211152192) 970200055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19445273267336430566) 2008268271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1415230056632582063) 676483113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8664331750401608064) 927944998 2147483647).mpr (by norm_num)
def Second07Value : WideExact := (word 339883781 263221736 1029043887 395866124 970200055 2008268271 676483113 927944998)
theorem Second07Horner : horner Opening1Point (List.ofFn Second07Coefficients) = Second07Value := by
  have spine : List.ofFn Second07Coefficients = [(word 428059175 910562304 679719819 1256227606 839867799 761563632 595376285 1914115740),(word 1405132992 160569891 1578914667 1971585839 1138130696 1100113704 1211470362 880718214),(word 1933627893 1825925225 1544481717 508307176 731362170 2122285295 2139994199 353391246),(word 785158744 642605066 1648238410 1886832046 854019264 1660110328 896145841 966056330)] := by rfl
  rw [spine]
  rw [horner,horner,horner,horner,horner]
  change (word 428059175 910562304 679719819 1256227606 839867799 761563632 595376285 1914115740)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 1405132992 160569891 1578914667 1971585839 1138130696 1100113704 1211470362 880718214)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 1933627893 1825925225 1544481717 508307176 731362170 2122285295 2139994199 353391246)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*((word 785158744 642605066 1648238410 1886832046 854019264 1660110328 896145841 966056330)+(word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045)*(word 0 0 0 0 0 0 0 0)))) = _
  rw [Second07HornerCell3]
  rw [Second07HornerCell2]
  rw [Second07HornerCell1]
  rw [Second07HornerCell0]
theorem Second07Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨7,by omega⟩)) = Second07Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨50701,by omega⟩ : Fin 65536) Second07Coefficients
    (Second07Fibre.trans Second07Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨50701,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second07Horner]
#print axioms Second07Selected
#print axioms Second07Packed
#print axioms Second07Decode
#print axioms Second07Fibre
#print axioms Second07X0
#print axioms Second07X1
#print axioms Second07X2
#print axioms Second07Evaluation
#print axioms Second07Horner
#print axioms Second07Actual
end AspisRefine.PinnedArithmetic
