import AspisPinnedSecondGeometry06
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
def Second06Leaf : Fin 4 → WideExact := ![(word 1171302650 963217445 940681125 67124936 2079262504 1808316030 1640258479 1386900644),(word 1742193641 1715264163 1050258775 269108466 136251465 929393120 1575655727 1641436267),(word 1761388297 769045011 2000090456 1234619950 1708416170 175612760 470282160 1688936083),(word 2062991372 731873582 1873124577 489682820 1843765066 1711455047 1571057946 2008689772)]
def Second06Coefficients : Fin 4 → WideExact := ![(word 1684468990 1581720962 2002909645 515134043 1978794713 1693065151 1314313578 607748868),(word 943068123 732597379 1855705648 542840085 873609865 125940913 1036062695 1825355235),(word 408709633 1978150038 1182668202 982248688 906284499 345255411 44932324 2032258996),(word 1315178342 599840283 504843463 495095220 1864491183 2087879513 2077648256 736860792)]
theorem Second06Selected : selectedPosition pinnedQueries 2 47690 = some 6 := by rfl
theorem Second06Packed : packed pinnedParsed pinnedQueries 2 47690 = some (slice proofBytes 15719 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 47690 6 Second06Selected
theorem Second06Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 15719 128) = some Second06Leaf := by
  rw [leaf2_6Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second06Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨47690,by omega⟩ : Fin 65536) t)) = Second06Leaf :=
  selected_final_fibre _ _ _ _ _ Second06Packed Second06Decode
theorem Second06X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨47690,by omega⟩ = (word 1075550792 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨190760,by omega⟩) = _
  rw [SecondGeometry06X0]
  rfl
theorem Second06X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨47690,by omega⟩ = (word 818966560 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨190762,by omega⟩) = _
  rw [SecondGeometry06X1]
  rfl
theorem Second06X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨47690,by omega⟩ = (word 277653751 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨95380,by omega⟩) = _
  rw [SecondGeometry06X2]
  rfl
theorem Second06Plus0 : (word 1684468990 1581720962 2002909645 515134043 1978794713 1693065151 1314313578 607748868) + (word 277653751 0 0 0 0 0 0 0) * (word 408709633 1978150038 1182668202 982248688 906284499 345255411 44932324 2032258996) = (word 383006322 1339240804 995469950 168116701 34015161 1368854575 1607957103 440426632) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (113479764356752373) 383006322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (549240779673213500) 1339240804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (328372264476635347) 995469950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (272725033153162731) 168116701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (251633292599300462) 34015161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (95861461610261812) 1368854575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12475629614060902) 1607957103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (564264333850642864) 440426632 2147483647).mpr (by norm_num)
theorem Second06Product0 : (word 0 0 0 0 0 0 0 0) + (word 277653751 0 0 0 0 0 0 0) * (word 408709633 1978150038 1182668202 982248688 906284499 345255411 44932324 2032258996) = (word 846020979 1905003489 1140043952 1800466305 202704095 1823273071 293643525 1980161411) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (113479762672283383) 846020979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (549240778091492538) 1905003489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (328372262473725702) 1140043952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (272725032638028688) 1800466305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (251633290620505749) 202704095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (95861459917196661) 1823273071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12475628299747324) 293643525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (564264333242893996) 1980161411 2147483647).mpr (by norm_num)
theorem Second06Minus0 : (word 1684468990 1581720962 2002909645 515134043 1978794713 1693065151 1314313578 607748868) - (word 846020979 1905003489 1140043952 1800466305 202704095 1823273071 293643525 1980161411) = (word 838448011 1824201120 862865693 862151385 1776090618 2017275727 1020670053 775071104) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-323282527) 1824201120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1285332262) 862151385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-130207920) 2017275727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1372412543) 775071104 2147483647).mpr (by norm_num)
theorem Second06Plus1 : (word 943068123 732597379 1855705648 542840085 873609865 125940913 1036062695 1825355235) + (word 277653751 0 0 0 0 0 0 0) * (word 1315178342 599840283 504843463 495095220 1864491183 2087879513 2077648256 736860792) = (word 1971244308 43924848 842103039 143699255 122107705 888400257 2117853454 1774925477) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (365164200833328965) 1971244308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (166547905308448912) 43924848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (140171683025485361) 842103039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (137465045478010305) 143699255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (517682971539987298) 122107705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (579707578546444176) 888400257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (576866832573070951) 2117853454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (204592164688986027) 1774925477 2147483647).mpr (by norm_num)
theorem Second06Product1 : (word 0 0 0 0 0 0 0 0) + (word 277653751 0 0 0 0 0 0 0) * (word 1315178342 599840283 504843463 495095220 1864491183 2087879513 2077648256 736860792) = (word 1028176185 1458811116 1133881038 1748342817 1395981487 762459344 1081790759 2097053889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (365164199890260842) 1028176185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (166547904575851533) 1458811116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (140171681169779713) 1133881038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (137465044935170220) 1748342817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (517682970666377433) 1395981487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (579707578420503263) 762459344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (576866831537008256) 1081790759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (204592162863630792) 2097053889 2147483647).mpr (by norm_num)
theorem Second06Minus1 : (word 943068123 732597379 1855705648 542840085 873609865 125940913 1036062695 1825355235) - (word 1028176185 1458811116 1133881038 1748342817 1395981487 762459344 1081790759 2097053889) = (word 2062375585 1421269910 721824610 941980915 1625112025 1510965216 2101755583 1875784993) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-85108062) 2062375585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-726213737) 1421269910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1205502732) 941980915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-522371622) 1625112025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-636518431) 1510965216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-45728064) 2101755583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-271698654) 1875784993 2147483647).mpr (by norm_num)
theorem Second06Evaluation0 : (word 383006322 1339240804 995469950 168116701 34015161 1368854575 1607957103 440426632) + (word 1075550792 0 0 0 0 0 0 0) * (word 1971244308 43924848 842103039 143699255 122107705 888400257 2117853454 1774925477) = (word 1171302650 963217445 940681125 67124936 2079262504 1808316030 1640258479 1386900644) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2120173377077898258) 1171302650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47243406394120420) 963217445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (905724591537526838) 940681125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (154555847693176661) 67124936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (131333038856067521) 2079262504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (955519601398208119) 1808316030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2277858961397592671) 1640258479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1909022502968754416) 1386900644 2147483647).mpr (by norm_num)
theorem Second06EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1075550792 0 0 0 0 0 0 0) * (word 1971244308 43924848 842103039 143699255 122107705 888400257 2117853454 1774925477) = (word 788296328 1771460288 2092694822 2046491882 2045247343 439461455 32301376 946474012) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2120173376694891936) 788296328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47243405054879616) 1771460288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (905724590542056888) 2092694822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (154555847525059960) 2046491882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (131333038822052360) 2045247343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (955519600029353544) 439461455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2277858959789635568) 32301376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1909022502528327784) 946474012 2147483647).mpr (by norm_num)
theorem Second06Evaluation1 : (word 383006322 1339240804 995469950 168116701 34015161 1368854575 1607957103 440426632) - (word 788296328 1771460288 2092694822 2046491882 2045247343 439461455 32301376 946474012) = (word 1742193641 1715264163 1050258775 269108466 136251465 929393120 1575655727 1641436267) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-405290006) 1742193641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-432219484) 1715264163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1097224872) 1050258775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1878375181) 269108466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2011232182) 136251465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-506047380) 1641436267 2147483647).mpr (by norm_num)
theorem Second06Evaluation2 : (word 838448011 1824201120 862865693 862151385 1776090618 2017275727 1020670053 775071104) + (word 818966560 0 0 0 0 0 0 0) * (word 2062375585 1421269910 721824610 941980915 1625112025 1510965216 2101755583 1875784993) = (word 1761388297 769045011 2000090456 1234619950 1708416170 175612760 470282160 1688936083) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1689016639113885611) 1761388297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1163972530848410720) 769045011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (591150218637907293) 2000090456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (771450870405353785) 1234619950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1330912406504974618) 1708416170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1237429987244452687) 175612760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1721267540790974533) 470282160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1536205183791905184) 1688936083 2147483647).mpr (by norm_num)
theorem Second06EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 818966560 0 0 0 0 0 0 0) * (word 2062375585 1421269910 721824610 941980915 1625112025 1510965216 2101755583 1875784993) = (word 922940286 1092327538 1137224763 372468565 2079809199 305820680 1597095754 913864979) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1689016638275437600) 922940286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1163972529024209600) 1092327538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (591150217775041600) 1137224763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (771450869543202400) 372468565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1330912404728884000) 2079809199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1237429985227176960) 305820680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1721267539770304480) 1597095754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1536205183016834080) 913864979 2147483647).mpr (by norm_num)
theorem Second06Evaluation3 : (word 838448011 1824201120 862865693 862151385 1776090618 2017275727 1020670053 775071104) - (word 922940286 1092327538 1137224763 372468565 2079809199 305820680 1597095754 913864979) = (word 2062991372 731873582 1873124577 489682820 1843765066 1711455047 1571057946 2008689772) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-84492275) 2062991372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-274359070) 1873124577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-303718581) 1843765066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-576425701) 1571057946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-138793875) 2008689772 2147483647).mpr (by norm_num)
theorem Second06Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨47690,by omega⟩) (SecondFoldRestoration.x1 ⟨47690,by omega⟩)
    (SecondFoldRestoration.x2 ⟨47690,by omega⟩) Second06Coefficients = Second06Leaf := by
  rw [Second06X0,Second06X1,Second06X2]
  unfold Second06Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second06Plus0,Second06Plus1]
  have p0 : (word 277653751 0 0 0 0 0 0 0) * (word 408709633 1978150038 1182668202 982248688 906284499 345255411 44932324 2032258996) = (word 846020979 1905003489 1140043952 1800466305 202704095 1823273071 293643525 1980161411) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second06Product0
  have p1 : (word 277653751 0 0 0 0 0 0 0) * (word 1315178342 599840283 504843463 495095220 1864491183 2087879513 2077648256 736860792) = (word 1028176185 1458811116 1133881038 1748342817 1395981487 762459344 1081790759 2097053889) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second06Product1
  rw [p0,p1,Second06Minus0,Second06Minus1]
  have ep1 : (word 1075550792 0 0 0 0 0 0 0) * (word 1971244308 43924848 842103039 143699255 122107705 888400257 2117853454 1774925477) = (word 788296328 1771460288 2092694822 2046491882 2045247343 439461455 32301376 946474012) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second06EvalProduct1
  have ep3 : (word 818966560 0 0 0 0 0 0 0) * (word 2062375585 1421269910 721824610 941980915 1625112025 1510965216 2101755583 1875784993) = (word 922940286 1092327538 1137224763 372468565 2079809199 305820680 1597095754 913864979) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second06EvalProduct3
  rw [Second06Evaluation0,Second06Evaluation2,ep1,ep3,Second06Evaluation1,Second06Evaluation3]
  rfl
theorem Second06HornerCell3 : (word 1315178342 599840283 504843463 495095220 1864491183 2087879513 2077648256 736860792) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1315178342 599840283 504843463 495095220 1864491183 2087879513 2077648256 736860792) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second06HornerCell2 : (word 408709633 1978150038 1182668202 982248688 906284499 345255411 44932324 2032258996) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1315178342 599840283 504843463 495095220 1864491183 2087879513 2077648256 736860792) = (word 1585043815 1699757104 995858019 518799745 832827813 1441852344 945771290 395685959) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9979913546102118809) 1585043815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24248131037080250050) 1699757104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1309976544923908136) 995858019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19929276441627605714) 518799745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (252356389796763660) 832827813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16360016397689684797) 1441852344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3964660906760386284) 945771290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10082533287537736463) 395685959 2147483647).mpr (by norm_num)
theorem Second06HornerCell1 : (word 943068123 732597379 1855705648 542840085 873609865 125940913 1036062695 1825355235) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1585043815 1699757104 995858019 518799745 832827813 1441852344 945771290 395685959) = (word 1043843158 1874373071 415090532 300275231 648347165 1161896270 198813874 1458822642) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6461677455537028310) 1043843158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16909958110823591726) 1874373071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-875959229883754509) 415090532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12321991264599069330) 300275231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1923244043882039641) 648347165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15696342874873915374) 1161896270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (366305932364146198) 198813874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10742165815996198950) 1458822642 2147483647).mpr (by norm_num)
theorem Second06HornerCell0 : (word 1684468990 1581720962 2002909645 515134043 1978794713 1693065151 1314313578 607748868) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1043843158 1874373071 415090532 300275231 648347165 1161896270 198813874 1458822642) = (word 903852170 989730682 2035735498 188053152 1997041464 1843260913 216490113 507303059) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9850858846274568088) 903852170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11614249084803736436) 989730682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9418675461228948823) 2035735498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8143022286101925726) 188053152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5695882312162468660) 1997041464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9410957688053501344) 1843260913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2681870675868174631) 216490113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10471558265360084747) 507303059 2147483647).mpr (by norm_num)
def Second06Value : WideExact := (word 903852170 989730682 2035735498 188053152 1997041464 1843260913 216490113 507303059)
attribute [local irreducible] horner word
def Second06Tail4 : List WideExact := []
theorem Second06Horner4 : horner Opening1Point Second06Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second06Tail4,horner,word]; rfl
def Second06Tail3 : List WideExact := (word 1315178342 599840283 504843463 495095220 1864491183 2087879513 2077648256 736860792) :: Second06Tail4
theorem Second06Horner3 : horner Opening1Point Second06Tail3 = (word 1315178342 599840283 504843463 495095220 1864491183 2087879513 2077648256 736860792) := by
  rw [Second06Tail3]
  exact horner_step _ _ _ _ _ Second06Horner4 Second06HornerCell3
def Second06Tail2 : List WideExact := (word 408709633 1978150038 1182668202 982248688 906284499 345255411 44932324 2032258996) :: Second06Tail3
theorem Second06Horner2 : horner Opening1Point Second06Tail2 = (word 1585043815 1699757104 995858019 518799745 832827813 1441852344 945771290 395685959) := by
  rw [Second06Tail2]
  exact horner_step _ _ _ _ _ Second06Horner3 Second06HornerCell2
def Second06Tail1 : List WideExact := (word 943068123 732597379 1855705648 542840085 873609865 125940913 1036062695 1825355235) :: Second06Tail2
theorem Second06Horner1 : horner Opening1Point Second06Tail1 = (word 1043843158 1874373071 415090532 300275231 648347165 1161896270 198813874 1458822642) := by
  rw [Second06Tail1]
  exact horner_step _ _ _ _ _ Second06Horner2 Second06HornerCell1
def Second06Tail0 : List WideExact := (word 1684468990 1581720962 2002909645 515134043 1978794713 1693065151 1314313578 607748868) :: Second06Tail1
theorem Second06Horner0 : horner Opening1Point Second06Tail0 = (word 903852170 989730682 2035735498 188053152 1997041464 1843260913 216490113 507303059) := by
  rw [Second06Tail0]
  exact horner_step _ _ _ _ _ Second06Horner1 Second06HornerCell0
theorem Second06Spine : List.ofFn Second06Coefficients = Second06Tail0 := by rfl
theorem Second06Horner : horner Opening1Point (List.ofFn Second06Coefficients) = Second06Value := by
  rw [Second06Spine,Second06Horner0,Second06Value]
attribute [local irreducible] words
theorem Second06Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨6,by omega⟩)) = Second06Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨47690,by omega⟩ : Fin 65536) Second06Coefficients
    (Second06Fibre.trans Second06Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨47690,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second06Horner]
#print axioms Second06Selected
#print axioms Second06Packed
#print axioms Second06Decode
#print axioms Second06Fibre
#print axioms Second06X0
#print axioms Second06X1
#print axioms Second06X2
#print axioms Second06Evaluation
#print axioms Second06Horner
#print axioms Second06Actual
end AspisRefine.PinnedArithmetic
