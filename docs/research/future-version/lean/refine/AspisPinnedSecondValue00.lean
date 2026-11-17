import AspisPinnedSecondGeometry00
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup00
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
def Second00Leaf : Fin 4 → WideExact := ![(word 1635975811 751454920 129082825 713731185 1822519058 1467336998 1477542156 849467561),(word 820959204 1044467558 139057715 625589212 609591488 1795644663 671748890 836305572),(word 1850201118 1906479637 1915773086 206357297 1525475468 1128659723 2128961023 588264026),(word 2074154308 2103561805 1714891708 659077954 972175930 895366718 1013038974 1933119384)]
def Second00Coefficients : Fin 4 → WideExact := ![(word 2132193522 1451490980 2048443157 551188912 1232440486 248010202 785951849 514918224),(word 1044565757 1740441085 1117165497 961591748 1137326675 673044678 1731270107 1577324080),(word 451126800 2145260610 846150601 1717926198 765060727 133727780 2064578001 1444475744),(word 1630898990 1566411472 1198675944 131542676 696069883 1940017465 289073789 862015288)]
theorem Second00Selected : selectedPosition pinnedQueries 2 11053 = some 0 := by rfl
theorem Second00Packed : packed pinnedParsed pinnedQueries 2 11053 = some (slice proofBytes 10727 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 11053 0 Second00Selected
theorem Second00Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 10727 128) = some Second00Leaf := by
  rw [leaf2_0Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second00Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨11053,by omega⟩ : Fin 65536) t)) = Second00Leaf :=
  selected_final_fibre _ _ _ _ _ Second00Packed Second00Decode
theorem Second00X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨11053,by omega⟩ = (word 1708770637 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨44212,by omega⟩) = _
  rw [SecondGeometry00X0]
  rfl
theorem Second00X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨11053,by omega⟩ = (word 1996096390 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨44214,by omega⟩) = _
  rw [SecondGeometry00X1]
  rfl
theorem Second00X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨11053,by omega⟩ = (word 1330212365 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨22106,by omega⟩) = _
  rw [SecondGeometry00X2]
  rfl
theorem Second00Plus0 : (word 2132193522 1451490980 2048443157 551188912 1232440486 248010202 785951849 514918224) + (word 1330212365 0 0 0 0 0 0 0) * (word 451126800 2145260610 846150601 1717926198 765060727 133727780 2064578001 1444475744) = (word 154725684 897961239 134070270 1743402022 1216055273 557749007 1074645523 1916628390) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (600094449675075522) 154725684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2853652191020933630) 897961239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1125559994150824522) 134070270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2285206671288227182) 1743402022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1017693240263729841) 1216055273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (177886346748009902) 557749007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2746327186223134214) 1074645523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1921459496126292784) 1916628390 2147483647).mpr (by norm_num)
theorem Second00Product0 : (word 0 0 0 0 0 0 0 0) + (word 1330212365 0 0 0 0 0 0 0) * (word 451126800 2145260610 846150601 1717926198 765060727 133727780 2064578001 1444475744) = (word 170015809 1593953906 233110760 1192213110 2131098434 309738805 288693674 1401710166) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (600094447542882000) 170015809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2853652189569442650) 1593953906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1125559992102381365) 233110760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2285206670737038270) 1192213110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1017693239031289355) 2131098434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (177886346499999700) 309738805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2746327185437182365) 288693674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1921459495611374560) 1401710166 2147483647).mpr (by norm_num)
theorem Second00Minus0 : (word 2132193522 1451490980 2048443157 551188912 1232440486 248010202 785951849 514918224) - (word 170015809 1593953906 233110760 1192213110 2131098434 309738805 288693674 1401710166) = (word 1962177713 2005020721 1815332397 1506459449 1248825699 2085755044 497258175 1260691705) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-142462926) 2005020721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-641024198) 1506459449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-898657948) 1248825699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-61728603) 2085755044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-886791942) 1260691705 2147483647).mpr (by norm_num)
theorem Second00Plus1 : (word 1044565757 1740441085 1117165497 961591748 1137326675 673044678 1731270107 1577324080) + (word 1330212365 0 0 0 0 0 0 0) * (word 1630898990 1566411472 1198675944 131542676 696069883 1940017465 289073789 862015288) = (word 1310553175 1447542233 1519668582 240188798 496731938 1310980810 323089240 1221242009) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2169442003608577107) 1310553175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2083659910472692365) 1447542233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1594493563454013057) 1519668582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (174979695101980488) 240188798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (925920766408029970) 496731938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2580635220931999403) 1310980810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (384529530256471092) 323089240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1146663396493960200) 1221242009 2147483647).mpr (by norm_num)
theorem Second00Product1 : (word 0 0 0 0 0 0 0 0) + (word 1330212365 0 0 0 0 0 0 0) * (word 1630898990 1566411472 1198675944 131542676 696069883 1940017465 289073789 862015288) = (word 265987418 1854584795 402503085 1426080697 1506888910 637936132 739302780 1791401576) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2169442002564011350) 265987418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2083659908732251280) 1854584795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1594493562336847560) 402503085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (174979694140388740) 1426080697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (925920765270703295) 1506888910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2580635220258954725) 637936132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (384529528525200985) 739302780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1146663394916636120) 1791401576 2147483647).mpr (by norm_num)
theorem Second00Minus1 : (word 1044565757 1740441085 1117165497 961591748 1137326675 673044678 1731270107 1577324080) - (word 265987418 1854584795 402503085 1426080697 1506888910 637936132 739302780 1791401576) = (word 778578339 2033339937 714662412 1682994698 1777921412 35108546 991967327 1933406151) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-114143710) 2033339937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-464488949) 1682994698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-369562235) 1777921412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-214077496) 1933406151 2147483647).mpr (by norm_num)
theorem Second00Evaluation0 : (word 154725684 897961239 134070270 1743402022 1216055273 557749007 1074645523 1916628390) + (word 1708770637 0 0 0 0 0 0 0) * (word 1310553175 1447542233 1519668582 240188798 496731938 1310980810 323089240 1221242009) = (word 1635975811 751454920 129082825 713731185 1822519058 1467336998 1477542156 849467561) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2239434783821848159) 1635975811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2473517664465773660) 751454920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2596765051027097004) 129082825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (410427567102126348) 713731185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (848800951330559779) 1822519058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2240165514356224977) 1467336998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (552085407517291403) 1477542156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2086822487566718123) 849467561 2147483647).mpr (by norm_num)
theorem Second00EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1708770637 0 0 0 0 0 0 0) * (word 1310553175 1447542233 1519668582 240188798 496731938 1310980810 323089240 1221242009) = (word 1481250127 2000977328 2142496202 1117812810 606463785 909587991 402896633 1080322818) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2239434783667122475) 1481250127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2473517663567812421) 2000977328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2596765050893026734) 2142496202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (410427565358724326) 1117812810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (848800950114504506) 606463785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2240165513798475970) 909587991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (552085406442645880) 402896633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2086822485650089733) 1080322818 2147483647).mpr (by norm_num)
theorem Second00Evaluation1 : (word 154725684 897961239 134070270 1743402022 1216055273 557749007 1074645523 1916628390) - (word 1481250127 2000977328 2142496202 1117812810 606463785 909587991 402896633 1080322818) = (word 820959204 1044467558 139057715 625589212 609591488 1795644663 671748890 836305572) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1326524443) 820959204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1103016089) 1044467558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2008425932) 139057715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-351838984) 1795644663 2147483647).mpr (by norm_num)
theorem Second00Evaluation2 : (word 1962177713 2005020721 1815332397 1506459449 1248825699 2085755044 497258175 1260691705) + (word 1996096390 0 0 0 0 0 0 0) * (word 778578339 2033339937 714662412 1682994698 1777921412 35108546 991967327 1933406151) = (word 1850201118 1906479637 1915773086 206357297 1525475468 1128659723 2128961023 588264026) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1554117413772273923) 1850201118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4058742509893548151) 1906479637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1426535062477225077) 1915773086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3359419642573399669) 206357297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3548902513445728379) 1525475468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (70080044014503984) 1128659723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1980062400919907705) 2128961023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3859265039675586595) 588264026 2147483647).mpr (by norm_num)
theorem Second00EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1996096390 0 0 0 0 0 0 0) * (word 778578339 2033339937 714662412 1682994698 1777921412 35108546 991967327 1933406151) = (word 2035507052 2048942563 100440689 847381495 276649769 1190388326 1631702848 1475055968) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1554117411810096210) 2035507052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4058742507888527430) 2048942563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1426535060661892680) 100440689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3359419641066940220) 847381495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3548902512196902680) 276649769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (70080041928748940) 1190388326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1980062400422649530) 1631702848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3859265038414894890) 1475055968 2147483647).mpr (by norm_num)
theorem Second00Evaluation3 : (word 1962177713 2005020721 1815332397 1506459449 1248825699 2085755044 497258175 1260691705) - (word 2035507052 2048942563 100440689 847381495 276649769 1190388326 1631702848 1475055968) = (word 2074154308 2103561805 1714891708 659077954 972175930 895366718 1013038974 1933119384) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-73329339) 2074154308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-43921842) 2103561805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1134444673) 1013038974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-214364263) 1933119384 2147483647).mpr (by norm_num)
theorem Second00Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨11053,by omega⟩) (SecondFoldRestoration.x1 ⟨11053,by omega⟩)
    (SecondFoldRestoration.x2 ⟨11053,by omega⟩) Second00Coefficients = Second00Leaf := by
  rw [Second00X0,Second00X1,Second00X2]
  unfold Second00Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second00Plus0,Second00Plus1]
  have p0 : (word 1330212365 0 0 0 0 0 0 0) * (word 451126800 2145260610 846150601 1717926198 765060727 133727780 2064578001 1444475744) = (word 170015809 1593953906 233110760 1192213110 2131098434 309738805 288693674 1401710166) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second00Product0
  have p1 : (word 1330212365 0 0 0 0 0 0 0) * (word 1630898990 1566411472 1198675944 131542676 696069883 1940017465 289073789 862015288) = (word 265987418 1854584795 402503085 1426080697 1506888910 637936132 739302780 1791401576) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second00Product1
  rw [p0,p1,Second00Minus0,Second00Minus1]
  have ep1 : (word 1708770637 0 0 0 0 0 0 0) * (word 1310553175 1447542233 1519668582 240188798 496731938 1310980810 323089240 1221242009) = (word 1481250127 2000977328 2142496202 1117812810 606463785 909587991 402896633 1080322818) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second00EvalProduct1
  have ep3 : (word 1996096390 0 0 0 0 0 0 0) * (word 778578339 2033339937 714662412 1682994698 1777921412 35108546 991967327 1933406151) = (word 2035507052 2048942563 100440689 847381495 276649769 1190388326 1631702848 1475055968) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second00EvalProduct3
  rw [Second00Evaluation0,Second00Evaluation2,ep1,ep3,Second00Evaluation1,Second00Evaluation3]
  rfl
theorem Second00HornerCell3 : (word 1630898990 1566411472 1198675944 131542676 696069883 1940017465 289073789 862015288) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1630898990 1566411472 1198675944 131542676 696069883 1940017465 289073789 862015288) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second00HornerCell2 : (word 451126800 2145260610 846150601 1717926198 765060727 133727780 2064578001 1444475744) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1630898990 1566411472 1198675944 131542676 696069883 1940017465 289073789 862015288) = (word 1484559688 780402633 809684328 1077310806 1776864366 990750381 2141349269 1254489148) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10032114640970904699) 1484559688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14762286394701751616) 780402633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4604756672004386559) 809684328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8715924057327671252) 1077310806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1187907004494945616) 1776864366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15647870799388137342) 990750381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-587958549138368523) 2141349269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11527577428907106057) 1254489148 2147483647).mpr (by norm_num)
theorem Second00HornerCell1 : (word 1044565757 1740441085 1117165497 961591748 1137326675 673044678 1731270107 1577324080) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1484559688 780402633 809684328 1077310806 1776864366 990750381 2141349269 1254489148) = (word 1050195497 211550599 602474579 1005393572 1156834921 23311933 237980290 468512636) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6784770218512521395) 1050195497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24023107369663041475) 211550599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2371653442763709233) 602474579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21551733453768019928) 1005393572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3963717006138028634) 1156834921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17593337081039652992) 23311933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4336308955045426807) 237980290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11735497574360233406) 468512636 2147483647).mpr (by norm_num)
theorem Second00HornerCell0 : (word 2132193522 1451490980 2048443157 551188912 1232440486 248010202 785951849 514918224) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1050195497 211550599 602474579 1005393572 1156834921 23311933 237980290 468512636) = (word 45534200 388976976 996211071 609319471 1590644068 936657628 1433054058 1416526162) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-469763892424168573) 45534200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10399755848129223582) 388976976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28559903561222998) 996211071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6911426840724559358) 609319471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3211259119710196811) 1590644068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7714712495284547219) 936657628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1665921195191408234) 1433054058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6193713323243306602) 1416526162 2147483647).mpr (by norm_num)
def Second00Value : WideExact := (word 45534200 388976976 996211071 609319471 1590644068 936657628 1433054058 1416526162)
attribute [local irreducible] horner word
def Second00Tail4 : List WideExact := []
theorem Second00Horner4 : horner Opening1Point Second00Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second00Tail4,horner,word]; rfl
def Second00Tail3 : List WideExact := (word 1630898990 1566411472 1198675944 131542676 696069883 1940017465 289073789 862015288) :: Second00Tail4
theorem Second00Horner3 : horner Opening1Point Second00Tail3 = (word 1630898990 1566411472 1198675944 131542676 696069883 1940017465 289073789 862015288) := by
  rw [Second00Tail3]
  exact horner_step _ _ _ _ _ Second00Horner4 Second00HornerCell3
def Second00Tail2 : List WideExact := (word 451126800 2145260610 846150601 1717926198 765060727 133727780 2064578001 1444475744) :: Second00Tail3
theorem Second00Horner2 : horner Opening1Point Second00Tail2 = (word 1484559688 780402633 809684328 1077310806 1776864366 990750381 2141349269 1254489148) := by
  rw [Second00Tail2]
  exact horner_step _ _ _ _ _ Second00Horner3 Second00HornerCell2
def Second00Tail1 : List WideExact := (word 1044565757 1740441085 1117165497 961591748 1137326675 673044678 1731270107 1577324080) :: Second00Tail2
theorem Second00Horner1 : horner Opening1Point Second00Tail1 = (word 1050195497 211550599 602474579 1005393572 1156834921 23311933 237980290 468512636) := by
  rw [Second00Tail1]
  exact horner_step _ _ _ _ _ Second00Horner2 Second00HornerCell1
def Second00Tail0 : List WideExact := (word 2132193522 1451490980 2048443157 551188912 1232440486 248010202 785951849 514918224) :: Second00Tail1
theorem Second00Horner0 : horner Opening1Point Second00Tail0 = (word 45534200 388976976 996211071 609319471 1590644068 936657628 1433054058 1416526162) := by
  rw [Second00Tail0]
  exact horner_step _ _ _ _ _ Second00Horner1 Second00HornerCell0
theorem Second00Spine : List.ofFn Second00Coefficients = Second00Tail0 := by rfl
theorem Second00Horner : horner Opening1Point (List.ofFn Second00Coefficients) = Second00Value := by
  rw [Second00Spine,Second00Horner0,Second00Value]
attribute [local irreducible] words
theorem Second00Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨0,by omega⟩)) = Second00Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨11053,by omega⟩ : Fin 65536) Second00Coefficients
    (Second00Fibre.trans Second00Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨11053,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second00Horner]
#print axioms Second00Selected
#print axioms Second00Packed
#print axioms Second00Decode
#print axioms Second00Fibre
#print axioms Second00X0
#print axioms Second00X1
#print axioms Second00X2
#print axioms Second00Evaluation
#print axioms Second00Horner
#print axioms Second00Actual
end AspisRefine.PinnedArithmetic
