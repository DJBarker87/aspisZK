import AspisPinnedSecondGeometry19
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup02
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
def Second19Leaf : Fin 4 → WideExact := ![(word 2075635701 1155622339 1078675943 1399162034 28912812 282514934 946660674 681382173),(word 1776291055 1299847961 727474034 534044055 829070322 1977684506 808153353 782904315),(word 1333171164 1472598624 360467867 1881660968 2133935856 1315308042 8351328 589835009),(word 2014714229 705862685 600730211 2100648002 552462143 287190262 660088894 414644311)]
def Second19Coefficients : Fin 4 → WideExact := ![(word 189340302 1695353814 154966102 942007853 1422966195 965674436 1142684474 617191452),(word 1640142150 2102521861 874607203 1772165995 559754848 194977304 268509405 22230683),(word 1239323123 811522876 136631167 1340696155 969909359 2115063882 1617334410 142818555),(word 1954695091 2032167704 1417875377 235839421 88534238 749586424 356552769 1244113871)]
theorem Second19Selected : selectedPosition pinnedQueries 2 41259 = some 19 := by rfl
theorem Second19Packed : packed pinnedParsed pinnedQueries 2 41259 = some (slice proofBytes 26535 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 41259 19 Second19Selected
theorem Second19Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 26535 128) = some Second19Leaf := by
  rw [leaf2_19Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second19Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨41259,by omega⟩ : Fin 65536) t)) = Second19Leaf :=
  selected_final_fibre _ _ _ _ _ Second19Packed Second19Decode
theorem Second19X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨41259,by omega⟩ = (word 1331964071 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨165036,by omega⟩) = _
  rw [SecondGeometry19X0]
  rfl
theorem Second19X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨41259,by omega⟩ = (word 953388268 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨165038,by omega⟩) = _
  rw [SecondGeometry19X1]
  rfl
theorem Second19X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨41259,by omega⟩ = (word 408230653 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨82518,by omega⟩) = _
  rw [SecondGeometry19X2]
  rfl
theorem Second19Plus0 : (word 189340302 1695353814 154966102 942007853 1422966195 965674436 1142684474 617191452) + (word 408230653 0 0 0 0 0 0 0) * (word 1239323123 811522876 136631167 1340696155 969909359 2115063882 1617334410 142818555) = (word 1925963378 1227735150 1976816812 2040344868 428991567 1130099720 1951148837 732143244) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (505929687969629621) 1925963378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (331288515289271842) 1227735150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (55777030679528153) 1976816812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (547313267772247068) 2040344868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (395946732398347622) 428991567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (863433910651249382) 1130099720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (660245483456354204) 1951148837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (58302912585357867) 732143244 2147483647).mpr (by norm_num)
theorem Second19Product0 : (word 0 0 0 0 0 0 0 0) + (word 408230653 0 0 0 0 0 0 0) * (word 1239323123 811522876 136631167 1340696155 969909359 2115063882 1617334410 142818555) = (word 1736623076 1679864983 1821850710 1098337015 1153509019 164425284 808464363 114951792) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (505929687780289319) 1736623076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (331288513593918028) 1679864983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (55777030524562051) 1821850710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (547313266830239215) 1098337015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (395946730975381427) 1153509019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (863433909685574946) 164425284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (660245482313669730) 808464363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (58302911968166415) 114951792 2147483647).mpr (by norm_num)
theorem Second19Minus0 : (word 189340302 1695353814 154966102 942007853 1422966195 965674436 1142684474 617191452) - (word 1736623076 1679864983 1821850710 1098337015 1153509019 164425284 808464363 114951792) = (word 600200873 15488831 480599039 1991154485 269457176 801249152 334220111 502239660) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1547282774) 600200873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1666884608) 480599039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-156329162) 1991154485 2147483647).mpr (by norm_num)
theorem Second19Plus1 : (word 1640142150 2102521861 874607203 1772165995 559754848 194977304 268509405 22230683) + (word 408230653 0 0 0 0 0 0 0) * (word 1954695091 2032167704 1417875377 235839421 88534238 749586424 356552769 1244113871) = (word 1851818931 1664799715 1729475099 247153109 54173798 126040193 555059073 1406060127) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (797966455054966573) 1851818931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (829593150911952573) 1664799715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (578820191899938384) 1729475099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (96276882610137908) 247153109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (36142390351352262) 54173798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (306004155544432176) 126040193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (145555769986337562) 555059073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (507885417986918446) 1406060127 2147483647).mpr (by norm_num)
theorem Second19Product1 : (word 0 0 0 0 0 0 0 0) + (word 408230653 0 0 0 0 0 0 0) * (word 1954695091 2032167704 1417875377 235839421 88534238 749586424 356552769 1244113871) = (word 211676781 1709761501 854867896 622470761 1641902597 2078546536 286549668 1383829444) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (797966453414824423) 211676781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (829593148809430712) 1709761501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (578820191025331181) 854867896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (96276880837971913) 622470761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (36142389791597414) 1641902597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (306004155349454872) 2078546536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (145555769717828157) 286549668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (507885417964687763) 1383829444 2147483647).mpr (by norm_num)
theorem Second19Minus1 : (word 1640142150 2102521861 874607203 1772165995 559754848 194977304 268509405 22230683) - (word 211676781 1709761501 854867896 622470761 1641902597 2078546536 286549668 1383829444) = (word 1428465369 392760360 19739307 1149695234 1065335898 263914415 2129443384 785884886) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1082147749) 1065335898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1883569232) 263914415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-18040263) 2129443384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1361598761) 785884886 2147483647).mpr (by norm_num)
theorem Second19Evaluation0 : (word 1925963378 1227735150 1976816812 2040344868 428991567 1130099720 1951148837 732143244) + (word 1331964071 0 0 0 0 0 0 0) * (word 1851818931 1664799715 1729475099 247153109 54173798 126040193 555059073 1406060127) = (word 2075635701 1155622339 1078675943 1399162034 28912812 282514934 946660674 681382173) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2466556284015591479) 2075635701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2217453407018774915) 1155622339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2303598695533984841) 1078675943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (329199063264291607) 1399162034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (72157552954603225) 28912812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (167881009708005423) 282514934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (739318744469715020) 946660674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1872821571561840261) 681382173 2147483647).mpr (by norm_num)
theorem Second19EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1331964071 0 0 0 0 0 0 0) * (word 1851818931 1664799715 1729475099 247153109 54173798 126040193 555059073 1406060127) = (word 149672323 2075370836 1249342778 1506300813 1747404892 1299898861 1142995484 2096722576) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2466556282089628101) 149672323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2217453405791039765) 2075370836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2303598693557168029) 1249342778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (329199061223946739) 1506300813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (72157552525611658) 1747404892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (167881008577905703) 1299898861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (739318742518566183) 1142995484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1872821570829697017) 2096722576 2147483647).mpr (by norm_num)
theorem Second19Evaluation1 : (word 1925963378 1227735150 1976816812 2040344868 428991567 1130099720 1951148837 732143244) - (word 149672323 2075370836 1249342778 1506300813 1747404892 1299898861 1142995484 2096722576) = (word 1776291055 1299847961 727474034 534044055 829070322 1977684506 808153353 782904315) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-847635686) 1299847961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1318413325) 829070322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-169799141) 1977684506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1364579332) 782904315 2147483647).mpr (by norm_num)
theorem Second19Evaluation2 : (word 600200873 15488831 480599039 1991154485 269457176 801249152 334220111 502239660) + (word 953388268 0 0 0 0 0 0 0) * (word 1428465369 392760360 19739307 1149695234 1065335898 263914415 2129443384 785884886) = (word 1333171164 1472598624 360467867 1881660968 2133935856 1315308042 8351328 589835009) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1361882124649091765) 1333171164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (374453119374945311) 1472598624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18819224192849315) 360467867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1096105949862269197) 1881660968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1015678746901901840) 2133935856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (251612907818332372) 1315308042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2030186340010039023) 8351328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (749253430813157108) 589835009 2147483647).mpr (by norm_num)
theorem Second19EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 953388268 0 0 0 0 0 0 0) * (word 1428465369 392760360 19739307 1149695234 1065335898 263914415 2129443384 785884886) = (word 732970291 1457109793 2027352475 2037990130 1864478680 514058890 1821614864 87595349) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1361882124048890892) 732970291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (374453119359456480) 1457109793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18819223712250276) 2027352475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1096105947871114712) 2037990130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1015678746632444664) 1864478680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (251612907017083220) 514058890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2030186339675818912) 1821614864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (749253430310917448) 87595349 2147483647).mpr (by norm_num)
theorem Second19Evaluation3 : (word 600200873 15488831 480599039 1991154485 269457176 801249152 334220111 502239660) - (word 732970291 1457109793 2027352475 2037990130 1864478680 514058890 1821614864 87595349) = (word 2014714229 705862685 600730211 2100648002 552462143 287190262 660088894 414644311) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-132769418) 2014714229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1441620962) 705862685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1546753436) 600730211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-46835645) 2100648002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1595021504) 552462143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1487394753) 660088894 2147483647).mpr (by norm_num)
theorem Second19Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨41259,by omega⟩) (SecondFoldRestoration.x1 ⟨41259,by omega⟩)
    (SecondFoldRestoration.x2 ⟨41259,by omega⟩) Second19Coefficients = Second19Leaf := by
  rw [Second19X0,Second19X1,Second19X2]
  unfold Second19Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second19Plus0,Second19Plus1]
  have p0 : (word 408230653 0 0 0 0 0 0 0) * (word 1239323123 811522876 136631167 1340696155 969909359 2115063882 1617334410 142818555) = (word 1736623076 1679864983 1821850710 1098337015 1153509019 164425284 808464363 114951792) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second19Product0
  have p1 : (word 408230653 0 0 0 0 0 0 0) * (word 1954695091 2032167704 1417875377 235839421 88534238 749586424 356552769 1244113871) = (word 211676781 1709761501 854867896 622470761 1641902597 2078546536 286549668 1383829444) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second19Product1
  rw [p0,p1,Second19Minus0,Second19Minus1]
  have ep1 : (word 1331964071 0 0 0 0 0 0 0) * (word 1851818931 1664799715 1729475099 247153109 54173798 126040193 555059073 1406060127) = (word 149672323 2075370836 1249342778 1506300813 1747404892 1299898861 1142995484 2096722576) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second19EvalProduct1
  have ep3 : (word 953388268 0 0 0 0 0 0 0) * (word 1428465369 392760360 19739307 1149695234 1065335898 263914415 2129443384 785884886) = (word 732970291 1457109793 2027352475 2037990130 1864478680 514058890 1821614864 87595349) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second19EvalProduct3
  rw [Second19Evaluation0,Second19Evaluation2,ep1,ep3,Second19Evaluation1,Second19Evaluation3]
  rfl
theorem Second19HornerCell3 : (word 1954695091 2032167704 1417875377 235839421 88534238 749586424 356552769 1244113871) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1954695091 2032167704 1417875377 235839421 88534238 749586424 356552769 1244113871) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second19HornerCell2 : (word 1239323123 811522876 136631167 1340696155 969909359 2115063882 1617334410 142818555) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1954695091 2032167704 1417875377 235839421 88534238 749586424 356552769 1244113871) = (word 857261343 1494022516 733822804 1589655332 2078304044 294754885 1328065766 1003087105) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5117111674169456374) 857261343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11543396431493084584) 1494022516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5377240903939467377) 733822804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8795997512513938654) 1589655332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3681865422282317474) 2078304044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15759986848273017134) 294754885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-188234037764937569) 1328065766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12642465670192416232) 1003087105 2147483647).mpr (by norm_num)
theorem Second19HornerCell1 : (word 1640142150 2102521861 874607203 1772165995 559754848 194977304 268509405 22230683) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 857261343 1494022516 733822804 1589655332 2078304044 294754885 1328065766 1003087105) = (word 1061138181 559517795 1982019457 1717763317 1761008939 1330407253 703990153 381637384) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4523505197744578804) 1061138181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23083640414693388047) 559517795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2371955414092154554) 1982019457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17290865286659440694) 1717763317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7422648886176779047) 1761008939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14045640878563008358) 1330407253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (474875028807604452) 703990153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11089715689335957426) 381637384 2147483647).mpr (by norm_num)
theorem Second19HornerCell0 : (word 189340302 1695353814 154966102 942007853 1422966195 965674436 1142684474 617191452) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1061138181 559517795 1982019457 1717763317 1761008939 1330407253 703990153 381637384) = (word 1329382784 222218512 2033785243 138281411 1384124671 1920172728 411200272 753739830) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7924485524655464267) 1329382784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22084862194091321020) 222218512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2056449049131034260) 2033785243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13334027114583034809) 138281411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4464171755410822625) 1384124671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20807637111948467017) 1920172728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1230903977950335429) 411200272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10765312566564553400) 753739830 2147483647).mpr (by norm_num)
def Second19Value : WideExact := (word 1329382784 222218512 2033785243 138281411 1384124671 1920172728 411200272 753739830)
attribute [local irreducible] horner word
def Second19Tail4 : List WideExact := []
theorem Second19Horner4 : horner Opening1Point Second19Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second19Tail4,horner,word]; rfl
def Second19Tail3 : List WideExact := (word 1954695091 2032167704 1417875377 235839421 88534238 749586424 356552769 1244113871) :: Second19Tail4
theorem Second19Horner3 : horner Opening1Point Second19Tail3 = (word 1954695091 2032167704 1417875377 235839421 88534238 749586424 356552769 1244113871) := by
  rw [Second19Tail3]
  exact horner_step _ _ _ _ _ Second19Horner4 Second19HornerCell3
def Second19Tail2 : List WideExact := (word 1239323123 811522876 136631167 1340696155 969909359 2115063882 1617334410 142818555) :: Second19Tail3
theorem Second19Horner2 : horner Opening1Point Second19Tail2 = (word 857261343 1494022516 733822804 1589655332 2078304044 294754885 1328065766 1003087105) := by
  rw [Second19Tail2]
  exact horner_step _ _ _ _ _ Second19Horner3 Second19HornerCell2
def Second19Tail1 : List WideExact := (word 1640142150 2102521861 874607203 1772165995 559754848 194977304 268509405 22230683) :: Second19Tail2
theorem Second19Horner1 : horner Opening1Point Second19Tail1 = (word 1061138181 559517795 1982019457 1717763317 1761008939 1330407253 703990153 381637384) := by
  rw [Second19Tail1]
  exact horner_step _ _ _ _ _ Second19Horner2 Second19HornerCell1
def Second19Tail0 : List WideExact := (word 189340302 1695353814 154966102 942007853 1422966195 965674436 1142684474 617191452) :: Second19Tail1
theorem Second19Horner0 : horner Opening1Point Second19Tail0 = (word 1329382784 222218512 2033785243 138281411 1384124671 1920172728 411200272 753739830) := by
  rw [Second19Tail0]
  exact horner_step _ _ _ _ _ Second19Horner1 Second19HornerCell0
theorem Second19Spine : List.ofFn Second19Coefficients = Second19Tail0 := by rfl
theorem Second19Horner : horner Opening1Point (List.ofFn Second19Coefficients) = Second19Value := by
  rw [Second19Spine,Second19Horner0,Second19Value]
attribute [local irreducible] words
theorem Second19Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨19,by omega⟩)) = Second19Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨41259,by omega⟩ : Fin 65536) Second19Coefficients
    (Second19Fibre.trans Second19Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨41259,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second19Horner]
#print axioms Second19Selected
#print axioms Second19Packed
#print axioms Second19Decode
#print axioms Second19Fibre
#print axioms Second19X0
#print axioms Second19X1
#print axioms Second19X2
#print axioms Second19Evaluation
#print axioms Second19Horner
#print axioms Second19Actual
end AspisRefine.PinnedArithmetic
