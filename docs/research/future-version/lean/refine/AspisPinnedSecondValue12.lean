import AspisPinnedSecondGeometry12
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup04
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
def Second12Leaf : Fin 4 → WideExact := ![(word 632966376 1954980360 423743589 1293050522 143539524 1518802563 875377366 1149202397),(word 248278474 1198682795 1159743965 1694017277 1224426615 2034463617 1119723792 680818987),(word 300302397 181009672 102387746 460497156 836071586 1715970843 152196141 795749577),(word 1509009753 1019170072 265129103 1836435529 421686664 917762589 810258029 228984624)]
def Second12Coefficients : Fin 4 → WideExact := ![(word 672639250 551589813 2098363836 1321000121 1193302009 1546749903 739388832 1250559808),(word 2137373428 244009355 1158957686 1948285089 331780073 1687939326 2145874003 508325964),(word 1416857220 1578304194 449840094 353592391 568071132 1707297271 2141757450 331701261),(word 1636830664 409539392 1416396621 941321393 1223551891 2031609994 1697861493 1575215611)]
theorem Second12Selected : selectedPosition pinnedQueries 2 54992 = some 12 := by rfl
theorem Second12Packed : packed pinnedParsed pinnedQueries 2 54992 = some (slice proofBytes 20711 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 54992 12 Second12Selected
theorem Second12Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 20711 128) = some Second12Leaf := by
  rw [leaf2_12Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second12Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨54992,by omega⟩ : Fin 65536) t)) = Second12Leaf :=
  selected_final_fibre _ _ _ _ _ Second12Packed Second12Decode
theorem Second12X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨54992,by omega⟩ = (word 138097352 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨219968,by omega⟩) = _
  rw [SecondGeometry12X0]
  rfl
theorem Second12X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨54992,by omega⟩ = (word 372224366 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨219970,by omega⟩) = _
  rw [SecondGeometry12X1]
  rfl
theorem Second12X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨54992,by omega⟩ = (word 1704229874 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨109984,by omega⟩) = _
  rw [SecondGeometry12X2]
  rfl
theorem Second12Plus0 : (word 672639250 551589813 2098363836 1321000121 1193302009 1546749903 739388832 1250559808) + (word 1704229874 0 0 0 0 0 0 0) * (word 1416857220 1578304194 449840094 353592391 568071132 1707297271 2141757450 331701261) = (word 440622425 503089754 791743777 419792076 1757724893 1776633090 997550579 915010692) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2414650402189229530) 440622425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2689793158225881369) 503089754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (766630928816131992) 791743777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (602602717282288855) 419792076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (968123794904699377) 1757724893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2909627014583623757) 1776633090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3650047029891450132) 997550579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (565295199490230922) 915010692 2147483647).mpr (by norm_num)
theorem Second12Product0 : (word 0 0 0 0 0 0 0 0) + (word 1704229874 0 0 0 0 0 0 0) * (word 1416857220 1578304194 449840094 353592391 568071132 1707297271 2141757450 331701261) = (word 1915466822 2098983588 840863588 1246275602 564422884 229883187 258161747 1811934531) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2414650401516590280) 1915466822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2689793157674291556) 2098983588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (766630926717768156) 840863588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (602602715961288734) 1246275602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (968123793711397368) 564422884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2909627013036873854) 229883187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3650047029152061300) 258161747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (565295198239671114) 1811934531 2147483647).mpr (by norm_num)
theorem Second12Minus0 : (word 672639250 551589813 2098363836 1321000121 1193302009 1546749903 739388832 1250559808) - (word 1915466822 2098983588 840863588 1246275602 564422884 229883187 258161747 1811934531) = (word 904656075 600089872 1257500248 74724519 628879125 1316866716 481227085 1586108924) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1242827572) 904656075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1547393775) 600089872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-561374723) 1586108924 2147483647).mpr (by norm_num)
theorem Second12Plus1 : (word 2137373428 244009355 1158957686 1948285089 331780073 1687939326 2145874003 508325964) + (word 1704229874 0 0 0 0 0 0 0) * (word 1636830664 409539392 1416396621 941321393 1223551891 2031609994 1697861493 1575215611) = (word 490648046 310277725 1901210598 52493506 1052456824 466706391 982099443 1407869770) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2789535718405429764) 490648046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (697949266670205963) 310277725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2413865436099813440) 1901210598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1604228040934179571) 52493506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2085213685363171807) 1052456824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3462330445779700082) 466706391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2893546280430715885) 982099443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2684529502765688978) 1407869770 2147483647).mpr (by norm_num)
theorem Second12Product1 : (word 0 0 0 0 0 0 0 0) + (word 1704229874 0 0 0 0 0 0 0) * (word 1636830664 409539392 1416396621 941321393 1223551891 2031609994 1697861493 1575215611) = (word 500758265 66268370 742252912 251692064 720676751 926250712 983709087 899543806) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2789535716268056336) 500758265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (697949266426196608) 66268370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2413865434940855754) 742252912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1604228038985894482) 251692064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2085213685031391734) 720676751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3462330444091760756) 926250712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2893546278284841882) 983709087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2684529502257363014) 899543806 2147483647).mpr (by norm_num)
theorem Second12Minus1 : (word 2137373428 244009355 1158957686 1948285089 331780073 1687939326 2145874003 508325964) - (word 500758265 66268370 742252912 251692064 720676751 926250712 983709087 899543806) = (word 1636615163 177740985 416704774 1696593025 1758586969 761688614 1162164916 1756265805) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-388896678) 1758586969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-391217842) 1756265805 2147483647).mpr (by norm_num)
theorem Second12Evaluation0 : (word 440622425 503089754 791743777 419792076 1757724893 1776633090 997550579 915010692) + (word 138097352 0 0 0 0 0 0 0) * (word 490648046 310277725 1901210598 52493506 1052456824 466706391 982099443 1407869770) = (word 632966376 1954980360 423743589 1293050522 143539524 1518802563 875377366 1149202397) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (67757196357196617) 632966376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (42848532710173954) 1954980360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (262552149969880273) 423743589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7249214595588188) 1293050522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (145341502246454941) 143539524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (64450918535209722) 1518802563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (135625333476525515) 875377366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (194423088112859732) 1149202397 2147483647).mpr (by norm_num)
theorem Second12EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 138097352 0 0 0 0 0 0 0) * (word 490648046 310277725 1901210598 52493506 1052456824 466706391 982099443 1407869770) = (word 192343951 1451890606 1779483459 873258446 533298278 1889653120 2025310434 234191705) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (67757195916574192) 192343951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (42848532207084200) 1451890606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (262552149178136496) 1779483459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7249214175796112) 873258446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (145341500488730048) 533298278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (64450916758576632) 1889653120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (135625332478974936) 2025310434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (194423087197849040) 234191705 2147483647).mpr (by norm_num)
theorem Second12Evaluation1 : (word 440622425 503089754 791743777 419792076 1757724893 1776633090 997550579 915010692) - (word 192343951 1451890606 1779483459 873258446 533298278 1889653120 2025310434 234191705) = (word 248278474 1198682795 1159743965 1694017277 1224426615 2034463617 1119723792 680818987) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-948800852) 1198682795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-987739682) 1159743965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-453466370) 1694017277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-113020030) 2034463617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1027759855) 1119723792 2147483647).mpr (by norm_num)
theorem Second12Evaluation2 : (word 904656075 600089872 1257500248 74724519 628879125 1316866716 481227085 1586108924) + (word 372224366 0 0 0 0 0 0 0) * (word 1636615163 177740985 416704774 1696593025 1758586969 761688614 1162164916 1756265805) = (word 300302397 181009672 102387746 460497156 836071586 1715970843 152196141 795749577) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (609188042338317733) 300302397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (66159526053930382) 181009672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (155107671568823532) 102387746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (631513263165371669) 460497156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (654588920220765779) 836071586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (283519062752435440) 1715970843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (432586099526770341) 152196141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (653724927379713554) 795749577 2147483647).mpr (by norm_num)
theorem Second12EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 372224366 0 0 0 0 0 0 0) * (word 1636615163 177740985 416704774 1696593025 1758586969 761688614 1162164916 1756265805) = (word 1543129969 1728403447 992371145 385772637 207192461 399104127 1818452703 1357124300) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (609188041433661658) 1543129969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (66159525453840510) 1728403447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (155107670311323284) 992371145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (631513263090647150) 385772637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (654588919591886654) 207192461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (283519061435568724) 399104127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (432586099045543256) 1818452703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (653724925793604630) 1357124300 2147483647).mpr (by norm_num)
theorem Second12Evaluation3 : (word 904656075 600089872 1257500248 74724519 628879125 1316866716 481227085 1586108924) - (word 1543129969 1728403447 992371145 385772637 207192461 399104127 1818452703 1357124300) = (word 1509009753 1019170072 265129103 1836435529 421686664 917762589 810258029 228984624) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-638473894) 1509009753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1128313575) 1019170072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-311048118) 1836435529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1337225618) 810258029 2147483647).mpr (by norm_num)
theorem Second12Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨54992,by omega⟩) (SecondFoldRestoration.x1 ⟨54992,by omega⟩)
    (SecondFoldRestoration.x2 ⟨54992,by omega⟩) Second12Coefficients = Second12Leaf := by
  rw [Second12X0,Second12X1,Second12X2]
  unfold Second12Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second12Plus0,Second12Plus1]
  have p0 : (word 1704229874 0 0 0 0 0 0 0) * (word 1416857220 1578304194 449840094 353592391 568071132 1707297271 2141757450 331701261) = (word 1915466822 2098983588 840863588 1246275602 564422884 229883187 258161747 1811934531) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second12Product0
  have p1 : (word 1704229874 0 0 0 0 0 0 0) * (word 1636830664 409539392 1416396621 941321393 1223551891 2031609994 1697861493 1575215611) = (word 500758265 66268370 742252912 251692064 720676751 926250712 983709087 899543806) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second12Product1
  rw [p0,p1,Second12Minus0,Second12Minus1]
  have ep1 : (word 138097352 0 0 0 0 0 0 0) * (word 490648046 310277725 1901210598 52493506 1052456824 466706391 982099443 1407869770) = (word 192343951 1451890606 1779483459 873258446 533298278 1889653120 2025310434 234191705) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second12EvalProduct1
  have ep3 : (word 372224366 0 0 0 0 0 0 0) * (word 1636615163 177740985 416704774 1696593025 1758586969 761688614 1162164916 1756265805) = (word 1543129969 1728403447 992371145 385772637 207192461 399104127 1818452703 1357124300) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second12EvalProduct3
  rw [Second12Evaluation0,Second12Evaluation2,ep1,ep3,Second12Evaluation1,Second12Evaluation3]
  rfl
theorem Second12HornerCell3 : (word 1636830664 409539392 1416396621 941321393 1223551891 2031609994 1697861493 1575215611) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1636830664 409539392 1416396621 941321393 1223551891 2031609994 1697861493 1575215611) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second12HornerCell2 : (word 1416857220 1578304194 449840094 353592391 568071132 1707297271 2141757450 331701261) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1636830664 409539392 1416396621 941321393 1223551891 2031609994 1697861493 1575215611) = (word 1692125669 1544874372 486668190 1594982232 1748937480 902893959 1570174860 249157888) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13687458725835372469) 1692125669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21775995744941844477) 1544874372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5008146090843505589) 486668190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19346955534213651513) 1594982232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4128558080070396304) 1748937480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21601410872896507912) 902893959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3638207180024050493) 1570174860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12844588380777320149) 249157888 2147483647).mpr (by norm_num)
theorem Second12HornerCell1 : (word 2137373428 244009355 1158957686 1948285089 331780073 1687939326 2145874003 508325964) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1692125669 1544874372 486668190 1594982232 1748937480 902893959 1570174860 249157888) = (word 101908695 37851701 1023216675 507216742 253392699 1641952424 328526302 1683158562) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4293073838239178582) 101908695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22413968858140687960) 37851701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1273761399899844006) 1023216675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18416767438035124881) 507216742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5868867997187225617) 253392699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15176726741304546182) 1641952424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1442711408810251546) 328526302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11242440724702600596) 1683158562 2147483647).mpr (by norm_num)
theorem Second12HornerCell0 : (word 672639250 551589813 2098363836 1321000121 1193302009 1546749903 739388832 1250559808) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 101908695 37851701 1023216675 507216742 253392699 1641952424 328526302 1683158562) = (word 1995432488 1197322934 1269172932 799097891 1767775710 448565611 1257166944 1207507681) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15487302677464102494) 1995432488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8486243723554017100) 1197322934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9262510659491585148) 1269172932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7351064527113867175) 799097891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5696986552777989108) 1767775710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11712058112455828431) 448565611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1003725980528099507) 1257166944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6870727359730132637) 1207507681 2147483647).mpr (by norm_num)
def Second12Value : WideExact := (word 1995432488 1197322934 1269172932 799097891 1767775710 448565611 1257166944 1207507681)
attribute [local irreducible] horner word
def Second12Tail4 : List WideExact := []
theorem Second12Horner4 : horner Opening1Point Second12Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second12Tail4,horner,word]; rfl
def Second12Tail3 : List WideExact := (word 1636830664 409539392 1416396621 941321393 1223551891 2031609994 1697861493 1575215611) :: Second12Tail4
theorem Second12Horner3 : horner Opening1Point Second12Tail3 = (word 1636830664 409539392 1416396621 941321393 1223551891 2031609994 1697861493 1575215611) := by
  rw [Second12Tail3]
  exact horner_step _ _ _ _ _ Second12Horner4 Second12HornerCell3
def Second12Tail2 : List WideExact := (word 1416857220 1578304194 449840094 353592391 568071132 1707297271 2141757450 331701261) :: Second12Tail3
theorem Second12Horner2 : horner Opening1Point Second12Tail2 = (word 1692125669 1544874372 486668190 1594982232 1748937480 902893959 1570174860 249157888) := by
  rw [Second12Tail2]
  exact horner_step _ _ _ _ _ Second12Horner3 Second12HornerCell2
def Second12Tail1 : List WideExact := (word 2137373428 244009355 1158957686 1948285089 331780073 1687939326 2145874003 508325964) :: Second12Tail2
theorem Second12Horner1 : horner Opening1Point Second12Tail1 = (word 101908695 37851701 1023216675 507216742 253392699 1641952424 328526302 1683158562) := by
  rw [Second12Tail1]
  exact horner_step _ _ _ _ _ Second12Horner2 Second12HornerCell1
def Second12Tail0 : List WideExact := (word 672639250 551589813 2098363836 1321000121 1193302009 1546749903 739388832 1250559808) :: Second12Tail1
theorem Second12Horner0 : horner Opening1Point Second12Tail0 = (word 1995432488 1197322934 1269172932 799097891 1767775710 448565611 1257166944 1207507681) := by
  rw [Second12Tail0]
  exact horner_step _ _ _ _ _ Second12Horner1 Second12HornerCell0
theorem Second12Spine : List.ofFn Second12Coefficients = Second12Tail0 := by rfl
theorem Second12Horner : horner Opening1Point (List.ofFn Second12Coefficients) = Second12Value := by
  rw [Second12Spine,Second12Horner0,Second12Value]
attribute [local irreducible] words
theorem Second12Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨12,by omega⟩)) = Second12Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨54992,by omega⟩ : Fin 65536) Second12Coefficients
    (Second12Fibre.trans Second12Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨54992,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second12Horner]
#print axioms Second12Selected
#print axioms Second12Packed
#print axioms Second12Decode
#print axioms Second12Fibre
#print axioms Second12X0
#print axioms Second12X1
#print axioms Second12X2
#print axioms Second12Evaluation
#print axioms Second12Horner
#print axioms Second12Actual
end AspisRefine.PinnedArithmetic
