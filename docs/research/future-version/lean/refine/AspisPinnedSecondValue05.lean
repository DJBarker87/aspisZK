import AspisPinnedSecondGeometry05
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup01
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
def Second05Leaf : Fin 4 → WideExact := ![(word 1688224733 545283144 1169499431 2023233691 717031942 1755927179 1053556043 59303756),(word 1112829790 1987567480 1076176372 450386418 1067266447 1873983477 1198477027 700410194),(word 511170496 1111040001 1991093558 888567721 256786403 206253315 1913655258 391124033),(word 1662738377 2061137506 777830619 730979465 955951931 1940130261 1371572248 772548993)]
def Second05Coefficients : Fin 4 → WideExact := ![(word 1243740849 889386121 1253649995 486420912 212388269 1444073558 1384315144 480846744),(word 1666027988 138404531 1074470291 2059300556 778321729 1830480340 612270225 1314218027),(word 274041912 449658975 1361406753 1869694425 1911932023 1184357391 3757843 563106003),(word 661420991 1090256215 708123868 1546754006 1638798544 555306399 527457642 870041115)]
theorem Second05Selected : selectedPosition pinnedQueries 2 19914 = some 5 := by rfl
theorem Second05Packed : packed pinnedParsed pinnedQueries 2 19914 = some (slice proofBytes 14887 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 19914 5 Second05Selected
theorem Second05Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 14887 128) = some Second05Leaf := by
  rw [leaf2_5Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second05Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨19914,by omega⟩ : Fin 65536) t)) = Second05Leaf :=
  selected_final_fibre _ _ _ _ _ Second05Packed Second05Decode
theorem Second05X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨19914,by omega⟩ = (word 1359696234 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨79656,by omega⟩) = _
  rw [SecondGeometry05X0]
  rfl
theorem Second05X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨19914,by omega⟩ = (word 76088880 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨79658,by omega⟩) = _
  rw [SecondGeometry05X1]
  rfl
theorem Second05X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨19914,by omega⟩ = (word 1084303324 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨39828,by omega⟩) = _
  rw [SecondGeometry05X2]
  rfl
theorem Second05Plus0 : (word 1243740849 889386121 1253649995 486420912 212388269 1444073558 1384315144 480846744) + (word 1084303324 0 0 0 0 0 0 0) * (word 274041912 449658975 1361406753 1869694425 1911932023 1184357391 3757843 563106003) = (word 326785438 1266425312 49096078 163068231 1965891018 1814955328 1126016535 379856975) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (297144557340656337) 326785438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (487566722148319021) 1266425312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1476177868847596967) 49096078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2027315880378189612) 163068231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2073114248013332721) 1965891018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1284202657309341242) 1814955328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4074643040285276) 1126016535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (610577711298100716) 379856975 2147483647).mpr (by norm_num)
theorem Second05Product0 : (word 0 0 0 0 0 0 0 0) + (word 1084303324 0 0 0 0 0 0 0) * (word 274041912 449658975 1361406753 1869694425 1911932023 1184357391 3757843 563106003) = (word 1230528236 377039191 942929730 1824130966 1753502749 370881770 1889185038 2046493878) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (297144556096915488) 1230528236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (487566721258932900) 377039191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1476177867593946972) 942929730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2027315879891768700) 1824130966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2073114247800944452) 1753502749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1284202655865267684) 370881770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4074641655970132) 1889185038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (610577710817253972) 2046493878 2147483647).mpr (by norm_num)
theorem Second05Minus0 : (word 1243740849 889386121 1253649995 486420912 212388269 1444073558 1384315144 480846744) - (word 1230528236 377039191 942929730 1824130966 1753502749 370881770 1889185038 2046493878) = (word 13212613 512346930 310720265 809773593 606369167 1073191788 1642613753 581836513) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1337710054) 809773593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1541114480) 606369167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-504869894) 1642613753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1565647134) 581836513 2147483647).mpr (by norm_num)
theorem Second05Plus1 : (word 1666027988 138404531 1074470291 2059300556 778321729 1830480340 612270225 1314218027) + (word 1084303324 0 0 0 0 0 0 0) * (word 661420991 1090256215 708123868 1546754006 1638798544 555306399 527457642 870041115) = (word 1919476626 2028776019 1489051908 1872847798 1833686986 1533160042 382972286 1267460610) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (717180980770702072) 1919476626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1182168438074563191) 2028776019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (767821064950607523) 1489051908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1677150512175416500) 1872847798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1776954709403881985) 1833686986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (602120576104650616) 1533160042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (571924075102072233) 382972286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (943388474325384287) 1267460610 2147483647).mpr (by norm_num)
theorem Second05Product1 : (word 0 0 0 0 0 0 0 0) + (word 1084303324 0 0 0 0 0 0 0) * (word 661420991 1090256215 708123868 1546754006 1638798544 555306399 527457642 870041115) = (word 253448638 1890371488 414581617 1961030889 1055365257 1850163349 1918185708 2100726230) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (717180979104674084) 253448638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1182168437936158660) 1890371488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (767821063876137232) 414581617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1677150510116115944) 1961030889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1776954708625560256) 1055365257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (602120574274170276) 1850163349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (571924074489802008) 1918185708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (943388473011166260) 2100726230 2147483647).mpr (by norm_num)
theorem Second05Minus1 : (word 1666027988 138404531 1074470291 2059300556 778321729 1830480340 612270225 1314218027) - (word 253448638 1890371488 414581617 1961030889 1055365257 1850163349 1918185708 2100726230) = (word 1412579350 395516690 659888674 98269667 1870440119 2127800638 841568164 1360975444) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1751966957) 395516690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-277043528) 1870440119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-19683009) 2127800638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1305915483) 841568164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-786508203) 1360975444 2147483647).mpr (by norm_num)
theorem Second05Evaluation0 : (word 326785438 1266425312 49096078 163068231 1965891018 1814955328 1126016535 379856975) + (word 1359696234 0 0 0 0 0 0 0) * (word 1919476626 2028776019 1489051908 1872847798 1833686986 1533160042 382972286 1267460610) = (word 1688224733 545283144 1169499431 2023233691 717031942 1755927179 1053556043 59303756) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2609905139950011922) 1688224733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2758519113930237758) 545283144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2024658271587210550) 1169499431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2546504097958860963) 2023233691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2493257291164901742) 717031942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2084631937041637156) 1755927179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (520725976126587459) 1053556043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1723361418540199715) 59303756 2147483647).mpr (by norm_num)
theorem Second05EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1359696234 0 0 0 0 0 0 0) * (word 1919476626 2028776019 1489051908 1872847798 1833686986 1533160042 382972286 1267460610) = (word 1361439295 1426341479 1120403353 1860165460 898624571 2088455498 2075023155 1826930428) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2609905139623226484) 1361439295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2758519112663812446) 1426341479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2024658271538114472) 1120403353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2546504097795792732) 1860165460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2493257289199010724) 898624571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2084631935226681828) 2088455498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (520725975000570924) 2075023155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1723361418160342740) 1826930428 2147483647).mpr (by norm_num)
theorem Second05Evaluation1 : (word 326785438 1266425312 49096078 163068231 1965891018 1814955328 1126016535 379856975) - (word 1361439295 1426341479 1120403353 1860165460 898624571 2088455498 2075023155 1826930428) = (word 1112829790 1987567480 1076176372 450386418 1067266447 1873983477 1198477027 700410194) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1034653857) 1112829790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-159916167) 1987567480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1071307275) 1076176372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1697097229) 450386418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-273500170) 1873983477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-949006620) 1198477027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1447073453) 700410194 2147483647).mpr (by norm_num)
theorem Second05Evaluation2 : (word 13212613 512346930 310720265 809773593 606369167 1073191788 1642613753 581836513) + (word 76088880 0 0 0 0 0 0 0) * (word 1412579350 395516690 659888674 98269667 1870440119 2127800638 841568164 1360975444) = (word 511170496 1111040001 1991093558 888567721 256786403 206253315 1913655258 391124033) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (107481580665840613) 511170496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30094422475754130) 1111040001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (50210190440065385) 1991093558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7477229709776553) 888567721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (142319694368145887) 256786403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (161901968481897228) 206253315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (64033980685030073) 1913655258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (103555097823299233) 391124033 2147483647).mpr (by norm_num)
theorem Second05EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 76088880 0 0 0 0 0 0 0) * (word 1412579350 395516690 659888674 98269667 1870440119 2127800638 841568164 1360975444) = (word 497957883 598693071 1680373293 78794128 1797900883 1280545174 271041505 1956771167) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (107481580652628000) 497957883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30094421963407200) 598693071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (50210190129345120) 1680373293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7477228900002960) 78794128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (142319693761776720) 1797900883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (161901967408705440) 1280545174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (64033979042416320) 271041505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (103555097241462720) 1956771167 2147483647).mpr (by norm_num)
theorem Second05Evaluation3 : (word 13212613 512346930 310720265 809773593 606369167 1073191788 1642613753 581836513) - (word 497957883 598693071 1680373293 78794128 1797900883 1280545174 271041505 1956771167) = (word 1662738377 2061137506 777830619 730979465 955951931 1940130261 1371572248 772548993) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-484745270) 1662738377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-86346141) 2061137506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1369653028) 777830619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1191531716) 955951931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-207353386) 1940130261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1374934654) 772548993 2147483647).mpr (by norm_num)
theorem Second05Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨19914,by omega⟩) (SecondFoldRestoration.x1 ⟨19914,by omega⟩)
    (SecondFoldRestoration.x2 ⟨19914,by omega⟩) Second05Coefficients = Second05Leaf := by
  rw [Second05X0,Second05X1,Second05X2]
  unfold Second05Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second05Plus0,Second05Plus1]
  have p0 : (word 1084303324 0 0 0 0 0 0 0) * (word 274041912 449658975 1361406753 1869694425 1911932023 1184357391 3757843 563106003) = (word 1230528236 377039191 942929730 1824130966 1753502749 370881770 1889185038 2046493878) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second05Product0
  have p1 : (word 1084303324 0 0 0 0 0 0 0) * (word 661420991 1090256215 708123868 1546754006 1638798544 555306399 527457642 870041115) = (word 253448638 1890371488 414581617 1961030889 1055365257 1850163349 1918185708 2100726230) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second05Product1
  rw [p0,p1,Second05Minus0,Second05Minus1]
  have ep1 : (word 1359696234 0 0 0 0 0 0 0) * (word 1919476626 2028776019 1489051908 1872847798 1833686986 1533160042 382972286 1267460610) = (word 1361439295 1426341479 1120403353 1860165460 898624571 2088455498 2075023155 1826930428) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second05EvalProduct1
  have ep3 : (word 76088880 0 0 0 0 0 0 0) * (word 1412579350 395516690 659888674 98269667 1870440119 2127800638 841568164 1360975444) = (word 497957883 598693071 1680373293 78794128 1797900883 1280545174 271041505 1956771167) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second05EvalProduct3
  rw [Second05Evaluation0,Second05Evaluation2,ep1,ep3,Second05Evaluation1,Second05Evaluation3]
  rfl
theorem Second05HornerCell3 : (word 661420991 1090256215 708123868 1546754006 1638798544 555306399 527457642 870041115) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 661420991 1090256215 708123868 1546754006 1638798544 555306399 527457642 870041115) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second05HornerCell2 : (word 274041912 449658975 1361406753 1869694425 1911932023 1184357391 3757843 563106003) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 661420991 1090256215 708123868 1546754006 1638798544 555306399 527457642 870041115) = (word 1640416129 194260544 1240646218 725971432 1214777568 810866304 57803769 223886623) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6540260266053067870) 1640416129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17182847701652911192) 194260544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3263612179361292732) 1240646218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11568489843712221557) 725971432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7792147442024148349) 1214777568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11416722810776855725) 810866304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1112618364148931331) 57803769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9224394870654826647) 223886623 2147483647).mpr (by norm_num)
theorem Second05HornerCell1 : (word 1666027988 138404531 1074470291 2059300556 778321729 1830480340 612270225 1314218027) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1640416129 194260544 1240646218 725971432 1214777568 810866304 57803769 223886623) = (word 822384638 2020919242 759308186 1071018387 1826046152 1489498502 1237162480 1434622404) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1842717066257636656) 822384638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12874903586707543702) 2020919242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1907426526854449910) 759308186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6435416290302103432) 1071018387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (262423036065390608) 1826046152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12671601472523390134) 1489498502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2597807651150827865) 1237162480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8094941547978855645) 1434622404 2147483647).mpr (by norm_num)
theorem Second05HornerCell0 : (word 1243740849 889386121 1253649995 486420912 212388269 1444073558 1384315144 480846744) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 822384638 2020919242 759308186 1071018387 1826046152 1489498502 1237162480 1434622404) = (word 1871235493 1438779094 859633452 1872893375 1453742752 292540782 305429706 1137109041) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12043748794197555944) 1871235493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23976681559728420129) 1438779094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7132533207249671807) 859633452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17367159339920981741) 1872893375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7190884763308348974) 1453742752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16035809433143118331) 292540782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1554611130991990281) 305429706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12991486111480076444) 1137109041 2147483647).mpr (by norm_num)
def Second05Value : WideExact := (word 1871235493 1438779094 859633452 1872893375 1453742752 292540782 305429706 1137109041)
attribute [local irreducible] horner word
def Second05Tail4 : List WideExact := []
theorem Second05Horner4 : horner Opening1Point Second05Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second05Tail4,horner,word]; rfl
def Second05Tail3 : List WideExact := (word 661420991 1090256215 708123868 1546754006 1638798544 555306399 527457642 870041115) :: Second05Tail4
theorem Second05Horner3 : horner Opening1Point Second05Tail3 = (word 661420991 1090256215 708123868 1546754006 1638798544 555306399 527457642 870041115) := by
  rw [Second05Tail3]
  exact horner_step _ _ _ _ _ Second05Horner4 Second05HornerCell3
def Second05Tail2 : List WideExact := (word 274041912 449658975 1361406753 1869694425 1911932023 1184357391 3757843 563106003) :: Second05Tail3
theorem Second05Horner2 : horner Opening1Point Second05Tail2 = (word 1640416129 194260544 1240646218 725971432 1214777568 810866304 57803769 223886623) := by
  rw [Second05Tail2]
  exact horner_step _ _ _ _ _ Second05Horner3 Second05HornerCell2
def Second05Tail1 : List WideExact := (word 1666027988 138404531 1074470291 2059300556 778321729 1830480340 612270225 1314218027) :: Second05Tail2
theorem Second05Horner1 : horner Opening1Point Second05Tail1 = (word 822384638 2020919242 759308186 1071018387 1826046152 1489498502 1237162480 1434622404) := by
  rw [Second05Tail1]
  exact horner_step _ _ _ _ _ Second05Horner2 Second05HornerCell1
def Second05Tail0 : List WideExact := (word 1243740849 889386121 1253649995 486420912 212388269 1444073558 1384315144 480846744) :: Second05Tail1
theorem Second05Horner0 : horner Opening1Point Second05Tail0 = (word 1871235493 1438779094 859633452 1872893375 1453742752 292540782 305429706 1137109041) := by
  rw [Second05Tail0]
  exact horner_step _ _ _ _ _ Second05Horner1 Second05HornerCell0
theorem Second05Spine : List.ofFn Second05Coefficients = Second05Tail0 := by rfl
theorem Second05Horner : horner Opening1Point (List.ofFn Second05Coefficients) = Second05Value := by
  rw [Second05Spine,Second05Horner0,Second05Value]
attribute [local irreducible] words
theorem Second05Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨5,by omega⟩)) = Second05Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨19914,by omega⟩ : Fin 65536) Second05Coefficients
    (Second05Fibre.trans Second05Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨19914,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second05Horner]
#print axioms Second05Selected
#print axioms Second05Packed
#print axioms Second05Decode
#print axioms Second05Fibre
#print axioms Second05X0
#print axioms Second05X1
#print axioms Second05X2
#print axioms Second05Evaluation
#print axioms Second05Horner
#print axioms Second05Actual
end AspisRefine.PinnedArithmetic
