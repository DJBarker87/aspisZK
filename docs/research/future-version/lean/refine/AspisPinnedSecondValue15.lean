import AspisPinnedSecondGeometry15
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
def Second15Leaf : Fin 4 → WideExact := ![(word 1444463639 1530092030 930627091 1912591325 1014281351 567810252 1302438935 167741556),(word 367855009 1585833760 2073745840 1505596369 139493545 98770987 844313578 1955308114),(word 792156154 485475952 636355714 815439918 1389436732 1405804540 939851934 1760429607),(word 1821981292 246446277 1852419119 1623603137 2103325151 298875537 394094046 432615647)]
def Second15Coefficients : Fin 4 → WideExact := ![(word 32872200 425091093 1373286941 2001178599 624763283 592815329 1407045535 1079023731),(word 1701230554 2431844 2019827093 753285303 661849469 1788664400 158556372 604555803),(word 1493418838 1368450488 2019569216 1814724746 1151116998 744867731 23457395 615887574),(word 1310104871 898127529 118228846 2145533969 661303668 1754680948 1010760435 119508848)]
theorem Second15Selected : selectedPosition pinnedQueries 2 43973 = some 15 := by rfl
theorem Second15Packed : packed pinnedParsed pinnedQueries 2 43973 = some (slice proofBytes 23207 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 43973 15 Second15Selected
theorem Second15Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 23207 128) = some Second15Leaf := by
  rw [leaf2_15Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second15Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨43973,by omega⟩ : Fin 65536) t)) = Second15Leaf :=
  selected_final_fibre _ _ _ _ _ Second15Packed Second15Decode
theorem Second15X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨43973,by omega⟩ = (word 492724680 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨175892,by omega⟩) = _
  rw [SecondGeometry15X0]
  rfl
theorem Second15X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨43973,by omega⟩ = (word 2037266255 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨175894,by omega⟩) = _
  rw [SecondGeometry15X1]
  rfl
theorem Second15X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨43973,by omega⟩ = (word 367815756 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨87946,by omega⟩) = _
  rw [SecondGeometry15X2]
  rfl
theorem Second15Plus0 : (word 32872200 425091093 1373286941 2001178599 624763283 592815329 1407045535 1079023731) + (word 367815756 0 0 0 0 0 0 0) * (word 1493418838 1368450488 2019569216 1814724746 1151116998 744867731 23457395 615887574) = (word 906159324 1557962895 428444642 1709093847 576887448 1407032443 2147118080 1061524835) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (549302978956483728) 906159324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (503337651217380021) 1557962895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (742829379350654237) 428444642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (667484356383076575) 1709093847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (423398969488583771) 576887448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (273974088190584965) 1407032443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8628000882761155) 2147118080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226533154720839675) 1061524835 2147483647).mpr (by norm_num)
theorem Second15Product0 : (word 0 0 0 0 0 0 0 0) + (word 367815756 0 0 0 0 0 0 0) * (word 1493418838 1368450488 2019569216 1814724746 1151116998 744867731 23457395 615887574) = (word 873287124 1132871802 1202641348 1855398895 2099607812 814217114 740072545 2129984751) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (549302978923611528) 873287124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (503337650792288928) 1132871802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (742829377977367296) 1202641348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (667484354381897976) 1855398895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (423398968863820488) 2099607812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (273974087597769636) 814217114 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8627999475715620) 740072545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226533153641815944) 2129984751 2147483647).mpr (by norm_num)
theorem Second15Minus0 : (word 32872200 425091093 1373286941 2001178599 624763283 592815329 1407045535 1079023731) - (word 873287124 1132871802 1202641348 1855398895 2099607812 814217114 740072545 2129984751) = (word 1307068723 1439702938 170645593 145779704 672639118 1926081862 666972990 1096522627) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-840414924) 1307068723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-707780709) 1439702938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1474844529) 672639118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-221401785) 1926081862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1050961020) 1096522627 2147483647).mpr (by norm_num)
theorem Second15Plus1 : (word 1701230554 2431844 2019827093 753285303 661849469 1788664400 158556372 604555803) + (word 367815756 0 0 0 0 0 0 0) * (word 1310104871 898127529 118228846 2145533969 661303668 1754680948 1010760435 119508848) = (word 1052624122 858087538 62240666 564903327 2142040858 1227811645 1331298619 2120414490) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (481877215267378030) 1052624122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (330345456065978768) 858087538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (43486434392324669) 62240666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (789161199584700867) 564903327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (243237909252842477) 2142040858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (645399301216081088) 1227811645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (371773613692970232) 1331298619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (43957237880364891) 2120414490 2147483647).mpr (by norm_num)
theorem Second15Product1 : (word 0 0 0 0 0 0 0 0) + (word 367815756 0 0 0 0 0 0 0) * (word 1310104871 898127529 118228846 2145533969 661303668 1754680948 1010760435 119508848) = (word 1498877215 855655694 189897220 1959101671 1480191389 1586630892 1172742247 1515858687) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (481877213566147476) 1498877215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (330345456063546924) 855655694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (43486432372497576) 189897220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (789161198831415564) 1959101671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (243237908590993008) 1480191389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (645399299427416688) 1586630892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (371773613534413860) 1172742247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (43957237275809088) 1515858687 2147483647).mpr (by norm_num)
theorem Second15Minus1 : (word 1701230554 2431844 2019827093 753285303 661849469 1788664400 158556372 604555803) - (word 1498877215 855655694 189897220 1959101671 1480191389 1586630892 1172742247 1515858687) = (word 202353339 1294259797 1829929873 941667279 1329141727 202033508 1133297772 1236180763) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-853223850) 1294259797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1205816368) 941667279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-818341920) 1329141727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1014185875) 1133297772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-911302884) 1236180763 2147483647).mpr (by norm_num)
theorem Second15Evaluation0 : (word 906159324 1557962895 428444642 1709093847 576887448 1407032443 2147118080 1061524835) + (word 492724680 0 0 0 0 0 0 0) * (word 1052624122 858087538 62240666 564903327 2142040858 1227811645 1331298619 2120414490) = (word 1444463639 1530092030 930627091 1912591325 1014281351 567810252 1302438935 167741556) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (518653884578890284) 1444463639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (422800909131000735) 1530092030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30667512666281522) 930627091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (278341812736104207) 1912591325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1055436396881862888) 1014281351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (604973101289931043) 567810252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (655963688178335000) 1302438935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1044780552114138035) 167741556 2147483647).mpr (by norm_num)
theorem Second15EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 492724680 0 0 0 0 0 0 0) * (word 1052624122 858087538 62240666 564903327 2142040858 1227811645 1331298619 2120414490) = (word 538304315 2119612782 502182449 203497478 437393903 1308261456 1302804502 1253700368) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (518653883672730960) 538304315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (422800907573037840) 2119612782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30667512237836880) 502182449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (278341811027010360) 203497478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1055436396304975440) 437393903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (604973099882898600) 1308261456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (655963686031216920) 1302804502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1044780551052613200) 1253700368 2147483647).mpr (by norm_num)
theorem Second15Evaluation1 : (word 906159324 1557962895 428444642 1709093847 576887448 1407032443 2147118080 1061524835) - (word 538304315 2119612782 502182449 203497478 437393903 1308261456 1302804502 1253700368) = (word 367855009 1585833760 2073745840 1505596369 139493545 98770987 844313578 1955308114) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-561649887) 1585833760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-73737807) 2073745840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-192175533) 1955308114 2147483647).mpr (by norm_num)
theorem Second15Evaluation2 : (word 1307068723 1439702938 170645593 145779704 672639118 1926081862 666972990 1096522627) + (word 2037266255 0 0 0 0 0 0 0) * (word 202353339 1294259797 1829929873 941667279 1329141727 202033508 1133297772 1236180763) = (word 792156154 485475952 636355714 815439918 1389436732 1405804540 939851934 1760429607) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (412247630438344168) 792156154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2636751811070953173) 485475952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3728054379449981208) 636355714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1918426971090149849) 815439918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2707815589202161503) 1389436732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (411596050153754402) 1405804540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2308829308429256850) 939851934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2518429354636575192) 1760429607 2147483647).mpr (by norm_num)
theorem Second15EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 2037266255 0 0 0 0 0 0 0) * (word 202353339 1294259797 1829929873 941667279 1329141727 202033508 1133297772 1236180763) = (word 1632571078 1193256661 465710121 669660214 716797614 1627206325 272878944 663906980) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (412247629131275445) 1632571078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2636751809631250235) 1193256661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3728054379279335615) 465710121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1918426970944370145) 669660214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2707815588529522385) 716797614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (411596048227672540) 1627206325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2308829307762283860) 272878944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2518429353540052565) 663906980 2147483647).mpr (by norm_num)
theorem Second15Evaluation3 : (word 1307068723 1439702938 170645593 145779704 672639118 1926081862 666972990 1096522627) - (word 1632571078 1193256661 465710121 669660214 716797614 1627206325 272878944 663906980) = (word 1821981292 246446277 1852419119 1623603137 2103325151 298875537 394094046 432615647) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-325502355) 1821981292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-295064528) 1852419119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-523880510) 1623603137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-44158496) 2103325151 2147483647).mpr (by norm_num)
theorem Second15Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨43973,by omega⟩) (SecondFoldRestoration.x1 ⟨43973,by omega⟩)
    (SecondFoldRestoration.x2 ⟨43973,by omega⟩) Second15Coefficients = Second15Leaf := by
  rw [Second15X0,Second15X1,Second15X2]
  unfold Second15Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second15Plus0,Second15Plus1]
  have p0 : (word 367815756 0 0 0 0 0 0 0) * (word 1493418838 1368450488 2019569216 1814724746 1151116998 744867731 23457395 615887574) = (word 873287124 1132871802 1202641348 1855398895 2099607812 814217114 740072545 2129984751) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second15Product0
  have p1 : (word 367815756 0 0 0 0 0 0 0) * (word 1310104871 898127529 118228846 2145533969 661303668 1754680948 1010760435 119508848) = (word 1498877215 855655694 189897220 1959101671 1480191389 1586630892 1172742247 1515858687) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second15Product1
  rw [p0,p1,Second15Minus0,Second15Minus1]
  have ep1 : (word 492724680 0 0 0 0 0 0 0) * (word 1052624122 858087538 62240666 564903327 2142040858 1227811645 1331298619 2120414490) = (word 538304315 2119612782 502182449 203497478 437393903 1308261456 1302804502 1253700368) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second15EvalProduct1
  have ep3 : (word 2037266255 0 0 0 0 0 0 0) * (word 202353339 1294259797 1829929873 941667279 1329141727 202033508 1133297772 1236180763) = (word 1632571078 1193256661 465710121 669660214 716797614 1627206325 272878944 663906980) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second15EvalProduct3
  rw [Second15Evaluation0,Second15Evaluation2,ep1,ep3,Second15Evaluation1,Second15Evaluation3]
  rfl
theorem Second15HornerCell3 : (word 1310104871 898127529 118228846 2145533969 661303668 1754680948 1010760435 119508848) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1310104871 898127529 118228846 2145533969 661303668 1754680948 1010760435 119508848) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second15HornerCell2 : (word 1493418838 1368450488 2019569216 1814724746 1151116998 744867731 23457395 615887574) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1310104871 898127529 118228846 2145533969 661303668 1754680948 1010760435 119508848) = (word 1443912684 550045622 1035443016 387446373 658629228 461105722 25022334 1356750042) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12628318311766952671) 1443912684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13374951592744077435) 550045622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1336972349209879086) 1035443016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14365251798663476629) 387446373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-11242153397638778794) 658629228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12620991496752881772) 461105722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1646806933565140005) 25022334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8477360180866259074) 1356750042 2147483647).mpr (by norm_num)
theorem Second15HornerCell1 : (word 1701230554 2431844 2019827093 753285303 661849469 1788664400 158556372 604555803) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1443912684 550045622 1035443016 387446373 658629228 461105722 25022334 1356750042) = (word 1946887309 512748473 916208546 1471560189 1495001719 792384968 2020805412 1190912703) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4310159403120809257) 1946887309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9278267025816936016) 512748473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5366614214073888249) 916208546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6208630438347620610) 1471560189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2783453885965169768) 1495001719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10682151882995897521) 792384968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1402988484213487093) 2020805412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9152184501335864349) 1190912703 2147483647).mpr (by norm_num)
theorem Second15HornerCell0 : (word 32872200 425091093 1373286941 2001178599 624763283 592815329 1407045535 1079023731) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1946887309 512748473 916208546 1471560189 1495001719 792384968 2020805412 1190912703) = (word 600162183 1004150003 1898952054 2042350665 178331413 891966919 196519959 1644498097) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5903006647456030189) 600162183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21782353489997147840) 1004150003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1439826333169989041) 1898952054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21277553080742293679) 2042350665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5706355089216424313) 178331413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18364974404199208941) 891966919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4983481604038255579) 196519959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12079941812789962376) 1644498097 2147483647).mpr (by norm_num)
def Second15Value : WideExact := (word 600162183 1004150003 1898952054 2042350665 178331413 891966919 196519959 1644498097)
attribute [local irreducible] horner word
def Second15Tail4 : List WideExact := []
theorem Second15Horner4 : horner Opening1Point Second15Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second15Tail4,horner,word]; rfl
def Second15Tail3 : List WideExact := (word 1310104871 898127529 118228846 2145533969 661303668 1754680948 1010760435 119508848) :: Second15Tail4
theorem Second15Horner3 : horner Opening1Point Second15Tail3 = (word 1310104871 898127529 118228846 2145533969 661303668 1754680948 1010760435 119508848) := by
  rw [Second15Tail3]
  exact horner_step _ _ _ _ _ Second15Horner4 Second15HornerCell3
def Second15Tail2 : List WideExact := (word 1493418838 1368450488 2019569216 1814724746 1151116998 744867731 23457395 615887574) :: Second15Tail3
theorem Second15Horner2 : horner Opening1Point Second15Tail2 = (word 1443912684 550045622 1035443016 387446373 658629228 461105722 25022334 1356750042) := by
  rw [Second15Tail2]
  exact horner_step _ _ _ _ _ Second15Horner3 Second15HornerCell2
def Second15Tail1 : List WideExact := (word 1701230554 2431844 2019827093 753285303 661849469 1788664400 158556372 604555803) :: Second15Tail2
theorem Second15Horner1 : horner Opening1Point Second15Tail1 = (word 1946887309 512748473 916208546 1471560189 1495001719 792384968 2020805412 1190912703) := by
  rw [Second15Tail1]
  exact horner_step _ _ _ _ _ Second15Horner2 Second15HornerCell1
def Second15Tail0 : List WideExact := (word 32872200 425091093 1373286941 2001178599 624763283 592815329 1407045535 1079023731) :: Second15Tail1
theorem Second15Horner0 : horner Opening1Point Second15Tail0 = (word 600162183 1004150003 1898952054 2042350665 178331413 891966919 196519959 1644498097) := by
  rw [Second15Tail0]
  exact horner_step _ _ _ _ _ Second15Horner1 Second15HornerCell0
theorem Second15Spine : List.ofFn Second15Coefficients = Second15Tail0 := by rfl
theorem Second15Horner : horner Opening1Point (List.ofFn Second15Coefficients) = Second15Value := by
  rw [Second15Spine,Second15Horner0,Second15Value]
attribute [local irreducible] words
theorem Second15Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨15,by omega⟩)) = Second15Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨43973,by omega⟩ : Fin 65536) Second15Coefficients
    (Second15Fibre.trans Second15Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨43973,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second15Horner]
#print axioms Second15Selected
#print axioms Second15Packed
#print axioms Second15Decode
#print axioms Second15Fibre
#print axioms Second15X0
#print axioms Second15X1
#print axioms Second15X2
#print axioms Second15Evaluation
#print axioms Second15Horner
#print axioms Second15Actual
end AspisRefine.PinnedArithmetic
