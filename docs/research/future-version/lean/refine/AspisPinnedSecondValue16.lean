import AspisPinnedSecondGeometry16
import AspisPinnedSecondFoldReconstruction
import AspisPinnedTree2LeafGroup05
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
def Second16Leaf : Fin 4 → WideExact := ![(word 1700509830 1353554502 866253833 739265384 1450590760 900025220 1777289836 222253326),(word 270497061 1129200727 1813644237 25160 1652616156 262952479 258549490 301629156),(word 1128974291 38680470 635526646 1348746577 43716120 1271130426 1375108521 552529147),(word 506433252 2065346789 748094019 167038316 1342910799 927755682 1552918241 2035407598)]
def Second16Coefficients : Fin 4 → WideExact := ![(word 1975345432 1146695622 479008772 1100639771 585587547 303595040 1240966522 241083895),(word 870404891 1483478237 573020962 1543880614 1253324519 1288238180 2051880023 2123269969),(word 711672757 1017685782 1834602266 1457962611 1902813214 1225850827 1244661675 1636243487),(word 1846341096 1830618659 1310875686 1323732424 567255296 989021493 45380285 441390877)]
theorem Second16Selected : selectedPosition pinnedQueries 2 63076 = some 16 := by rfl
theorem Second16Packed : packed pinnedParsed pinnedQueries 2 63076 = some (slice proofBytes 24039 128) := by
  exact packed_second_selected pinnedParsed pinnedQueries 63076 16 Second16Selected
theorem Second16Decode : FoldedLeafCodec.decodeFolded (slice proofBytes 24039 128) = some Second16Leaf := by
  rw [leaf2_16Payload]
  apply (FoldedLeafCodec.decodeFolded_eq_some_iff _ _).mpr
  refine ⟨by rfl,?_⟩
  intro j
  fin_cases j
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl
theorem Second16Fibre : (fun t => (words pinnedParsed pinnedQueries).final
    (AspisR1.childIndex (⟨63076,by omega⟩ : Fin 65536) t)) = Second16Leaf :=
  selected_final_fibre _ _ _ _ _ Second16Packed Second16Decode
theorem Second16X0 : SecondFoldRestoration.x0 (K := WideExact) ⟨63076,by omega⟩ = (word 503490833 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x0
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨252304,by omega⟩) = _
  rw [SecondGeometry16X0]
  rfl
theorem Second16X1 : SecondFoldRestoration.x1 (K := WideExact) ⟨63076,by omega⟩ = (word 1230403144 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x1
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨252306,by omega⟩) = _
  rw [SecondGeometry16X1]
  rfl
theorem Second16X2 : SecondFoldRestoration.x2 (K := WideExact) ⟨63076,by omega⟩ = (word 770270429 0 0 0 0 0 0 0) := by
  unfold SecondFoldRestoration.x2
  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine17X ⟨126152,by omega⟩) = _
  rw [SecondGeometry16X2]
  rfl
theorem Second16Plus0 : (word 1975345432 1146695622 479008772 1100639771 585587547 303595040 1240966522 241083895) + (word 770270429 0 0 0 0 0 0 0) * (word 711672757 1017685782 1834602266 1457962611 1902813214 1225850827 1244661675 1636243487) = (word 2059245269 167635791 1339949035 369645272 1551603458 1655230673 1017919663 261941241) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (548180481817348185) 2059245269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (783893265035036100) 167635791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1413139874955200886) 1339949035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1123025486941569890) 369645272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1465680751240236353) 1551603458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (944236642706889823) 1655230673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (958726083603075097) 1017919663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1260349972921029818) 261941241 2147483647).mpr (by norm_num)
theorem Second16Product0 : (word 0 0 0 0 0 0 0 0) + (word 770270429 0 0 0 0 0 0 0) * (word 711672757 1017685782 1834602266 1457962611 1902813214 1225850827 1244661675 1636243487) = (word 83899837 1168423816 860940263 1416489148 966015911 1351635633 1924436788 20857346) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (548180479842002753) 83899837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (783893263888340478) 1168423816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1413139874476192114) 860940263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1123025485840930119) 1416489148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1465680750654648806) 966015911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (944236642403294783) 1351635633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (958726082362108575) 1924436788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1260349972679945923) 20857346 2147483647).mpr (by norm_num)
theorem Second16Minus0 : (word 1975345432 1146695622 479008772 1100639771 585587547 303595040 1240966522 241083895) - (word 83899837 1168423816 860940263 1416489148 966015911 1351635633 1924436788 20857346) = (word 1891445595 2125755453 1765552156 1831634270 1767055283 1099443054 1464013381 220226549) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-21728194) 2125755453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-381931491) 1765552156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-315849377) 1831634270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-380428364) 1767055283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1048040593) 1099443054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-683470266) 1464013381 2147483647).mpr (by norm_num)
theorem Second16Plus1 : (word 870404891 1483478237 573020962 1543880614 1253324519 1288238180 2051880023 2123269969) + (word 770270429 0 0 0 0 0 0 0) * (word 1846341096 1830618659 1310875686 1323732424 567255296 989021493 45380285 441390877) = (word 966429256 1155413517 1342177762 1472540929 720820505 456551106 1961063537 1169266222) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1422181948966655075) 966429256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1410071421286812948) 1155413517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1009728777593910256) 1342177762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1019631943659570510) 1472540929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (436939981455766503) 720820505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (761814010991568677) 456551106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (34955093646972288) 1961063537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (339990342306746202) 1169266222 2147483647).mpr (by norm_num)
theorem Second16Product1 : (word 0 0 0 0 0 0 0 0) + (word 770270429 0 0 0 0 0 0 0) * (word 1846341096 1830618659 1310875686 1323732424 567255296 989021493 45380285 441390877) = (word 96024365 1819418927 769156800 2076143962 1614979633 1315796573 2056667161 1193479900) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1422181948096250184) 96024365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1410071419803334711) 1819418927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1009728777020889294) 769156800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1019631942115689896) 2076143962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (436939980202441984) 1614979633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (761814009703330497) 1315796573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (34955091595092265) 2056667161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (339990340183476233) 1193479900 2147483647).mpr (by norm_num)
theorem Second16Minus1 : (word 870404891 1483478237 573020962 1543880614 1253324519 1288238180 2051880023 2123269969) - (word 96024365 1819418927 769156800 2076143962 1614979633 1315796573 2056667161 1193479900) = (word 774380526 1811542957 1951347809 1615220299 1785828533 2119925254 2142696509 929790069) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-335940690) 1811542957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-196135838) 1951347809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-532263348) 1615220299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-361655114) 1785828533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-27558393) 2119925254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4787138) 2142696509 2147483647).mpr (by norm_num)
theorem Second16Evaluation0 : (word 2059245269 167635791 1339949035 369645272 1551603458 1655230673 1017919663 261941241) + (word 503490833 0 0 0 0 0 0 0) * (word 966429256 1155413517 1342177762 1472540929 720820505 456551106 1961063537 1169266222) = (word 1700509830 1353554502 866253833 739265384 1450590760 900025220 1777289836 222253326) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (486588273198255517) 1700509830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (581740114301425452) 1353554502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (675774200763404781) 866253833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (741410859338449129) 739265384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (362926518057534123) 1450590760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (229869298322241971) 900025220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (987377514827975984) 1777289836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (588714824375484167) 222253326 2147483647).mpr (by norm_num)
theorem Second16EvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 503490833 0 0 0 0 0 0 0) * (word 966429256 1155413517 1342177762 1472540929 720820505 456551106 1961063537 1169266222) = (word 1788748208 1185918711 1673788445 369620112 2046470949 1392278194 759370173 2107795732) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (486588271139010248) 1788748208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (581740114133789661) 1185918711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (675774199423455746) 1673788445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (741410858968803857) 369620112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (362926516505930665) 2046470949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (229869296667011298) 1392278194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (987377513810056321) 759370173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (588714824113542926) 2107795732 2147483647).mpr (by norm_num)
theorem Second16Evaluation1 : (word 2059245269 167635791 1339949035 369645272 1551603458 1655230673 1017919663 261941241) - (word 1788748208 1185918711 1673788445 369620112 2046470949 1392278194 759370173 2107795732) = (word 270497061 1129200727 1813644237 25160 1652616156 262952479 258549490 301629156) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1018282920) 1129200727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-333839410) 1813644237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-494867491) 1652616156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1845854491) 301629156 2147483647).mpr (by norm_num)
theorem Second16Evaluation2 : (word 1891445595 2125755453 1765552156 1831634270 1767055283 1099443054 1464013381 220226549) + (word 1230403144 0 0 0 0 0 0 0) * (word 774380526 1811542957 1951347809 1615220299 1785828533 2119925254 2142696509 929790069) = (word 1128974291 38680470 635526646 1348746577 43716120 1271130426 1375108521 552529147) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (952800235734219339) 1128974291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2228928151909612261) 38680470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2400944480996663652) 635526646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1987372135973854326) 1348746577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2197289043415163035) 43716120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2608362698666041630) 1271130426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2636380522775437677) 1375108521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1144016624377803485) 552529147 2147483647).mpr (by norm_num)
theorem Second16EvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1230403144 0 0 0 0 0 0 0) * (word 774380526 1811542957 1951347809 1615220299 1785828533 2119925254 2142696509 929790069) = (word 1385012343 60408664 1017458137 1664595954 424144484 171687372 2058578787 332302598) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (952800233842773744) 1385012343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2228928149783856808) 60408664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2400944479231111496) 1017458137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1987372134142220056) 1664595954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2197289041648107752) 424144484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2608362697566598576) 171687372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2636380521311424296) 2058578787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1144016624157576936) 332302598 2147483647).mpr (by norm_num)
theorem Second16Evaluation3 : (word 1891445595 2125755453 1765552156 1831634270 1767055283 1099443054 1464013381 220226549) - (word 1385012343 60408664 1017458137 1664595954 424144484 171687372 2058578787 332302598) = (word 506433252 2065346789 748094019 167038316 1342910799 927755682 1552918241 2035407598) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-594565406) 1552918241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-112076049) 2035407598 2147483647).mpr (by norm_num)
theorem Second16Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate
    (SecondFoldRestoration.x0 ⟨63076,by omega⟩) (SecondFoldRestoration.x1 ⟨63076,by omega⟩)
    (SecondFoldRestoration.x2 ⟨63076,by omega⟩) Second16Coefficients = Second16Leaf := by
  rw [Second16X0,Second16X1,Second16X2]
  unfold Second16Coefficients
  rw [radix4_evaluate_normalized]
  rw [Second16Plus0,Second16Plus1]
  have p0 : (word 770270429 0 0 0 0 0 0 0) * (word 711672757 1017685782 1834602266 1457962611 1902813214 1225850827 1244661675 1636243487) = (word 83899837 1168423816 860940263 1416489148 966015911 1351635633 1924436788 20857346) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second16Product0
  have p1 : (word 770270429 0 0 0 0 0 0 0) * (word 1846341096 1830618659 1310875686 1323732424 567255296 989021493 45380285 441390877) = (word 96024365 1819418927 769156800 2076143962 1614979633 1315796573 2056667161 1193479900) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second16Product1
  rw [p0,p1,Second16Minus0,Second16Minus1]
  have ep1 : (word 503490833 0 0 0 0 0 0 0) * (word 966429256 1155413517 1342177762 1472540929 720820505 456551106 1961063537 1169266222) = (word 1788748208 1185918711 1673788445 369620112 2046470949 1392278194 759370173 2107795732) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second16EvalProduct1
  have ep3 : (word 1230403144 0 0 0 0 0 0 0) * (word 774380526 1811542957 1951347809 1615220299 1785828533 2119925254 2142696509 929790069) = (word 1385012343 60408664 1017458137 1664595954 424144484 171687372 2058578787 332302598) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using Second16EvalProduct3
  rw [Second16Evaluation0,Second16Evaluation2,ep1,ep3,Second16Evaluation1,Second16Evaluation3]
  rfl
theorem Second16HornerCell3 : (word 1846341096 1830618659 1310875686 1323732424 567255296 989021493 45380285 441390877) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 0 0 0 0 0 0 0 0) = (word 1846341096 1830618659 1310875686 1323732424 567255296 989021493 45380285 441390877) := by
  rw [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,mul_zero,add_zero]
theorem Second16HornerCell2 : (word 711672757 1017685782 1834602266 1457962611 1902813214 1225850827 1244661675 1636243487) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1846341096 1830618659 1310875686 1323732424 567255296 989021493 45380285 441390877) = (word 1307147728 1301547470 2009995680 1327541556 1355748771 1420852734 403241558 1007976825) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6178206192928274069) 1307147728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13166024197969137483) 1301547470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1579410562500756299) 2009995680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8528666258108373926) 1327541556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6991165015401542470) 1355748771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15768548660541273871) 1420852734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1796640135708221515) 403241558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11808864027974662894) 1007976825 2147483647).mpr (by norm_num)
theorem Second16HornerCell1 : (word 870404891 1483478237 573020962 1543880614 1253324519 1288238180 2051880023 2123269969) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1307147728 1301547470 2009995680 1327541556 1355748771 1420852734 403241558 1007976825) = (word 1826044050 1327435391 1335846828 684485004 207308195 1143839959 518990910 279980295) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9963424852886840112) 1826044050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20387556004678648357) 1327435391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2775904991478848143) 1335846828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12084835735935417700) 684485004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5650344583915150703) 207308195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20902950591568885554) 1143839959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-414363896951904312) 518990910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13058865299833182058) 279980295 2147483647).mpr (by norm_num)
theorem Second16HornerCell0 : (word 1975345432 1146695622 479008772 1100639771 585587547 303595040 1240966522 241083895) + (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) * (word 1826044050 1327435391 1335846828 684485004 207308195 1143839959 518990910 279980295) = (word 183873725 797039291 1907039922 374958336 1072660224 840444974 1184297528 1631332739) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5069677115450070606) 183873725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11726468271389034802) 797039291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (224442627480640496) 1907039922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9009181219414037458) 374958336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2713559106915893692) 1072660224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15949855339862925905) 840444974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (602963072245211848) 1184297528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10006476206192451410) 1631332739 2147483647).mpr (by norm_num)
def Second16Value : WideExact := (word 183873725 797039291 1907039922 374958336 1072660224 840444974 1184297528 1631332739)
attribute [local irreducible] horner word
def Second16Tail4 : List WideExact := []
theorem Second16Horner4 : horner Opening1Point Second16Tail4 = (word 0 0 0 0 0 0 0 0) := by rw [Second16Tail4,horner,word]; rfl
def Second16Tail3 : List WideExact := (word 1846341096 1830618659 1310875686 1323732424 567255296 989021493 45380285 441390877) :: Second16Tail4
theorem Second16Horner3 : horner Opening1Point Second16Tail3 = (word 1846341096 1830618659 1310875686 1323732424 567255296 989021493 45380285 441390877) := by
  rw [Second16Tail3]
  exact horner_step _ _ _ _ _ Second16Horner4 Second16HornerCell3
def Second16Tail2 : List WideExact := (word 711672757 1017685782 1834602266 1457962611 1902813214 1225850827 1244661675 1636243487) :: Second16Tail3
theorem Second16Horner2 : horner Opening1Point Second16Tail2 = (word 1307147728 1301547470 2009995680 1327541556 1355748771 1420852734 403241558 1007976825) := by
  rw [Second16Tail2]
  exact horner_step _ _ _ _ _ Second16Horner3 Second16HornerCell2
def Second16Tail1 : List WideExact := (word 870404891 1483478237 573020962 1543880614 1253324519 1288238180 2051880023 2123269969) :: Second16Tail2
theorem Second16Horner1 : horner Opening1Point Second16Tail1 = (word 1826044050 1327435391 1335846828 684485004 207308195 1143839959 518990910 279980295) := by
  rw [Second16Tail1]
  exact horner_step _ _ _ _ _ Second16Horner2 Second16HornerCell1
def Second16Tail0 : List WideExact := (word 1975345432 1146695622 479008772 1100639771 585587547 303595040 1240966522 241083895) :: Second16Tail1
theorem Second16Horner0 : horner Opening1Point Second16Tail0 = (word 183873725 797039291 1907039922 374958336 1072660224 840444974 1184297528 1631332739) := by
  rw [Second16Tail0]
  exact horner_step _ _ _ _ _ Second16Horner1 Second16HornerCell0
theorem Second16Spine : List.ofFn Second16Coefficients = Second16Tail0 := by rfl
theorem Second16Horner : horner Opening1Point (List.ofFn Second16Coefficients) = Second16Value := by
  rw [Second16Spine,Second16Horner0,Second16Value]
attribute [local irreducible] words
theorem Second16Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point
    (AspisR1.parentIndex (pinnedQueries ⟨16,by omega⟩)) = Second16Value := by
  have hc := second_channels (words pinnedParsed pinnedQueries).final
    (⟨63076,by omega⟩ : Fin 65536) Second16Coefficients
    (Second16Fibre.trans Second16Evaluation.symm)
  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨63076,by omega⟩ = _
  rw [second_curve_horner _ _ _ _ hc,Second16Horner]
#print axioms Second16Selected
#print axioms Second16Packed
#print axioms Second16Decode
#print axioms Second16Fibre
#print axioms Second16X0
#print axioms Second16X1
#print axioms Second16X2
#print axioms Second16Evaluation
#print axioms Second16Horner
#print axioms Second16Actual
end AspisRefine.PinnedArithmetic
