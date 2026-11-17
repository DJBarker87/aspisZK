import AspisPinnedFirst17Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First17Slot0Cell28 : (word 963612614 1179476545 1252277694 1284528634 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 963612614 1179476545 1252277694 1284528634 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First17Slot0Cell27 : (word 1734869244 1519433231 1071417977 1951649294 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 963612614 1179476545 1252277694 1284528634 0 0 0 0) = (word 1267074715 955097354 155972210 1478456536 1821158701 246275983 1674317727 1726801850) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1172407565404832884) 1267074715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9837964454373797872) 955097354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1129234723092316275) 155972210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5664625804972514951) 1478456536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-694917077758747653) 1821158701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7262794152576327155) 246275983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (735635449965514377) 1674317727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5883035749798079497) 1726801850 2147483647).mpr (by norm_num)
theorem First17Slot0Cell26 : (word 628316841 1228335938 776928740 57401117 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1267074715 955097354 155972210 1478456536 1821158701 246275983 1674317727 1726801850) = (word 1613949861 1621726151 1094331949 2002842762 129839892 949412448 238919756 1579003171) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7064276308506337433) 1613949861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22709722010543934481) 1621726151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2374951156856070960) 1094331949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12723434096118432956) 2002842762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-868054070133974980) 129839892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17478737905633786707) 949412448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2099489210942086059) 238919756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10434064110340747540) 1579003171 2147483647).mpr (by norm_num)
theorem First17Slot0Cell25 : (word 95023992 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1613949861 1621726151 1094331949 2002842762 129839892 949412448 238919756 1579003171) = (word 228660556 498802492 1061140286 1888415320 573540556 688997089 1421217943 1499675250) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12493381485113121320) 228660556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18576544847043286269) 498802492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2593360244579326451) 1061140286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11975201242351534636) 1888415320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6928478119544400618) 573540556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15639879980223642345) 688997089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2113730425328171561) 1421217943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11787232457902385024) 1499675250 2147483647).mpr (by norm_num)
theorem First17Slot0Cell24 : (word 551400353 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 228660556 498802492 1061140286 1888415320 573540556 688997089 1421217943 1499675250) = (word 840149496 480144944 1169493149 2068725227 530462323 1123782977 1248758591 543872177) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8838157890442064505) 840149496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21822080852463401046) 480144944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1146382275608930860) 1169493149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10688786204287162642) 2068725227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3954098607898114580) 530462323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14939210112363272282) 1123782977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (157490331591344641) 1248758591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10940762375451576795) 543872177 2147483647).mpr (by norm_num)
theorem First17Slot0Cell23 : (word 629241740 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 840149496 480144944 1169493149 2068725227 530462323 1123782977 1248758591 543872177) = (word 555406222 537124316 1481579875 2007036156 1643307722 1932729971 490386330 1329259440) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4594858636661800261) 555406222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20173701153446762807) 537124316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (486527965196066861) 1481579875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11135756527024775643) 2007036156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-383317630253628032) 1643307722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13918344980648383592) 1932729971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (668285542658359112) 490386330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10946356459468249414) 1329259440 2147483647).mpr (by norm_num)
theorem First17Slot0Cell22 : (word 33726594 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 555406222 537124316 1481579875 2007036156 1643307722 1932729971 490386330 1329259440) = (word 1294639545 1058621482 1951555355 802411233 1989499058 923434348 1938939391 792410136) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10267009896425578511) 1294639545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21650406431865562180) 1058621482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-576944009065935322) 1951555355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14103195894348420859) 802411233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4314648406257122193) 1989499058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15340060245083082336) 923434348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (534196772562414523) 1938939391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13997002806519433292) 792410136 2147483647).mpr (by norm_num)
theorem First17Slot0Cell21 : (word 401165036 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1294639545 1058621482 1951555355 802411233 1989499058 923434348 1938939391 792410136) = (word 1196582604 1877484097 392756391 1630000564 888414162 145752461 1934537545 1024116068) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4046062612533044679) 1196582604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27456280164151297934) 1877484097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6467169186839329901) 392756391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14664971746010919292) 1630000564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5461145625680697803) 888414162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19766820548899523690) 145752461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7634432788689111792) 1934537545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12138545923636672249) 1024116068 2147483647).mpr (by norm_num)
theorem First17Slot0Cell20 : (word 524206374 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1196582604 1877484097 392756391 1630000564 888414162 145752461 1934537545 1024116068) = (word 1355647313 1731485930 2039143154 107612911 830095091 1834680935 650056532 1689752983) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4403517061229811662) 1355647313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23040434891723652602) 1731485930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1267688957112181291) 2039143154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12637203335781896183) 107612911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-610030771773061514) 830095091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18098703576275876958) 1834680935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1406825941630646745) 650056532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9992095639990794623) 1689752983 2147483647).mpr (by norm_num)
theorem First17Slot0Cell19 : (word 122191362 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1355647313 1731485930 2039143154 107612911 830095091 1834680935 650056532 1689752983) = (word 220850682 892255502 1948038698 1910813980 2109004959 22480907 1163823994 2000537432) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4403301618215206665) 220850682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21742054413061072499) 892255502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (105001262112743932) 1948038698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13802697361975846108) 1910813980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2786623523969498294) 2109004959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18599707349632952691) 22480907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3354564855167380877) 1163823994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11937519982564907260) 2000537432 2147483647).mpr (by norm_num)
theorem First17Slot0Cell18 : (word 1543498072 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 220850682 892255502 1948038698 1910813980 2109004959 22480907 1163823994 2000537432) = (word 2082224610 1285919414 1028482271 38265482 897160209 1827796184 1876311046 917097442) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7770412164312444088) 2082224610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27259353265282496500) 1285919414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2797822808944913108) 1028482271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13235285300997883600) 38265482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3376004464402134933) 897160209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17893972033076306769) 1827796184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4098795315410406087) 1876311046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13435105835584037049) 917097442 2147483647).mpr (by norm_num)
theorem First17Slot0Cell17 : (word 1555704644 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2082224610 1285919414 1028482271 38265482 897160209 1827796184 1876311046 917097442) = (word 723536527 949032504 2132955231 2102423058 210640890 520801077 1431144199 1157552706) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2020906782566179465) 723536527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22563251345834347288) 949032504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3015005330283391392) 2132955231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14082148625320034031) 2102423058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4168530414922297170) 210640890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19572406584821447427) 520801077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4596330472400396954) 1431144199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10256031934557019351) 1157552706 2147483647).mpr (by norm_num)
theorem First17Slot0Cell16 : (word 1086402525 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 723536527 949032504 2132955231 2102423058 210640890 520801077 1431144199 1157552706) = (word 1828356076 2120847304 1221286955 1200188054 110755976 1635964075 491101055 1948177181) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5045376805183942944) 1828356076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25511812203973524403) 2120847304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (637317933698838938) 1221286955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11854830432447088548) 1200188054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2055217905349086176) 110755976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17280147114091085866) 1635964075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2045723004574228231) 491101055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12532245817404677315) 1948177181 2147483647).mpr (by norm_num)
theorem First17Slot0Cell15 : (word 1020945615 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1828356076 2120847304 1221286955 1200188054 110755976 1635964075 491101055 1948177181) = (word 1902654006 1638674957 1972855836 415217173 204206020 74726846 2121584873 1398895270) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11950493240905855284) 1902654006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20895577267091288168) 1638674957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3290731091749670630) 1972855836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14151974812476760537) 415217173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7129244493466024970) 204206020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19073392031898248123) 74726846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1296494379469310348) 2121584873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12636047602176552435) 1398895270 2147483647).mpr (by norm_num)
theorem First17Slot0Cell14 : (word 397543496 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1902654006 1638674957 1972855836 415217173 204206020 74726846 2121584873 1398895270) = (word 1800145037 34468582 742569454 1168080141 354471313 88545880 325370776 1605124078) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2688788716996725342) 1800145037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26651943591855816678) 34468582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4155735100147527633) 742569454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12040433423935803451) 1168080141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3047891141455789024) 354471313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20910362076270431049) 88545880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6044359431538409941) 325370776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10047632719523579514) 1605124078 2147483647).mpr (by norm_num)
theorem First17Slot0Cell13 : (word 1500641773 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1800145037 34468582 742569454 1168080141 354471313 88545880 325370776 1605124078) = (word 1811777707 452945796 1218554575 1026682673 1459534160 1657927549 2089960430 1835512502) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7094982315836020140) 1811777707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13358875585900110431) 452945796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1241619243551387280) 1218554575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6840282537572879804) 1026682673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1900038092115718535) 1459534160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10624112569183443788) 1657927549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (570461318322906327) 2089960430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7355253976687802794) 1835512502 2147483647).mpr (by norm_num)
theorem First17Slot0Cell12 : (word 1557579884 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1811777707 452945796 1218554575 1026682673 1459534160 1657927549 2089960430 1835512502) = (word 1598811309 1128982813 1088319941 1461966226 1763511276 1493886600 1342315374 669820690) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3975058062256871123) 1598811309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28360930696496046254) 1128982813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2881628244512292487) 1088319941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15803892644376898638) 1461966226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1737532115075146603) 1763511276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21913945127244461194) 1493886600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4205034728212629969) 1342315374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13536046712878612870) 669820690 2147483647).mpr (by norm_num)
theorem First17Slot0Cell11 : (word 959982211 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1598811309 1128982813 1088319941 1461966226 1763511276 1493886600 1342315374 669820690) = (word 81833105 511092157 1265752164 956540109 1038289516 1149143983 206847256 1000126350) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1963770146801444440) 81833105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23193995216250168882) 511092157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3386259452598748756) 1265752164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14947504301778615515) 956540109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2237651480591438359) 1038289516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17879347821232923505) 1149143983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3415507124397513171) 206847256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12379314969706259659) 1000126350 2147483647).mpr (by norm_num)
theorem First17Slot0Cell10 : (word 1602476700 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 81833105 511092157 1265752164 956540109 1038289516 1149143983 206847256 1000126350) = (word 1913476136 1311944466 1591055893 559078099 926756044 373394737 1890615098 138674535) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6118846239625553757) 1913476136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13892864895429898504) 1311944466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-492848210507498558) 1591055893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8645614205256077873) 559078099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3441698851729970549) 926756044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9770011880005660954) 373394737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1011369109903788425) 1890615098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8738436567694683616) 138674535 2147483647).mpr (by norm_num)
theorem First17Slot0Cell9 : (word 2118646835 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1913476136 1311944466 1591055893 559078099 926756044 373394737 1890615098 138674535) = (word 1508899839 1923925713 827482057 137678180 2105366686 473251622 1946681526 2016916294) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (7754865749951404382) 1508899839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22312265080329378061) 1923925713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6658765573725421507) 827482057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11474552105175954609) 137678180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7523630213292014843) 2105366686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17030667645529297703) 473251622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6867627046918067170) 1946681526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8723535427507011780) 2016916294 2147483647).mpr (by norm_num)
theorem First17Slot0Cell8 : (word 2101541778 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1508899839 1923925713 827482057 137678180 2105366686 473251622 1946681526 2016916294) = (word 1145535755 2071392762 487644578 68059877 782415917 811171216 1856094472 391180230) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2216499397992338953) 1145535755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26249822066901695942) 2071392762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3996152504150032018) 487644578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14903933923571773697) 68059877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (818367681776049673) 782415917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21771040464347394467) 811171216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5694182486072239981) 1856094472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10816461948034046489) 391180230 2147483647).mpr (by norm_num)
theorem First17Slot0Cell7 : (word 605912285 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1145535755 2071392762 487644578 68059877 782415917 811171216 1856094472 391180230) = (word 731324881 1171193909 69390346 1656058501 1121713806 975021037 1543227605 1089384309) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2879906909310691754) 731324881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18384296706419898187) 1171193909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2177280566787067330) 69390346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11263364583413673392) 1656058501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2917683045427354627) 1121713806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16051470233199252902) 975021037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3567397258959251205) 1543227605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7109331898955716624) 1089384309 2147483647).mpr (by norm_num)
theorem First17Slot0Cell6 : (word 532824462 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 731324881 1171193909 69390346 1656058501 1121713806 975021037 1543227605 1089384309) = (word 1061243844 2030103294 929322530 325455491 765085183 432295646 1578656959 694992616) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7743475996628746097) 1061243844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19966795999666523298) 2030103294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-636707932375848162) 929322530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12303838415704950477) 325455491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2373255059527351346) 765085183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15567358273944261405) 432295646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-290184002589538720) 1578656959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10142439790153982053) 694992616 2147483647).mpr (by norm_num)
theorem First17Slot0Cell5 : (word 358992020 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1061243844 2030103294 929322530 325455491 765085183 432295646 1578656959 694992616) = (word 590169991 1568846355 54156034 1836787667 429386465 40090134 1860603505 56872755) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1276617159727799921) 590169991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19321033143120461698) 1568846355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2245440976173107626) 54156034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10904280340433704301) 1836787667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1427515554779418422) 429386465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16034690673367475622) 40090134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3701747117587959721) 1860603505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7802318039664623963) 56872755 2147483647).mpr (by norm_num)
theorem First17Slot0Cell4 : (word 1897498955 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 590169991 1568846355 54156034 1836787667 429386465 40090134 1860603505 56872755) = (word 1371259711 524343059 145967264 1398365951 1177907185 2022286515 216194969 93524551) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1972221365541323516) 1371259711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17713992788822415842) 524343059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (636995726324607014) 145967264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9540889332391954021) 1398365951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (583907741169386995) 1177907185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13091255462415740346) 2022286515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (158507743886220209) 216194969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7396714602052337866) 93524551 2147483647).mpr (by norm_num)
theorem First17Slot0Cell3 : (word 498616169 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1371259711 524343059 145967264 1398365951 1177907185 2022286515 216194969 93524551) = (word 1539559421 1102961856 2099871888 1909694494 1623549265 1780884943 1350961048 26697163) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5102069832587660555) 1539559421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11037815358963677073) 1102961856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (95382238480549193) 2099871888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10600694541585033490) 1909694494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-63342665654634251) 1623549265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9642255899557219455) 1780884943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-814718772066454423) 1350961048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8802407951500738303) 26697163 2147483647).mpr (by norm_num)
theorem First17Slot0Cell2 : (word 1991455636 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1539559421 1102961856 2099871888 1909694494 1623549265 1780884943 1350961048 26697163) = (word 1795368746 1842506097 799221171 909247877 1649119695 191725954 424562583 607861947) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1555504484142457086) 1795368746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26146567711440494545) 1842506097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4648944108882782624) 799221171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16072180352824266689) 909247877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4258970861225493233) 1649119695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18620931446081574018) 191725954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4831710510354461022) 424562583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14291557994139196459) 607861947 2147483647).mpr (by norm_num)
theorem First17Slot0Cell1 : (word 1343186871 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1795368746 1842506097 799221171 909247877 1649119695 191725954 424562583 607861947) = (word 330467371 430612326 401820987 957547087 1375987031 1659705092 1403570366 1346906941) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1074576635962467409) 330467371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15633019626559067735) 430612326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4102904270491380182) 401820987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10877373138256699347) 957547087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1140647085920164961) 1375987031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13392956086012766670) 1659705092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3294883969869625783) 1403570366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8291241769637993040) 1346906941 2147483647).mpr (by norm_num)
theorem First17Slot0Cell0 : (word 1892452958 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 330467371 430612326 401820987 957547087 1375987031 1659705092 1403570366 1346906941) = (word 1801790623 1437372232 873517308 8911913 1006426543 712969626 571730468 1082018886) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6999168931321005376) 1801790623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19137971638234847143) 1437372232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-666571849344149474) 873517308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11876585037600376273) 8911913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2024017071596479669) 1006426543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14549433472015604807) 712969626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (899275553895230832) 571730468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10098409256869218518) 1082018886 2147483647).mpr (by norm_num)
def First17Slot0Tail29 : List WideExact := []
theorem First17Slot0Horner29 : horner PinnedGamma First17Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First17Slot0Tail28 : List WideExact := (word 963612614 1179476545 1252277694 1284528634 0 0 0 0) :: First17Slot0Tail29
theorem First17Slot0Horner28 : horner PinnedGamma First17Slot0Tail28 = (word 963612614 1179476545 1252277694 1284528634 0 0 0 0) := by
  rw [First17Slot0Tail28]
  exact horner_step _ _ _ _ _ First17Slot0Horner29 First17Slot0Cell28
def First17Slot0Tail27 : List WideExact := (word 1734869244 1519433231 1071417977 1951649294 0 0 0 0) :: First17Slot0Tail28
theorem First17Slot0Horner27 : horner PinnedGamma First17Slot0Tail27 = (word 1267074715 955097354 155972210 1478456536 1821158701 246275983 1674317727 1726801850) := by
  rw [First17Slot0Tail27]
  exact horner_step _ _ _ _ _ First17Slot0Horner28 First17Slot0Cell27
def First17Slot0Tail26 : List WideExact := (word 628316841 1228335938 776928740 57401117 0 0 0 0) :: First17Slot0Tail27
theorem First17Slot0Horner26 : horner PinnedGamma First17Slot0Tail26 = (word 1613949861 1621726151 1094331949 2002842762 129839892 949412448 238919756 1579003171) := by
  rw [First17Slot0Tail26]
  exact horner_step _ _ _ _ _ First17Slot0Horner27 First17Slot0Cell26
def First17Slot0Tail25 : List WideExact := (word 95023992 0 0 0 0 0 0 0) :: First17Slot0Tail26
theorem First17Slot0Horner25 : horner PinnedGamma First17Slot0Tail25 = (word 228660556 498802492 1061140286 1888415320 573540556 688997089 1421217943 1499675250) := by
  rw [First17Slot0Tail25]
  exact horner_step _ _ _ _ _ First17Slot0Horner26 First17Slot0Cell25
def First17Slot0Tail24 : List WideExact := (word 551400353 0 0 0 0 0 0 0) :: First17Slot0Tail25
theorem First17Slot0Horner24 : horner PinnedGamma First17Slot0Tail24 = (word 840149496 480144944 1169493149 2068725227 530462323 1123782977 1248758591 543872177) := by
  rw [First17Slot0Tail24]
  exact horner_step _ _ _ _ _ First17Slot0Horner25 First17Slot0Cell24
def First17Slot0Tail23 : List WideExact := (word 629241740 0 0 0 0 0 0 0) :: First17Slot0Tail24
theorem First17Slot0Horner23 : horner PinnedGamma First17Slot0Tail23 = (word 555406222 537124316 1481579875 2007036156 1643307722 1932729971 490386330 1329259440) := by
  rw [First17Slot0Tail23]
  exact horner_step _ _ _ _ _ First17Slot0Horner24 First17Slot0Cell23
def First17Slot0Tail22 : List WideExact := (word 33726594 0 0 0 0 0 0 0) :: First17Slot0Tail23
theorem First17Slot0Horner22 : horner PinnedGamma First17Slot0Tail22 = (word 1294639545 1058621482 1951555355 802411233 1989499058 923434348 1938939391 792410136) := by
  rw [First17Slot0Tail22]
  exact horner_step _ _ _ _ _ First17Slot0Horner23 First17Slot0Cell22
def First17Slot0Tail21 : List WideExact := (word 401165036 0 0 0 0 0 0 0) :: First17Slot0Tail22
theorem First17Slot0Horner21 : horner PinnedGamma First17Slot0Tail21 = (word 1196582604 1877484097 392756391 1630000564 888414162 145752461 1934537545 1024116068) := by
  rw [First17Slot0Tail21]
  exact horner_step _ _ _ _ _ First17Slot0Horner22 First17Slot0Cell21
def First17Slot0Tail20 : List WideExact := (word 524206374 0 0 0 0 0 0 0) :: First17Slot0Tail21
theorem First17Slot0Horner20 : horner PinnedGamma First17Slot0Tail20 = (word 1355647313 1731485930 2039143154 107612911 830095091 1834680935 650056532 1689752983) := by
  rw [First17Slot0Tail20]
  exact horner_step _ _ _ _ _ First17Slot0Horner21 First17Slot0Cell20
def First17Slot0Tail19 : List WideExact := (word 122191362 0 0 0 0 0 0 0) :: First17Slot0Tail20
theorem First17Slot0Horner19 : horner PinnedGamma First17Slot0Tail19 = (word 220850682 892255502 1948038698 1910813980 2109004959 22480907 1163823994 2000537432) := by
  rw [First17Slot0Tail19]
  exact horner_step _ _ _ _ _ First17Slot0Horner20 First17Slot0Cell19
def First17Slot0Tail18 : List WideExact := (word 1543498072 0 0 0 0 0 0 0) :: First17Slot0Tail19
theorem First17Slot0Horner18 : horner PinnedGamma First17Slot0Tail18 = (word 2082224610 1285919414 1028482271 38265482 897160209 1827796184 1876311046 917097442) := by
  rw [First17Slot0Tail18]
  exact horner_step _ _ _ _ _ First17Slot0Horner19 First17Slot0Cell18
def First17Slot0Tail17 : List WideExact := (word 1555704644 0 0 0 0 0 0 0) :: First17Slot0Tail18
theorem First17Slot0Horner17 : horner PinnedGamma First17Slot0Tail17 = (word 723536527 949032504 2132955231 2102423058 210640890 520801077 1431144199 1157552706) := by
  rw [First17Slot0Tail17]
  exact horner_step _ _ _ _ _ First17Slot0Horner18 First17Slot0Cell17
def First17Slot0Tail16 : List WideExact := (word 1086402525 0 0 0 0 0 0 0) :: First17Slot0Tail17
theorem First17Slot0Horner16 : horner PinnedGamma First17Slot0Tail16 = (word 1828356076 2120847304 1221286955 1200188054 110755976 1635964075 491101055 1948177181) := by
  rw [First17Slot0Tail16]
  exact horner_step _ _ _ _ _ First17Slot0Horner17 First17Slot0Cell16
def First17Slot0Tail15 : List WideExact := (word 1020945615 0 0 0 0 0 0 0) :: First17Slot0Tail16
theorem First17Slot0Horner15 : horner PinnedGamma First17Slot0Tail15 = (word 1902654006 1638674957 1972855836 415217173 204206020 74726846 2121584873 1398895270) := by
  rw [First17Slot0Tail15]
  exact horner_step _ _ _ _ _ First17Slot0Horner16 First17Slot0Cell15
def First17Slot0Tail14 : List WideExact := (word 397543496 0 0 0 0 0 0 0) :: First17Slot0Tail15
theorem First17Slot0Horner14 : horner PinnedGamma First17Slot0Tail14 = (word 1800145037 34468582 742569454 1168080141 354471313 88545880 325370776 1605124078) := by
  rw [First17Slot0Tail14]
  exact horner_step _ _ _ _ _ First17Slot0Horner15 First17Slot0Cell14
def First17Slot0Tail13 : List WideExact := (word 1500641773 0 0 0 0 0 0 0) :: First17Slot0Tail14
theorem First17Slot0Horner13 : horner PinnedGamma First17Slot0Tail13 = (word 1811777707 452945796 1218554575 1026682673 1459534160 1657927549 2089960430 1835512502) := by
  rw [First17Slot0Tail13]
  exact horner_step _ _ _ _ _ First17Slot0Horner14 First17Slot0Cell13
def First17Slot0Tail12 : List WideExact := (word 1557579884 0 0 0 0 0 0 0) :: First17Slot0Tail13
theorem First17Slot0Horner12 : horner PinnedGamma First17Slot0Tail12 = (word 1598811309 1128982813 1088319941 1461966226 1763511276 1493886600 1342315374 669820690) := by
  rw [First17Slot0Tail12]
  exact horner_step _ _ _ _ _ First17Slot0Horner13 First17Slot0Cell12
def First17Slot0Tail11 : List WideExact := (word 959982211 0 0 0 0 0 0 0) :: First17Slot0Tail12
theorem First17Slot0Horner11 : horner PinnedGamma First17Slot0Tail11 = (word 81833105 511092157 1265752164 956540109 1038289516 1149143983 206847256 1000126350) := by
  rw [First17Slot0Tail11]
  exact horner_step _ _ _ _ _ First17Slot0Horner12 First17Slot0Cell11
def First17Slot0Tail10 : List WideExact := (word 1602476700 0 0 0 0 0 0 0) :: First17Slot0Tail11
theorem First17Slot0Horner10 : horner PinnedGamma First17Slot0Tail10 = (word 1913476136 1311944466 1591055893 559078099 926756044 373394737 1890615098 138674535) := by
  rw [First17Slot0Tail10]
  exact horner_step _ _ _ _ _ First17Slot0Horner11 First17Slot0Cell10
def First17Slot0Tail9 : List WideExact := (word 2118646835 0 0 0 0 0 0 0) :: First17Slot0Tail10
theorem First17Slot0Horner9 : horner PinnedGamma First17Slot0Tail9 = (word 1508899839 1923925713 827482057 137678180 2105366686 473251622 1946681526 2016916294) := by
  rw [First17Slot0Tail9]
  exact horner_step _ _ _ _ _ First17Slot0Horner10 First17Slot0Cell9
def First17Slot0Tail8 : List WideExact := (word 2101541778 0 0 0 0 0 0 0) :: First17Slot0Tail9
theorem First17Slot0Horner8 : horner PinnedGamma First17Slot0Tail8 = (word 1145535755 2071392762 487644578 68059877 782415917 811171216 1856094472 391180230) := by
  rw [First17Slot0Tail8]
  exact horner_step _ _ _ _ _ First17Slot0Horner9 First17Slot0Cell8
def First17Slot0Tail7 : List WideExact := (word 605912285 0 0 0 0 0 0 0) :: First17Slot0Tail8
theorem First17Slot0Horner7 : horner PinnedGamma First17Slot0Tail7 = (word 731324881 1171193909 69390346 1656058501 1121713806 975021037 1543227605 1089384309) := by
  rw [First17Slot0Tail7]
  exact horner_step _ _ _ _ _ First17Slot0Horner8 First17Slot0Cell7
def First17Slot0Tail6 : List WideExact := (word 532824462 0 0 0 0 0 0 0) :: First17Slot0Tail7
theorem First17Slot0Horner6 : horner PinnedGamma First17Slot0Tail6 = (word 1061243844 2030103294 929322530 325455491 765085183 432295646 1578656959 694992616) := by
  rw [First17Slot0Tail6]
  exact horner_step _ _ _ _ _ First17Slot0Horner7 First17Slot0Cell6
def First17Slot0Tail5 : List WideExact := (word 358992020 0 0 0 0 0 0 0) :: First17Slot0Tail6
theorem First17Slot0Horner5 : horner PinnedGamma First17Slot0Tail5 = (word 590169991 1568846355 54156034 1836787667 429386465 40090134 1860603505 56872755) := by
  rw [First17Slot0Tail5]
  exact horner_step _ _ _ _ _ First17Slot0Horner6 First17Slot0Cell5
def First17Slot0Tail4 : List WideExact := (word 1897498955 0 0 0 0 0 0 0) :: First17Slot0Tail5
theorem First17Slot0Horner4 : horner PinnedGamma First17Slot0Tail4 = (word 1371259711 524343059 145967264 1398365951 1177907185 2022286515 216194969 93524551) := by
  rw [First17Slot0Tail4]
  exact horner_step _ _ _ _ _ First17Slot0Horner5 First17Slot0Cell4
def First17Slot0Tail3 : List WideExact := (word 498616169 0 0 0 0 0 0 0) :: First17Slot0Tail4
theorem First17Slot0Horner3 : horner PinnedGamma First17Slot0Tail3 = (word 1539559421 1102961856 2099871888 1909694494 1623549265 1780884943 1350961048 26697163) := by
  rw [First17Slot0Tail3]
  exact horner_step _ _ _ _ _ First17Slot0Horner4 First17Slot0Cell3
def First17Slot0Tail2 : List WideExact := (word 1991455636 0 0 0 0 0 0 0) :: First17Slot0Tail3
theorem First17Slot0Horner2 : horner PinnedGamma First17Slot0Tail2 = (word 1795368746 1842506097 799221171 909247877 1649119695 191725954 424562583 607861947) := by
  rw [First17Slot0Tail2]
  exact horner_step _ _ _ _ _ First17Slot0Horner3 First17Slot0Cell2
def First17Slot0Tail1 : List WideExact := (word 1343186871 0 0 0 0 0 0 0) :: First17Slot0Tail2
theorem First17Slot0Horner1 : horner PinnedGamma First17Slot0Tail1 = (word 330467371 430612326 401820987 957547087 1375987031 1659705092 1403570366 1346906941) := by
  rw [First17Slot0Tail1]
  exact horner_step _ _ _ _ _ First17Slot0Horner2 First17Slot0Cell1
def First17Slot0Tail0 : List WideExact := (word 1892452958 0 0 0 0 0 0 0) :: First17Slot0Tail1
theorem First17Slot0Horner0 : horner PinnedGamma First17Slot0Tail0 = (word 1801790623 1437372232 873517308 8911913 1006426543 712969626 571730468 1082018886) := by
  rw [First17Slot0Tail0]
  exact horner_step _ _ _ _ _ First17Slot0Horner1 First17Slot0Cell0
theorem First17Slot0Spine : List.ofFn First17Slot0 = First17Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First17Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨58591,by omega⟩ : Fin 262144) 0) = (word 1801790623 1437372232 873517308 8911913 1006426543 712969626 571730468 1082018886) := by
  rw [first_batched_horner,First17Word0,First17Slot0Spine,First17Slot0Horner0]
#print axioms First17Slot0Actual
end AspisRefine.PinnedArithmetic
