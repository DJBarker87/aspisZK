import AspisPinnedFirst13Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First13Slot0Cell28 : (word 1743508587 487255716 1257033544 596899425 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1743508587 487255716 1257033544 596899425 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First13Slot0Cell27 : (word 1853994964 615806204 1113341835 1404559592 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1743508587 487255716 1257033544 596899425 0 0 0 0) = (word 741673400 1777678397 1382886356 1312872914 352057136 647965935 1584685709 775428119) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2894820210439363182) 741673400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7941100436940672688) 1777678397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3637723963803932284) 1382886356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4296165473076298329) 1312872914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3110635478985314870) 352057136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6373390068731184110) 647965935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2699876063181577370) 1584685709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4326376680506742464) 775428119 2147483647).mpr (by norm_num)
theorem First13Slot0Cell26 : (word 1799247808 1920335936 793602073 1004863381 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 741673400 1777678397 1382886356 1312872914 352057136 647965935 1584685709 775428119) = (word 2047804980 492507892 2032498605 846079135 1099341051 200245195 565664811 1949052725) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2468138792803879803) 2047804980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22386190945020518098) 492507892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (422090904295068876) 2032498605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11840868163435083493) 846079135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1006710592113231646) 1099341051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16910883285906780743) 200245195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2036041635119524354) 565664811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10298537102795910487) 1949052725 2147483647).mpr (by norm_num)
theorem First13Slot0Cell25 : (word 148231191 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2047804980 492507892 2032498605 846079135 1099341051 200245195 565664811 1949052725) = (word 510807206 1620455762 2091259519 84479385 350704668 786222757 1021717371 2143325376) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3575352975147747884) 510807206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21358762723494792765) 1620455762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4322334887818169635) 2091259519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10611630763440923053) 84479385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31225400420562288) 350704668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16169515656739388670) 786222757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4847856491305636836) 1021717371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10699215731423841460) 2143325376 2147483647).mpr (by norm_num)
theorem First13Slot0Cell24 : (word 1773544075 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 510807206 1620455762 2091259519 84479385 350704668 786222757 1021717371 2143325376) = (word 1615011028 1312097449 1062372514 1326511583 328376828 1557715736 318044809 236840678) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5446883572244706218) 1615011028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22220926097630156681) 1312097449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-798271160742931605) 1062372514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11028964030742230313) 1326511583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4709794240156419122) 328376828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17617049989993738196) 1557715736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3225901887042326831) 318044809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10298332649903085805) 236840678 2147483647).mpr (by norm_num)
theorem First13Slot0Cell23 : (word 1752331554 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1615011028 1312097449 1062372514 1326511583 328376828 1557715736 318044809 236840678) = (word 22961347 1788265420 1871502251 1533513261 1538684643 1337095308 455394343 533397570) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3607638796687889022) 22961347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14377722748703532662) 1788265420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-44468758050712609) 1871502251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10836098619101442459) 1533513261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-779833935120333682) 1538684643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12380690983074945749) 1337095308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (48263149233493503) 455394343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9517828110232241094) 533397570 2147483647).mpr (by norm_num)
theorem First13Slot0Cell22 : (word 1407939817 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 22961347 1788265420 1871502251 1533513261 1538684643 1337095308 455394343 533397570) = (word 91978538 1333556984 538054556 279809468 1269632889 42067868 1511324760 1247863300) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4620653106886397387) 91978538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20178036288071328963) 1333556984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (330255338742183078) 538054556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13103396749097849315) 279809468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3148227919486218060) 1269632889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14314669096618299442) 42067868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2127710394331345327) 1511324760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12107032984320163149) 1247863300 2147483647).mpr (by norm_num)
theorem First13Slot0Cell21 : (word 2050333742 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 91978538 1333556984 538054556 279809468 1269632889 42067868 1511324760 1247863300) = (word 2079253616 151692912 1650331012 2045668929 1212347675 1297830637 1595695976 395312098) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2114764234035219923) 2079253616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17546484618692616405) 151692912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1464264185226056827) 1650331012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8913624306236740119) 2045668929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-837571178632429003) 1212347675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13378866774007923206) 1297830637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3192474641054596573) 1595695976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6679752020442316220) 395312098 2147483647).mpr (by norm_num)
theorem First13Slot0Cell20 : (word 221722859 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2079253616 151692912 1650331012 2045668929 1212347675 1297830637 1595695976 395312098) = (word 1481524086 729229033 853887949 1334137542 492789316 129540216 1731937084 937174427) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (671169322129641876) 1481524086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25101742988937169506) 729229033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5221895950002650726) 853887949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13946978324408046843) 1334137542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5321408175032532270) 492789316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17617032439329199392) 129540216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4309231801238312000) 1731937084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12968683653174926196) 937174427 2147483647).mpr (by norm_num)
theorem First13Slot0Cell19 : (word 1205525631 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1481524086 729229033 853887949 1334137542 492789316 129540216 1731937084 937174427) = (word 1498497004 95004048 1673974076 1195839707 1578332082 380692057 880980728 524103132) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1345197803820321670) 1498497004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20667397430017717407) 95004048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2826460227725138952) 1673974076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9933018319270754760) 1195839707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2003947673416402973) 1578332082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15372283681192689974) 380692057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2700056479021507800) 880980728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8712409173652654563) 524103132 2147483647).mpr (by norm_num)
theorem First13Slot0Cell18 : (word 735844747 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1498497004 95004048 1673974076 1195839707 1578332082 380692057 880980728 524103132) = (word 1753819138 1556306890 1761862706 848523334 1585286551 2084789953 1300149668 521578027) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2304853601900572603) 1753819138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18897522975345500603) 1556306890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6332829270598905563) 1761862706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9824764276016040488) 848523334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4785430974054466907) 1585286551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12648507148363518534) 2084789953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5625022366642767247) 1300149668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9354814235041903154) 521578027 2147483647).mpr (by norm_num)
theorem First13Slot0Cell17 : (word 1299411634 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1753819138 1556306890 1761862706 848523334 1585286551 2084789953 1300149668 521578027) = (word 1421115705 936822630 2022470630 1537498660 1614009694 638685855 163859956 1684277701) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1119019065191785831) 1421115705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24513117880415852981) 936822630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3619296984941710601) 2022470630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16235609423119346849) 1537498660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3230620459666564348) 1614009694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19642400863770766227) 638685855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4911211900893924235) 163859956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13119816131294405438) 1684277701 2147483647).mpr (by norm_num)
theorem First13Slot0Cell16 : (word 1692821291 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1421115705 936822630 2022470630 1537498660 1614009694 638685855 163859956 1684277701) = (word 2007786218 1715774577 1326976768 502275231 381884290 957771929 1822711552 878616325) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7090167663745888570) 2007786218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21568133823597761932) 1715774577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2677883382247230849) 1326976768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12492996220835334366) 502275231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2783256982155210120) 381884290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15813220876896092000) 957771929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3206241931309262567) 1822711552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12621572309892527289) 878616325 2147483647).mpr (by norm_num)
theorem First13Slot0Cell15 : (word 1410170466 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2007786218 1715774577 1326976768 502275231 381884290 957771929 1822711552 878616325) = (word 508700901 231885896 1495744424 648074708 1504458390 456203353 784078057 1571627860) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1607858854269395629) 508700901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23131050503182371969) 231885896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2823819780438805862) 1495744424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12902500562674847236) 648074708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2931943651486171175) 1504458390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19372047429938605909) 456203353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4145139226896177300) 784078057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9956900766605187670) 1571627860 2147483647).mpr (by norm_num)
theorem First13Slot0Cell14 : (word 2109647323 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 508700901 231885896 1495744424 648074708 1504458390 456203353 784078057 1571627860) = (word 1424660533 725522837 696695311 1321723678 372656706 828478089 1538501090 215371895) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3563088546949505914) 1424660533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18437711275031971874) 725522837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2732786629288467491) 696695311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9175298379060444310) 1321723678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-771702141564645305) 372656706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12723725847777382409) 828478089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4105818576588247398) 1538501090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9028142101845606820) 215371895 2147483647).mpr (by norm_num)
theorem First13Slot0Cell13 : (word 1751651482 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1424660533 725522837 696695311 1321723678 372656706 828478089 1538501090 215371895) = (word 1782530506 1888958157 136557322 1494808777 272280512 957919040 645207127 1695013197) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (229784980406831449) 1782530506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17716068371786562086) 1888958157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2175346169419591528) 136557322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9923149290034479455) 1494808777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3033038171660854132) 272280512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13490879870735366070) 957919040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1874525432295835249) 645207127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8286448975180535403) 1695013197 2147483647).mpr (by norm_num)
theorem First13Slot0Cell12 : (word 382588397 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1782530506 1888958157 136557322 1494808777 272280512 957919040 645207127 1695013197) = (word 251714541 1859224445 277352283 1699196545 192751990 178834284 572651789 104843657) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12432706561584624274) 251714541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17204306631229018117) 1859224445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2947725133364008924) 277352283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12062701148406614254) 1699196545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6390452044509213179) 192751990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16191919223444752875) 178834284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2594303997558678391) 572651789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10175786334393760259) 104843657 2147483647).mpr (by norm_num)
theorem First13Slot0Cell11 : (word 1069284739 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 251714541 1859224445 277352283 1699196545 192751990 178834284 572651789 104843657) = (word 1848519456 141191976 225827136 1447293646 1629321565 1836912674 621063339 258715113) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5668749734751957291) 1848519456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11489096550211615300) 141191976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1838326635322150420) 225827136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7571941127890801184) 1447293646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3772709229449433221) 1629321565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9020125186235643903) 1836912674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1882557797258424997) 621063339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6493911830626150681) 258715113 2147483647).mpr (by norm_num)
theorem First13Slot0Cell10 : (word 1428389325 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1848519456 141191976 225827136 1447293646 1629321565 1836912674 621063339 258715113) = (word 418055554 2125548287 495085853 11589745 1991289994 1084007584 85708295 1307442581) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3161545237379471668) 418055554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14373187319412926351) 2125548287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2650690760213536437) 495085853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11696405528917631671) 11589745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2681850276981308238) 1991289994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11707364501965426853) 1084007584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1120922367875296286) 85708295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9646775244059150241) 1307442581 2147483647).mpr (by norm_num)
theorem First13Slot0Cell9 : (word 325081576 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 418055554 2125548287 495085853 11589745 1991289994 1084007584 85708295 1307442581) = (word 744643844 1450581792 1843708332 846851750 208446477 1797539736 1373944964 2128285302) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6415653408799960425) 744643844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13147377234686534462) 1450581792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-237915319803363553) 1843708332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11099236021679234542) 846851750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4488344328585855276) 208446477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12427727199744030592) 1797539736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1615231948178838200) 1373944964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8013989620715633730) 2128285302 2147483647).mpr (by norm_num)
theorem First13Slot0Cell8 : (word 137658406 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 744643844 1450581792 1843708332 846851750 208446477 1797539736 1373944964 2128285302) = (word 1359131554 1171583531 215408146 1070374756 979884280 1330800845 116476262 1625788071) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9028128266181449397) 1359131554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25705732001425439751) 1171583531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2745537606735686173) 215408146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14215313282079571751) 1070374756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5638981295831041997) 979884280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20460789210691650054) 1330800845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1118518990107687733) 116476262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13266372299481698306) 1625788071 2147483647).mpr (by norm_num)
theorem First13Slot0Cell7 : (word 700999376 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1359131554 1171583531 215408146 1070374756 979884280 1330800845 116476262 1625788071) = (word 1340248764 1561506377 2063832017 503280915 1744633399 746542210 346900439 877001754) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11621465108564013918) 1340248764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13740310758362966683) 1561506377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2065771670977002342) 2063832017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10916871383614909363) 503280915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5720718783278668526) 1744633399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12886325582800124624) 746542210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1607865051051599531) 346900439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9422040137224838381) 877001754 2147483647).mpr (by norm_num)
theorem First13Slot0Cell6 : (word 596618166 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1340248764 1561506377 2063832017 503280915 1744633399 746542210 346900439 877001754) = (word 73111358 1154113467 680896909 635315812 1935038892 1394363429 991773094 1705059097) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (540147432850037961) 73111358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19276311581008589110) 1154113467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4521562308754147231) 680896909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11957932405969907212) 635315812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1125036649892051950) 1935038892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14975651488489268420) 1394363429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5626211307770650341) 991773094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10324051768078784083) 1705059097 2147483647).mpr (by norm_num)
theorem First13Slot0Cell5 : (word 177952188 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 73111358 1154113467 680896909 635315812 1935038892 1394363429 991773094 1705059097) = (word 1873455615 2120284935 563200182 225656655 895585004 1515223579 1918230035 450885143) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8098524694150241124) 1873455615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19545790689132398814) 2120284935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-527653806147177115) 563200182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12640917387392589957) 225656655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4088561539448273653) 895585004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15294055699937602775) 1515223579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1742906635438114144) 1918230035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10502599082711613860) 450885143 2147483647).mpr (by norm_num)
theorem First13Slot0Cell4 : (word 1074586380 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1873455615 2120284935 563200182 225656655 895585004 1515223579 1918230035 450885143) = (word 1428577476 1307956167 488774831 263729281 790730895 94729208 881271862 832509130) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2290732882984024557) 1428577476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21081024063205811296) 1307956167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2394123190171260920) 488774831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14072803721689884581) 263729281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3644537007553223260) 790730895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18996550793536132955) 94729208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3563070817482965030) 881271862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9307666416566542899) 832509130 2147483647).mpr (by norm_num)
theorem First13Slot0Cell3 : (word 810733230 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1428577476 1307956167 488774831 263729281 790730895 94729208 881271862 832509130) = (word 538761857 174602419 304656371 585703945 1703409492 1108488410 83865961 985791988) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-329608376004453210) 538761857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13409478145102849545) 174602419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2602072101769697886) 304656371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7941231034966690541) 585703945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1161374783092025064) 1703409492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11809533205454416149) 1108488410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2757481859539966752) 83865961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5687119750789370723) 985791988 2147483647).mpr (by norm_num)
theorem First13Slot0Cell2 : (word 1079081972 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 538761857 174602419 304656371 585703945 1703409492 1108488410 83865961 985791988) = (word 1227126178 517919560 1913137758 1329157319 1967403289 860427300 820255596 1931102219) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5686580193310143807) 1227126178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9982687961785536423) 517919560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (880705321395708089) 1913137758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7912788486683989597) 1329157319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1633810412130722578) 1967403289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7905218415233539995) 860427300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1075315837491709775) 820255596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6854122512236466130) 1931102219 2147483647).mpr (by norm_num)
theorem First13Slot0Cell1 : (word 1609202372 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1227126178 517919560 1913137758 1329157319 1967403289 860427300 820255596 1931102219) = (word 1370956466 255304754 1887839682 1600416426 893637536 892176192 1617553890 181358394) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6148466825708527947) 1370956466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24772361265934069128) 255304754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3409597205984805010) 1887839682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13573444684107696795) 1600416426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1302863069869950529) 893637536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17732410141522865431) 892176192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4425855788247044378) 1617553890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13221706611717140222) 181358394 2147483647).mpr (by norm_num)
theorem First13Slot0Cell0 : (word 912798387 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1370956466 255304754 1887839682 1600416426 893637536 892176192 1617553890 181358394) = (word 988308488 1242913822 1239043384 1955927105 1786568197 2128719637 689220187 1359985171) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3210823037079920371) 988308488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23046132796710763712) 1242913822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5027043834846183872) 1239043384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11549218245089620644) 1955927105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5375783632646938766) 1786568197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15397158621679078066) 2128719637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4988694975418850062) 689220187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10949967399564314470) 1359985171 2147483647).mpr (by norm_num)
def First13Slot0Tail29 : List WideExact := []
theorem First13Slot0Horner29 : horner PinnedGamma First13Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First13Slot0Tail28 : List WideExact := (word 1743508587 487255716 1257033544 596899425 0 0 0 0) :: First13Slot0Tail29
theorem First13Slot0Horner28 : horner PinnedGamma First13Slot0Tail28 = (word 1743508587 487255716 1257033544 596899425 0 0 0 0) := by
  rw [First13Slot0Tail28]
  exact horner_step _ _ _ _ _ First13Slot0Horner29 First13Slot0Cell28
def First13Slot0Tail27 : List WideExact := (word 1853994964 615806204 1113341835 1404559592 0 0 0 0) :: First13Slot0Tail28
theorem First13Slot0Horner27 : horner PinnedGamma First13Slot0Tail27 = (word 741673400 1777678397 1382886356 1312872914 352057136 647965935 1584685709 775428119) := by
  rw [First13Slot0Tail27]
  exact horner_step _ _ _ _ _ First13Slot0Horner28 First13Slot0Cell27
def First13Slot0Tail26 : List WideExact := (word 1799247808 1920335936 793602073 1004863381 0 0 0 0) :: First13Slot0Tail27
theorem First13Slot0Horner26 : horner PinnedGamma First13Slot0Tail26 = (word 2047804980 492507892 2032498605 846079135 1099341051 200245195 565664811 1949052725) := by
  rw [First13Slot0Tail26]
  exact horner_step _ _ _ _ _ First13Slot0Horner27 First13Slot0Cell26
def First13Slot0Tail25 : List WideExact := (word 148231191 0 0 0 0 0 0 0) :: First13Slot0Tail26
theorem First13Slot0Horner25 : horner PinnedGamma First13Slot0Tail25 = (word 510807206 1620455762 2091259519 84479385 350704668 786222757 1021717371 2143325376) := by
  rw [First13Slot0Tail25]
  exact horner_step _ _ _ _ _ First13Slot0Horner26 First13Slot0Cell25
def First13Slot0Tail24 : List WideExact := (word 1773544075 0 0 0 0 0 0 0) :: First13Slot0Tail25
theorem First13Slot0Horner24 : horner PinnedGamma First13Slot0Tail24 = (word 1615011028 1312097449 1062372514 1326511583 328376828 1557715736 318044809 236840678) := by
  rw [First13Slot0Tail24]
  exact horner_step _ _ _ _ _ First13Slot0Horner25 First13Slot0Cell24
def First13Slot0Tail23 : List WideExact := (word 1752331554 0 0 0 0 0 0 0) :: First13Slot0Tail24
theorem First13Slot0Horner23 : horner PinnedGamma First13Slot0Tail23 = (word 22961347 1788265420 1871502251 1533513261 1538684643 1337095308 455394343 533397570) := by
  rw [First13Slot0Tail23]
  exact horner_step _ _ _ _ _ First13Slot0Horner24 First13Slot0Cell23
def First13Slot0Tail22 : List WideExact := (word 1407939817 0 0 0 0 0 0 0) :: First13Slot0Tail23
theorem First13Slot0Horner22 : horner PinnedGamma First13Slot0Tail22 = (word 91978538 1333556984 538054556 279809468 1269632889 42067868 1511324760 1247863300) := by
  rw [First13Slot0Tail22]
  exact horner_step _ _ _ _ _ First13Slot0Horner23 First13Slot0Cell22
def First13Slot0Tail21 : List WideExact := (word 2050333742 0 0 0 0 0 0 0) :: First13Slot0Tail22
theorem First13Slot0Horner21 : horner PinnedGamma First13Slot0Tail21 = (word 2079253616 151692912 1650331012 2045668929 1212347675 1297830637 1595695976 395312098) := by
  rw [First13Slot0Tail21]
  exact horner_step _ _ _ _ _ First13Slot0Horner22 First13Slot0Cell21
def First13Slot0Tail20 : List WideExact := (word 221722859 0 0 0 0 0 0 0) :: First13Slot0Tail21
theorem First13Slot0Horner20 : horner PinnedGamma First13Slot0Tail20 = (word 1481524086 729229033 853887949 1334137542 492789316 129540216 1731937084 937174427) := by
  rw [First13Slot0Tail20]
  exact horner_step _ _ _ _ _ First13Slot0Horner21 First13Slot0Cell20
def First13Slot0Tail19 : List WideExact := (word 1205525631 0 0 0 0 0 0 0) :: First13Slot0Tail20
theorem First13Slot0Horner19 : horner PinnedGamma First13Slot0Tail19 = (word 1498497004 95004048 1673974076 1195839707 1578332082 380692057 880980728 524103132) := by
  rw [First13Slot0Tail19]
  exact horner_step _ _ _ _ _ First13Slot0Horner20 First13Slot0Cell19
def First13Slot0Tail18 : List WideExact := (word 735844747 0 0 0 0 0 0 0) :: First13Slot0Tail19
theorem First13Slot0Horner18 : horner PinnedGamma First13Slot0Tail18 = (word 1753819138 1556306890 1761862706 848523334 1585286551 2084789953 1300149668 521578027) := by
  rw [First13Slot0Tail18]
  exact horner_step _ _ _ _ _ First13Slot0Horner19 First13Slot0Cell18
def First13Slot0Tail17 : List WideExact := (word 1299411634 0 0 0 0 0 0 0) :: First13Slot0Tail18
theorem First13Slot0Horner17 : horner PinnedGamma First13Slot0Tail17 = (word 1421115705 936822630 2022470630 1537498660 1614009694 638685855 163859956 1684277701) := by
  rw [First13Slot0Tail17]
  exact horner_step _ _ _ _ _ First13Slot0Horner18 First13Slot0Cell17
def First13Slot0Tail16 : List WideExact := (word 1692821291 0 0 0 0 0 0 0) :: First13Slot0Tail17
theorem First13Slot0Horner16 : horner PinnedGamma First13Slot0Tail16 = (word 2007786218 1715774577 1326976768 502275231 381884290 957771929 1822711552 878616325) := by
  rw [First13Slot0Tail16]
  exact horner_step _ _ _ _ _ First13Slot0Horner17 First13Slot0Cell16
def First13Slot0Tail15 : List WideExact := (word 1410170466 0 0 0 0 0 0 0) :: First13Slot0Tail16
theorem First13Slot0Horner15 : horner PinnedGamma First13Slot0Tail15 = (word 508700901 231885896 1495744424 648074708 1504458390 456203353 784078057 1571627860) := by
  rw [First13Slot0Tail15]
  exact horner_step _ _ _ _ _ First13Slot0Horner16 First13Slot0Cell15
def First13Slot0Tail14 : List WideExact := (word 2109647323 0 0 0 0 0 0 0) :: First13Slot0Tail15
theorem First13Slot0Horner14 : horner PinnedGamma First13Slot0Tail14 = (word 1424660533 725522837 696695311 1321723678 372656706 828478089 1538501090 215371895) := by
  rw [First13Slot0Tail14]
  exact horner_step _ _ _ _ _ First13Slot0Horner15 First13Slot0Cell14
def First13Slot0Tail13 : List WideExact := (word 1751651482 0 0 0 0 0 0 0) :: First13Slot0Tail14
theorem First13Slot0Horner13 : horner PinnedGamma First13Slot0Tail13 = (word 1782530506 1888958157 136557322 1494808777 272280512 957919040 645207127 1695013197) := by
  rw [First13Slot0Tail13]
  exact horner_step _ _ _ _ _ First13Slot0Horner14 First13Slot0Cell13
def First13Slot0Tail12 : List WideExact := (word 382588397 0 0 0 0 0 0 0) :: First13Slot0Tail13
theorem First13Slot0Horner12 : horner PinnedGamma First13Slot0Tail12 = (word 251714541 1859224445 277352283 1699196545 192751990 178834284 572651789 104843657) := by
  rw [First13Slot0Tail12]
  exact horner_step _ _ _ _ _ First13Slot0Horner13 First13Slot0Cell12
def First13Slot0Tail11 : List WideExact := (word 1069284739 0 0 0 0 0 0 0) :: First13Slot0Tail12
theorem First13Slot0Horner11 : horner PinnedGamma First13Slot0Tail11 = (word 1848519456 141191976 225827136 1447293646 1629321565 1836912674 621063339 258715113) := by
  rw [First13Slot0Tail11]
  exact horner_step _ _ _ _ _ First13Slot0Horner12 First13Slot0Cell11
def First13Slot0Tail10 : List WideExact := (word 1428389325 0 0 0 0 0 0 0) :: First13Slot0Tail11
theorem First13Slot0Horner10 : horner PinnedGamma First13Slot0Tail10 = (word 418055554 2125548287 495085853 11589745 1991289994 1084007584 85708295 1307442581) := by
  rw [First13Slot0Tail10]
  exact horner_step _ _ _ _ _ First13Slot0Horner11 First13Slot0Cell10
def First13Slot0Tail9 : List WideExact := (word 325081576 0 0 0 0 0 0 0) :: First13Slot0Tail10
theorem First13Slot0Horner9 : horner PinnedGamma First13Slot0Tail9 = (word 744643844 1450581792 1843708332 846851750 208446477 1797539736 1373944964 2128285302) := by
  rw [First13Slot0Tail9]
  exact horner_step _ _ _ _ _ First13Slot0Horner10 First13Slot0Cell9
def First13Slot0Tail8 : List WideExact := (word 137658406 0 0 0 0 0 0 0) :: First13Slot0Tail9
theorem First13Slot0Horner8 : horner PinnedGamma First13Slot0Tail8 = (word 1359131554 1171583531 215408146 1070374756 979884280 1330800845 116476262 1625788071) := by
  rw [First13Slot0Tail8]
  exact horner_step _ _ _ _ _ First13Slot0Horner9 First13Slot0Cell8
def First13Slot0Tail7 : List WideExact := (word 700999376 0 0 0 0 0 0 0) :: First13Slot0Tail8
theorem First13Slot0Horner7 : horner PinnedGamma First13Slot0Tail7 = (word 1340248764 1561506377 2063832017 503280915 1744633399 746542210 346900439 877001754) := by
  rw [First13Slot0Tail7]
  exact horner_step _ _ _ _ _ First13Slot0Horner8 First13Slot0Cell7
def First13Slot0Tail6 : List WideExact := (word 596618166 0 0 0 0 0 0 0) :: First13Slot0Tail7
theorem First13Slot0Horner6 : horner PinnedGamma First13Slot0Tail6 = (word 73111358 1154113467 680896909 635315812 1935038892 1394363429 991773094 1705059097) := by
  rw [First13Slot0Tail6]
  exact horner_step _ _ _ _ _ First13Slot0Horner7 First13Slot0Cell6
def First13Slot0Tail5 : List WideExact := (word 177952188 0 0 0 0 0 0 0) :: First13Slot0Tail6
theorem First13Slot0Horner5 : horner PinnedGamma First13Slot0Tail5 = (word 1873455615 2120284935 563200182 225656655 895585004 1515223579 1918230035 450885143) := by
  rw [First13Slot0Tail5]
  exact horner_step _ _ _ _ _ First13Slot0Horner6 First13Slot0Cell5
def First13Slot0Tail4 : List WideExact := (word 1074586380 0 0 0 0 0 0 0) :: First13Slot0Tail5
theorem First13Slot0Horner4 : horner PinnedGamma First13Slot0Tail4 = (word 1428577476 1307956167 488774831 263729281 790730895 94729208 881271862 832509130) := by
  rw [First13Slot0Tail4]
  exact horner_step _ _ _ _ _ First13Slot0Horner5 First13Slot0Cell4
def First13Slot0Tail3 : List WideExact := (word 810733230 0 0 0 0 0 0 0) :: First13Slot0Tail4
theorem First13Slot0Horner3 : horner PinnedGamma First13Slot0Tail3 = (word 538761857 174602419 304656371 585703945 1703409492 1108488410 83865961 985791988) := by
  rw [First13Slot0Tail3]
  exact horner_step _ _ _ _ _ First13Slot0Horner4 First13Slot0Cell3
def First13Slot0Tail2 : List WideExact := (word 1079081972 0 0 0 0 0 0 0) :: First13Slot0Tail3
theorem First13Slot0Horner2 : horner PinnedGamma First13Slot0Tail2 = (word 1227126178 517919560 1913137758 1329157319 1967403289 860427300 820255596 1931102219) := by
  rw [First13Slot0Tail2]
  exact horner_step _ _ _ _ _ First13Slot0Horner3 First13Slot0Cell2
def First13Slot0Tail1 : List WideExact := (word 1609202372 0 0 0 0 0 0 0) :: First13Slot0Tail2
theorem First13Slot0Horner1 : horner PinnedGamma First13Slot0Tail1 = (word 1370956466 255304754 1887839682 1600416426 893637536 892176192 1617553890 181358394) := by
  rw [First13Slot0Tail1]
  exact horner_step _ _ _ _ _ First13Slot0Horner2 First13Slot0Cell1
def First13Slot0Tail0 : List WideExact := (word 912798387 0 0 0 0 0 0 0) :: First13Slot0Tail1
theorem First13Slot0Horner0 : horner PinnedGamma First13Slot0Tail0 = (word 988308488 1242913822 1239043384 1955927105 1786568197 2128719637 689220187 1359985171) := by
  rw [First13Slot0Tail0]
  exact horner_step _ _ _ _ _ First13Slot0Horner1 First13Slot0Cell0
theorem First13Slot0Spine : List.ofFn First13Slot0 = First13Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First13Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨216710,by omega⟩ : Fin 262144) 0) = (word 988308488 1242913822 1239043384 1955927105 1786568197 2128719637 689220187 1359985171) := by
  rw [first_batched_horner,First13Word0,First13Slot0Spine,First13Slot0Horner0]
#print axioms First13Slot0Actual
end AspisRefine.PinnedArithmetic
