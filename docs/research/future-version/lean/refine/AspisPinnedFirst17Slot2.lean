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
theorem First17Slot2Cell28 : (word 846349692 1332796403 328165794 1968910903 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 846349692 1332796403 328165794 1968910903 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First17Slot2Cell27 : (word 184822852 230990892 1625434710 926032151 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 846349692 1332796403 328165794 1968910903 0 0 0 0) = (word 236298012 1984801011 522366809 1117449695 2061731118 2098493763 550989186 1929508851) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6025323586173919521) 236298012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8364440766871026643) 1984801011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1067596079114720946) 522366809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5960605111228713045) 1117449695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3225047516883526542) 2061731118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6578180737894166580) 2098493763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2381426305885242694) 550989186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5903328620061412286) 1929508851 2147483647).mpr (by norm_num)
theorem First17Slot2Cell26 : (word 394558695 1184947604 26233988 111207150 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 236298012 1984801011 522366809 1117449695 2061731118 2098493763 550989186 1929508851) = (word 1959327032 590929211 2011768116 403609113 1375758112 1889581166 924301355 718093414) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13934001779662913838) 1959327032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20633877336792783100) 590929211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3302701446879494107) 2011768116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15830967582416489422) 403609113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8247821513736277230) 1375758112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17564690799958693370) 1889581166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-826583660444978409) 924301355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13125860115678520301) 718093414 2147483647).mpr (by norm_num)
theorem First17Slot2Cell25 : (word 995944427 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1959327032 590929211 2011768116 403609113 1375758112 1889581166 924301355 718093414) = (word 735961493 1144869309 685231144 1165300811 1571370434 1437400080 1897929916 286956135) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2501937591883697053) 735961493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21186317462587800258) 1144869309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4740219113023374289) 685231144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13298654997632283587) 1165300811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4444278195709982416) 1571370434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16654290956621521223) 1437400080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5849463107323506003) 1897929916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11422078965181045194) 286956135 2147483647).mpr (by norm_num)
theorem First17Slot2Cell24 : (word 1992935409 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 735961493 1144869309 685231144 1165300811 1571370434 1437400080 1897929916 286956135) = (word 1105078003 562433674 1922304555 2094602925 1787280694 219017272 260465156 677704149) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (194175212621296716) 1105078003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21905346202358461926) 562433674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2535204483436532756) 1922304555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13533111847187287967) 2094602925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2945659146638561904) 1787280694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16385505579952761647) 219017272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3247480822724535503) 260465156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10445287198281086744) 677704149 2147483647).mpr (by norm_num)
theorem First17Slot2Cell23 : (word 1236977645 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1105078003 562433674 1922304555 2094602925 1787280694 219017272 260465156 677704149) = (word 1433843010 2036826966 1636100576 373450155 1117463261 1134758610 1410526002 1297472315) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3063826419663470322) 1433843010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19551909722510251704) 2036826966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4634625869877471879) 1636100576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10824234644817548682) 373450155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (461080981547185522) 1117463261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12474624924069494851) 1134758610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3734970624039738165) 1410526002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11354054045828543290) 1297472315 2147483647).mpr (by norm_num)
theorem First17Slot2Cell22 : (word 1005248891 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1433843010 2036826966 1636100576 373450155 1117463261 1134758610 1410526002 1297472315) = (word 338002499 649196979 199685955 336701361 84842010 86869226 961358982 1332530105) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1040707110137483912) 338002499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24159963331090651236) 649196979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2258938218130194068) 199685955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14253607628498513521) 336701361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (213720138877240175) 84842010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19947111473272636543) 86869226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4531279062651928556) 961358982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11337984829460025716) 1332530105 2147483647).mpr (by norm_num)
theorem First17Slot2Cell21 : (word 2071524982 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 338002499 649196979 199685955 336701361 84842010 86869226 961358982 1332530105) = (word 2137781658 319644370 1645838464 1062363725 110911988 122565786 2101053422 1655810741) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5290002587716702141) 2137781658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11257556046834017191) 319644370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1216138544056455263) 1645838464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5235639066015362641) 1062363725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2970189689378776697) 110911988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9203068017181620580) 122565786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (81787741430768870) 2101053422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4514908563577065439) 1655810741 2147483647).mpr (by norm_num)
theorem First17Slot2Cell20 : (word 1135194221 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2137781658 319644370 1645838464 1062363725 110911988 122565786 2101053422 1655810741) = (word 531383165 1748337733 224141027 2110707650 1677960074 1775271149 2052725408 46419036) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-423720289915962827) 531383165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25871610562383751881) 1748337733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4032929617335316133) 224141027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10884064930382145786) 2110707650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3092460132205749076) 1677960074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19216341698480450301) 1775271149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4684398957774074511) 2052725408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10336845649355249574) 46419036 2147483647).mpr (by norm_num)
theorem First17Slot2Cell19 : (word 1133105863 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 531383165 1748337733 224141027 2110707650 1677960074 1775271149 2052725408 46419036) = (word 1241857390 208356910 358600915 314388578 202789158 1772873777 2013427542 1906759477) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3782058516789960243) 1241857390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23906434074164713447) 208356910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (439584203477901777) 358600915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16114188568338562590) 314388578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (633493951499801181) 202789158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18032549689633206112) 1772873777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (692361079984681439) 2013427542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12464776143929558906) 1906759477 2147483647).mpr (by norm_num)
theorem First17Slot2Cell18 : (word 1343625202 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1241857390 208356910 358600915 314388578 202789158 1772873777 2013427542 1906759477) = (word 924946069 799866646 1195534386 1475657079 1144517849 1629428236 795216393 513756235) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6137921199684051914) 924946069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20717828004680825207) 799866646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1354986522065098157) 1195534386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11381349104325977098) 1475657079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1019223360803833512) 1144517849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17382961417705339754) 1629428236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (914546151418743879) 795216393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9371631654067624349) 513756235 2147483647).mpr (by norm_num)
theorem First17Slot2Cell17 : (word 542011438 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 924946069 799866646 1195534386 1475657079 1144517849 1629428236 795216393 513756235) = (word 199092723 2114601548 1790629585 332673560 903030969 525177223 226366713 199783992) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3835066422207204573) 199092723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18466507735047197797) 2114601548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (939495563737911896) 1790629585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12164928337221725784) 332673560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-269179323979937008) 903030969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13731476894366142093) 525177223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1509281350918209072) 226366713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11001928891979468323) 199783992 2147483647).mpr (by norm_num)
theorem First17Slot2Cell16 : (word 802600887 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 199092723 2114601548 1790629585 332673560 903030969 525177223 226366713 199783992) = (word 224933981 367187260 979797338 169622442 1533333169 161029275 1341866186 697471889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1139813427322379217) 224933981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13769372120787554110) 367187260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1517203470385030225) 979797338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8703939351765517877) 169622442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-984963546624596749) 1533333169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10661902112300711330) 161029275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3486856966908912874) 1341866186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7267095597132202413) 697471889 2147483647).mpr (by norm_num)
theorem First17Slot2Cell15 : (word 2052095053 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 224933981 367187260 979797338 169622442 1533333169 161029275 1341866186 697471889) = (word 1519471380 199415986 1391483861 401609768 433042084 299214413 1406248323 1960648898) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2814113203770216699) 1519471380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15872844767459246143) 199415986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4351694619967731054) 1391483861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7500243307218576653) 401609768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3338428761097288729) 433042084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10715618817413388598) 299214413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5364815363834533686) 1406248323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6027111651974835335) 1960648898 2147483647).mpr (by norm_num)
theorem First17Slot2Cell14 : (word 1598571477 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1519471380 199415986 1391483861 401609768 433042084 299214413 1406248323 1960648898) = (word 1030851672 1167761714 1216691535 1875919040 375298791 2105755011 769017830 732342234) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2789113618235693961) 1030851672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20614882530979288141) 1167761714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2530228623534383681) 1216691535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9030065434957563752) 1875919040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (425882501912495909) 375298791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15755436858369517775) 2105755011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3941557319731500262) 769017830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8627334700072026482) 732342234 2147483647).mpr (by norm_num)
theorem First17Slot2Cell13 : (word 934593904 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1030851672 1167761714 1216691535 1875919040 375298791 2105755011 769017830 732342234) = (word 693292163 511798194 2102894498 602841347 1813406145 861535012 1099471530 1453083179) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8093714812997461504) 693292163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19732255885139070801) 511798194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2240766780437349717) 2102894498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13390521489187749966) 602841347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3549333351161009788) 1813406145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15513644741232355260) 861535012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1080715818493833910) 1099471530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12529775319509819808) 1453083179 2147483647).mpr (by norm_num)
theorem First17Slot2Cell12 : (word 603699104 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 693292163 511798194 2102894498 602841347 1813406145 861535012 1099471530 1453083179) = (word 1528051765 102481956 694198310 1747266366 236147420 1316244499 540343724 1643632474) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-890193218534544322) 1528051765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23224325486745288232) 102481956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4170434612777969607) 694198310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11969706701288589717) 1747266366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1093260358438305242) 236147420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16168703139651698786) 1316244499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6103692326155822593) 540343724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11224459481162007165) 1643632474 2147483647).mpr (by norm_num)
theorem First17Slot2Cell11 : (word 1144995850 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1528051765 102481956 694198310 1747266366 236147420 1316244499 540343724 1643632474) = (word 642181830 14834171 356367940 104354526 1142631618 1629189954 1706954482 1664080694) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11427415355888003526) 642181830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16678917049974752407) 14834171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1834741810674901458) 356367940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10183664169846376869) 104354526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4400619212649827205) 1142631618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13276249815875717508) 1629189954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1713572589310461611) 1706954482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10537207670534340124) 1664080694 2147483647).mpr (by norm_num)
theorem First17Slot2Cell10 : (word 938125964 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 642181830 14834171 356367940 104354526 1142631618 1629189954 1706954482 1664080694) = (word 1031751140 196269428 681129267 819321691 1584184229 221038781 769550628 1046293088) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4416497343921889340) 1031751140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18617768939260977413) 196269428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (252871205899760424) 681129267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10650714992320969123) 819321691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-68215361923617109) 1584184229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14806673422984481451) 221038781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2344261652415606281) 769550628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8550585127343332001) 1046293088 2147483647).mpr (by norm_num)
theorem First17Slot2Cell9 : (word 1134740955 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1031751140 196269428 681129267 819321691 1584184229 221038781 769550628 1046293088) = (word 601212766 513672515 1467801179 1226577530 72945124 42220338 920392441 1368893290) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2187358337504647934) 601212766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14901740406910929243) 513672515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3723327163183991219) 1467801179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8219270667564656697) 1226577530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1352548802976718323) 72945124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10761186422985942813) 42220338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3343519025824985419) 920392441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7266731644422613901) 1368893290 2147483647).mpr (by norm_num)
theorem First17Slot2Cell8 : (word 451161670 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 601212766 513672515 1467801179 1226577530 72945124 42220338 920392441 1368893290) = (word 768857397 648122886 1726391085 334992290 515349204 1952544567 561361753 58255520) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5126007670362714407) 768857397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17614429992462812289) 648122886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (271345373105003730) 1726391085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7432257056526972620) 334992290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2590361148920612272) 515349204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12176273520718501555) 1952544567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1479783475075822819) 561361753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8268383112744567642) 58255520 2147483647).mpr (by norm_num)
theorem First17Slot2Cell7 : (word 398272229 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 768857397 648122886 1726391085 334992290 515349204 1952544567 561361753 58255520) = (word 31189056 2118388669 1943541230 272449831 1537907582 3940740 1808201197 1902878319) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1888625405581093542) 31189056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14198469205232048819) 2118388669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1248076875779274578) 1943541230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9492498147365420954) 272449831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1924253084209510278) 1537907582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10907529932330334244) 3940740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3072961663721029945) 1808201197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8435575952142581545) 1902878319 2147483647).mpr (by norm_num)
theorem First17Slot2Cell6 : (word 297236573 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 31189056 2118388669 1943541230 272449831 1537907582 3940740 1808201197 1902878319) = (word 742150412 1626037329 348910754 812278996 1770460852 1855685813 956996648 96195341) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1821456853678519356) 742150412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27031668210324983363) 1626037329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2436406376389164864) 348910754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12828901526547697890) 812278996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1919440194238576619) 1770460852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19935321130541943501) 1855685813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6009598621182187505) 956996648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10746109247444492337) 96195341 2147483647).mpr (by norm_num)
theorem First17Slot2Cell5 : (word 2101833671 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 742150412 1626037329 348910754 812278996 1770460852 1855685813 956996648 96195341) = (word 1621357188 1891988821 316180011 274687405 23166866 1461774532 1879447238 1151270188) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1666986281748883225) 1621357188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15971883315484845777) 1891988821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1060103238925945244) 316180011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12991495170851161501) 274687405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (794432244899166140) 23166866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13511405296598948274) 1461774532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1704933635552169615) 1879447238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9347178196139723539) 1151270188 2147483647).mpr (by norm_num)
theorem First17Slot2Cell4 : (word 530293018 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1621357188 1891988821 316180011 274687405 23166866 1461774532 1879447238 1151270188) = (word 1406045636 1106386366 1244381019 723722500 381300270 820619726 1349778895 2072305135) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3130391358264487301) 1406045636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19909657587814464908) 1106386366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1081009181794973797) 1244381019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12497444237362819678) 723722500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-525000289635497947) 381300270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18481217008892688355) 820619726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (861888422724757479) 1349778895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8791979184545994997) 2072305135 2147483647).mpr (by norm_num)
theorem First17Slot2Cell3 : (word 1620676889 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1406045636 1106386366 1244381019 723722500 381300270 820619726 1349778895 2072305135) = (word 1265546948 1784301615 665517571 45475483 5088521 986079021 991031658 266874959) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6813352317253157263) 1265546948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22456681375470581429) 1784301615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-123124432341968883) 665517571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11741230790486487092) 45475483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2936050304429618834) 5088521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18267612407033441732) 986079021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1910871636316807720) 991031658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10583137626324891930) 266874959 2147483647).mpr (by norm_num)
theorem First17Slot2Cell2 : (word 1764073861 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1265546948 1784301615 665517571 45475483 5088521 986079021 991031658 266874959) = (word 230985758 1472045442 1405823967 1832838126 2081475841 811145255 713995282 1358601883) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1166151173945069437) 230985758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12773940250232837003) 1472045442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (363516410295761760) 1405823967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8632561425113733675) 1832838126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (988389598405189325) 2081475841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12198220641388168718) 811145255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1661531291221282882) 713995282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5846794143240726019) 1358601883 2147483647).mpr (by norm_num)
theorem First17Slot2Cell1 : (word 1439076381 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 230985758 1472045442 1405823967 1832838126 2081475841 811145255 713995282 1358601883) = (word 1766531767 1641316416 1891546256 1853105304 364645967 716522456 15250336 472642160) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8404676602992921496) 1766531767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22800540047477894014) 1641316416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (908331472279609150) 1891546256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13813029680985450999) 1853105304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4234848815355103377) 364645967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16122450668475145448) 716522456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2019441807168615520) 15250336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12852281994569252267) 472642160 2147483647).mpr (by norm_num)
theorem First17Slot2Cell0 : (word 1361394725 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1766531767 1641316416 1891546256 1853105304 364645967 716522456 15250336 472642160) = (word 1775515774 433022447 1306169448 317788836 2024400829 1664183106 2123006087 1098582017) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4124199227258803407) 1775515774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17325577737178301339) 433022447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1292551510579375848) 1306169448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11030491146157078559) 317788836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1765293306701868656) 2024400829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13554201181994944237) 1664183106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1095991673908822858) 2123006087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10919319678776547637) 1098582017 2147483647).mpr (by norm_num)
def First17Slot2Tail29 : List WideExact := []
theorem First17Slot2Horner29 : horner PinnedGamma First17Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First17Slot2Tail28 : List WideExact := (word 846349692 1332796403 328165794 1968910903 0 0 0 0) :: First17Slot2Tail29
theorem First17Slot2Horner28 : horner PinnedGamma First17Slot2Tail28 = (word 846349692 1332796403 328165794 1968910903 0 0 0 0) := by
  rw [First17Slot2Tail28]
  exact horner_step _ _ _ _ _ First17Slot2Horner29 First17Slot2Cell28
def First17Slot2Tail27 : List WideExact := (word 184822852 230990892 1625434710 926032151 0 0 0 0) :: First17Slot2Tail28
theorem First17Slot2Horner27 : horner PinnedGamma First17Slot2Tail27 = (word 236298012 1984801011 522366809 1117449695 2061731118 2098493763 550989186 1929508851) := by
  rw [First17Slot2Tail27]
  exact horner_step _ _ _ _ _ First17Slot2Horner28 First17Slot2Cell27
def First17Slot2Tail26 : List WideExact := (word 394558695 1184947604 26233988 111207150 0 0 0 0) :: First17Slot2Tail27
theorem First17Slot2Horner26 : horner PinnedGamma First17Slot2Tail26 = (word 1959327032 590929211 2011768116 403609113 1375758112 1889581166 924301355 718093414) := by
  rw [First17Slot2Tail26]
  exact horner_step _ _ _ _ _ First17Slot2Horner27 First17Slot2Cell26
def First17Slot2Tail25 : List WideExact := (word 995944427 0 0 0 0 0 0 0) :: First17Slot2Tail26
theorem First17Slot2Horner25 : horner PinnedGamma First17Slot2Tail25 = (word 735961493 1144869309 685231144 1165300811 1571370434 1437400080 1897929916 286956135) := by
  rw [First17Slot2Tail25]
  exact horner_step _ _ _ _ _ First17Slot2Horner26 First17Slot2Cell25
def First17Slot2Tail24 : List WideExact := (word 1992935409 0 0 0 0 0 0 0) :: First17Slot2Tail25
theorem First17Slot2Horner24 : horner PinnedGamma First17Slot2Tail24 = (word 1105078003 562433674 1922304555 2094602925 1787280694 219017272 260465156 677704149) := by
  rw [First17Slot2Tail24]
  exact horner_step _ _ _ _ _ First17Slot2Horner25 First17Slot2Cell24
def First17Slot2Tail23 : List WideExact := (word 1236977645 0 0 0 0 0 0 0) :: First17Slot2Tail24
theorem First17Slot2Horner23 : horner PinnedGamma First17Slot2Tail23 = (word 1433843010 2036826966 1636100576 373450155 1117463261 1134758610 1410526002 1297472315) := by
  rw [First17Slot2Tail23]
  exact horner_step _ _ _ _ _ First17Slot2Horner24 First17Slot2Cell23
def First17Slot2Tail22 : List WideExact := (word 1005248891 0 0 0 0 0 0 0) :: First17Slot2Tail23
theorem First17Slot2Horner22 : horner PinnedGamma First17Slot2Tail22 = (word 338002499 649196979 199685955 336701361 84842010 86869226 961358982 1332530105) := by
  rw [First17Slot2Tail22]
  exact horner_step _ _ _ _ _ First17Slot2Horner23 First17Slot2Cell22
def First17Slot2Tail21 : List WideExact := (word 2071524982 0 0 0 0 0 0 0) :: First17Slot2Tail22
theorem First17Slot2Horner21 : horner PinnedGamma First17Slot2Tail21 = (word 2137781658 319644370 1645838464 1062363725 110911988 122565786 2101053422 1655810741) := by
  rw [First17Slot2Tail21]
  exact horner_step _ _ _ _ _ First17Slot2Horner22 First17Slot2Cell21
def First17Slot2Tail20 : List WideExact := (word 1135194221 0 0 0 0 0 0 0) :: First17Slot2Tail21
theorem First17Slot2Horner20 : horner PinnedGamma First17Slot2Tail20 = (word 531383165 1748337733 224141027 2110707650 1677960074 1775271149 2052725408 46419036) := by
  rw [First17Slot2Tail20]
  exact horner_step _ _ _ _ _ First17Slot2Horner21 First17Slot2Cell20
def First17Slot2Tail19 : List WideExact := (word 1133105863 0 0 0 0 0 0 0) :: First17Slot2Tail20
theorem First17Slot2Horner19 : horner PinnedGamma First17Slot2Tail19 = (word 1241857390 208356910 358600915 314388578 202789158 1772873777 2013427542 1906759477) := by
  rw [First17Slot2Tail19]
  exact horner_step _ _ _ _ _ First17Slot2Horner20 First17Slot2Cell19
def First17Slot2Tail18 : List WideExact := (word 1343625202 0 0 0 0 0 0 0) :: First17Slot2Tail19
theorem First17Slot2Horner18 : horner PinnedGamma First17Slot2Tail18 = (word 924946069 799866646 1195534386 1475657079 1144517849 1629428236 795216393 513756235) := by
  rw [First17Slot2Tail18]
  exact horner_step _ _ _ _ _ First17Slot2Horner19 First17Slot2Cell18
def First17Slot2Tail17 : List WideExact := (word 542011438 0 0 0 0 0 0 0) :: First17Slot2Tail18
theorem First17Slot2Horner17 : horner PinnedGamma First17Slot2Tail17 = (word 199092723 2114601548 1790629585 332673560 903030969 525177223 226366713 199783992) := by
  rw [First17Slot2Tail17]
  exact horner_step _ _ _ _ _ First17Slot2Horner18 First17Slot2Cell17
def First17Slot2Tail16 : List WideExact := (word 802600887 0 0 0 0 0 0 0) :: First17Slot2Tail17
theorem First17Slot2Horner16 : horner PinnedGamma First17Slot2Tail16 = (word 224933981 367187260 979797338 169622442 1533333169 161029275 1341866186 697471889) := by
  rw [First17Slot2Tail16]
  exact horner_step _ _ _ _ _ First17Slot2Horner17 First17Slot2Cell16
def First17Slot2Tail15 : List WideExact := (word 2052095053 0 0 0 0 0 0 0) :: First17Slot2Tail16
theorem First17Slot2Horner15 : horner PinnedGamma First17Slot2Tail15 = (word 1519471380 199415986 1391483861 401609768 433042084 299214413 1406248323 1960648898) := by
  rw [First17Slot2Tail15]
  exact horner_step _ _ _ _ _ First17Slot2Horner16 First17Slot2Cell15
def First17Slot2Tail14 : List WideExact := (word 1598571477 0 0 0 0 0 0 0) :: First17Slot2Tail15
theorem First17Slot2Horner14 : horner PinnedGamma First17Slot2Tail14 = (word 1030851672 1167761714 1216691535 1875919040 375298791 2105755011 769017830 732342234) := by
  rw [First17Slot2Tail14]
  exact horner_step _ _ _ _ _ First17Slot2Horner15 First17Slot2Cell14
def First17Slot2Tail13 : List WideExact := (word 934593904 0 0 0 0 0 0 0) :: First17Slot2Tail14
theorem First17Slot2Horner13 : horner PinnedGamma First17Slot2Tail13 = (word 693292163 511798194 2102894498 602841347 1813406145 861535012 1099471530 1453083179) := by
  rw [First17Slot2Tail13]
  exact horner_step _ _ _ _ _ First17Slot2Horner14 First17Slot2Cell13
def First17Slot2Tail12 : List WideExact := (word 603699104 0 0 0 0 0 0 0) :: First17Slot2Tail13
theorem First17Slot2Horner12 : horner PinnedGamma First17Slot2Tail12 = (word 1528051765 102481956 694198310 1747266366 236147420 1316244499 540343724 1643632474) := by
  rw [First17Slot2Tail12]
  exact horner_step _ _ _ _ _ First17Slot2Horner13 First17Slot2Cell12
def First17Slot2Tail11 : List WideExact := (word 1144995850 0 0 0 0 0 0 0) :: First17Slot2Tail12
theorem First17Slot2Horner11 : horner PinnedGamma First17Slot2Tail11 = (word 642181830 14834171 356367940 104354526 1142631618 1629189954 1706954482 1664080694) := by
  rw [First17Slot2Tail11]
  exact horner_step _ _ _ _ _ First17Slot2Horner12 First17Slot2Cell11
def First17Slot2Tail10 : List WideExact := (word 938125964 0 0 0 0 0 0 0) :: First17Slot2Tail11
theorem First17Slot2Horner10 : horner PinnedGamma First17Slot2Tail10 = (word 1031751140 196269428 681129267 819321691 1584184229 221038781 769550628 1046293088) := by
  rw [First17Slot2Tail10]
  exact horner_step _ _ _ _ _ First17Slot2Horner11 First17Slot2Cell10
def First17Slot2Tail9 : List WideExact := (word 1134740955 0 0 0 0 0 0 0) :: First17Slot2Tail10
theorem First17Slot2Horner9 : horner PinnedGamma First17Slot2Tail9 = (word 601212766 513672515 1467801179 1226577530 72945124 42220338 920392441 1368893290) := by
  rw [First17Slot2Tail9]
  exact horner_step _ _ _ _ _ First17Slot2Horner10 First17Slot2Cell9
def First17Slot2Tail8 : List WideExact := (word 451161670 0 0 0 0 0 0 0) :: First17Slot2Tail9
theorem First17Slot2Horner8 : horner PinnedGamma First17Slot2Tail8 = (word 768857397 648122886 1726391085 334992290 515349204 1952544567 561361753 58255520) := by
  rw [First17Slot2Tail8]
  exact horner_step _ _ _ _ _ First17Slot2Horner9 First17Slot2Cell8
def First17Slot2Tail7 : List WideExact := (word 398272229 0 0 0 0 0 0 0) :: First17Slot2Tail8
theorem First17Slot2Horner7 : horner PinnedGamma First17Slot2Tail7 = (word 31189056 2118388669 1943541230 272449831 1537907582 3940740 1808201197 1902878319) := by
  rw [First17Slot2Tail7]
  exact horner_step _ _ _ _ _ First17Slot2Horner8 First17Slot2Cell7
def First17Slot2Tail6 : List WideExact := (word 297236573 0 0 0 0 0 0 0) :: First17Slot2Tail7
theorem First17Slot2Horner6 : horner PinnedGamma First17Slot2Tail6 = (word 742150412 1626037329 348910754 812278996 1770460852 1855685813 956996648 96195341) := by
  rw [First17Slot2Tail6]
  exact horner_step _ _ _ _ _ First17Slot2Horner7 First17Slot2Cell6
def First17Slot2Tail5 : List WideExact := (word 2101833671 0 0 0 0 0 0 0) :: First17Slot2Tail6
theorem First17Slot2Horner5 : horner PinnedGamma First17Slot2Tail5 = (word 1621357188 1891988821 316180011 274687405 23166866 1461774532 1879447238 1151270188) := by
  rw [First17Slot2Tail5]
  exact horner_step _ _ _ _ _ First17Slot2Horner6 First17Slot2Cell5
def First17Slot2Tail4 : List WideExact := (word 530293018 0 0 0 0 0 0 0) :: First17Slot2Tail5
theorem First17Slot2Horner4 : horner PinnedGamma First17Slot2Tail4 = (word 1406045636 1106386366 1244381019 723722500 381300270 820619726 1349778895 2072305135) := by
  rw [First17Slot2Tail4]
  exact horner_step _ _ _ _ _ First17Slot2Horner5 First17Slot2Cell4
def First17Slot2Tail3 : List WideExact := (word 1620676889 0 0 0 0 0 0 0) :: First17Slot2Tail4
theorem First17Slot2Horner3 : horner PinnedGamma First17Slot2Tail3 = (word 1265546948 1784301615 665517571 45475483 5088521 986079021 991031658 266874959) := by
  rw [First17Slot2Tail3]
  exact horner_step _ _ _ _ _ First17Slot2Horner4 First17Slot2Cell3
def First17Slot2Tail2 : List WideExact := (word 1764073861 0 0 0 0 0 0 0) :: First17Slot2Tail3
theorem First17Slot2Horner2 : horner PinnedGamma First17Slot2Tail2 = (word 230985758 1472045442 1405823967 1832838126 2081475841 811145255 713995282 1358601883) := by
  rw [First17Slot2Tail2]
  exact horner_step _ _ _ _ _ First17Slot2Horner3 First17Slot2Cell2
def First17Slot2Tail1 : List WideExact := (word 1439076381 0 0 0 0 0 0 0) :: First17Slot2Tail2
theorem First17Slot2Horner1 : horner PinnedGamma First17Slot2Tail1 = (word 1766531767 1641316416 1891546256 1853105304 364645967 716522456 15250336 472642160) := by
  rw [First17Slot2Tail1]
  exact horner_step _ _ _ _ _ First17Slot2Horner2 First17Slot2Cell1
def First17Slot2Tail0 : List WideExact := (word 1361394725 0 0 0 0 0 0 0) :: First17Slot2Tail1
theorem First17Slot2Horner0 : horner PinnedGamma First17Slot2Tail0 = (word 1775515774 433022447 1306169448 317788836 2024400829 1664183106 2123006087 1098582017) := by
  rw [First17Slot2Tail0]
  exact horner_step _ _ _ _ _ First17Slot2Horner1 First17Slot2Cell0
theorem First17Slot2Spine : List.ofFn First17Slot2 = First17Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First17Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨58591,by omega⟩ : Fin 262144) 2) = (word 1775515774 433022447 1306169448 317788836 2024400829 1664183106 2123006087 1098582017) := by
  rw [first_batched_horner,First17Word2,First17Slot2Spine,First17Slot2Horner0]
#print axioms First17Slot2Actual
end AspisRefine.PinnedArithmetic
