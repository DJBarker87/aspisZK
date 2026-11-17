import AspisPinnedFirst16Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First16Slot1Cell28 : (word 1185677518 819888186 1432573365 1317884008 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1185677518 819888186 1432573365 1317884008 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First16Slot1Cell27 : (word 240797992 154139966 183598075 1155673902 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1185677518 819888186 1432573365 1317884008 0 0 0 0) = (word 647749109 1785772025 1312669615 445433222 1126945040 1509636507 963852386 2064744103) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-245824121019134610) 647749109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10235949086877805835) 1785772025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2042316501478684572) 1312669615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5478786024429299660) 445433222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (449202433461324441) 1126945040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7199967952083640369) 1509636507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1377411794006974189) 963852386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6070063586319210831) 2064744103 2147483647).mpr (by norm_num)
theorem First16Slot1Cell26 : (word 21778968 1916323189 838583092 159104161 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 647749109 1785772025 1312669615 445433222 1126945040 1509636507 963852386 2064744103) = (word 1113664355 715184707 1794534549 1877643803 61595096 744480284 275338497 1913691180) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8629631973152365437) 1113664355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22220348724579911519) 715184707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1578083301858254492) 1794534549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13775438860237549768) 1877643803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5476269602584716742) 61595096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18543774463731592408) 744480284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1691673779273811027) 275338497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11743078616133600409) 1913691180 2147483647).mpr (by norm_num)
theorem First16Slot1Cell25 : (word 1606055999 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1113664355 715184707 1794534549 1877643803 61595096 744480284 275338497 1913691180) = (word 801633923 42219936 914874961 1877269982 787110750 556411003 1495567229 2003881227) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11687783950344869458) 801633923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19745728312307507979) 42219936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1840052090498826861) 914874961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10331131908018520677) 1877269982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6620105575065122492) 787110750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14593053359412889355) 556411003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-601920122657345071) 1495567229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11830720838356859186) 2003881227 2147483647).mpr (by norm_num)
theorem First16Slot1Cell24 : (word 680833510 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 801633923 42219936 914874961 1877269982 787110750 556411003 1495567229 2003881227) = (word 540095384 177096189 1550829188 1252346882 1029839464 164236898 628695276 2046824757) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9947975796686728662) 540095384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23029443787543559104) 177096189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-84910589171000837) 1550829188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11014820099926018805) 1252346882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3359940481283528053) 1029839464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16098348011548600812) 164236898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (640258052967354959) 628695276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11352329123288115922) 2046824757 2147483647).mpr (by norm_num)
theorem First16Slot1Cell23 : (word 1791951784 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 540095384 177096189 1550829188 1252346882 1029839464 164236898 628695276 2046824757) = (word 568496699 887071389 1737810933 360572828 789252895 205120013 312300779 422316151) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8292417087670076147) 568496699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19343754893813480812) 887071389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (941656123360019827) 1737810933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8883893239567485936) 360572828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3972050248078317456) 789252895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13135591521063789633) 205120013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2189129913642688717) 312300779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9937621462579477586) 422316151 2147483647).mpr (by norm_num)
theorem First16Slot1Cell22 : (word 2125522646 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 568496699 887071389 1737810933 360572828 789252895 205120013 312300779 422316151) = (word 1449326359 9726509 281943024 1708330180 1811431878 1644910579 384600647 1862242417) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1957581622300476125) 1449326359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12774193407027728312) 9726509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3137423765453496154) 281943024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6553115840952163453) 1708330180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1138314470290885585) 1811431878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8948396245084088831) 1644910579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4191250031872305889) 384600647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6263943576613523827) 1862242417 2147483647).mpr (by norm_num)
theorem First16Slot1Cell21 : (word 1985146147 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1449326359 9726509 281943024 1708330180 1811431878 1644910579 384600647 1862242417) = (word 75806355 1117857098 2133860298 669544898 1923705499 1483680744 192330424 357173898) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12766949972518151859) 75806355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17613841953927939432) 1117857098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-212639275926748062) 2133860298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12650337750055805806) 669544898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4002930157697109465) 1923705499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14035729213040709936) 1483680744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-633714557804770615) 192330424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11857248081578768874) 357173898 2147483647).mpr (by norm_num)
theorem First16Slot1Cell20 : (word 861848941 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 75806355 1117857098 2133860298 669544898 1923705499 1483680744 192330424 357173898) = (word 1891616838 1481451210 1525792347 149423048 1149564892 1464331383 1874549766 632460473) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (37363831495085021) 1891616838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17131190501355075785) 1481451210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2716142942511063840) 1525792347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11378123896094561529) 149423048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (75368997757743220) 1149564892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11781813338718411479) 1464331383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4639611882615140140) 1874549766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10401970269084984069) 632460473 2147483647).mpr (by norm_num)
theorem First16Slot1Cell19 : (word 1629977144 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1891616838 1481451210 1525792347 149423048 1149564892 1464331383 1874549766 632460473) = (word 559183643 396836553 764582843 1182674269 711963612 1472142504 634484076 1658444748) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4696282469358067470) 559183643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23969243244416436043) 396836553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4662502867476252779) 764582843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14167531813995794204) 1182674269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5437497881328350420) 711963612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19634645197348311318) 1472142504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6203078217325473759) 634484076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10556713953836655865) 1658444748 2147483647).mpr (by norm_num)
theorem First16Slot1Cell18 : (word 513468455 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 559183643 396836553 764582843 1182674269 711963612 1472142504 634484076 1658444748) = (word 327608760 1708476787 131842253 1235912582 1806282912 976972215 645344956 1166099563) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10505680699491728487) 327608760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16619755945220297084) 1708476787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2307063833134076552) 131842253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10292279042677636352) 1235912582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5159093284154687322) 1806282912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12897651907853555086) 976972215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-773588136592680100) 645344956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10059875022992412248) 1166099563 2147483647).mpr (by norm_num)
theorem First16Slot1Cell17 : (word 1787905401 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 327608760 1708476787 131842253 1235912582 1806282912 976972215 645344956 1166099563) = (word 1392825042 1009774233 40213379 853211211 2075897418 922841569 734683481 166850569) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9146687101677080129) 1392825042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16255678503381394340) 1009774233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-974689883271253483) 40213379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11974109533644639725) 853211211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4737026815691438111) 2075897418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13375409400123191783) 922841569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-229050126165483238) 734683481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9552593965292629204) 166850569 2147483647).mpr (by norm_num)
theorem First16Slot1Cell16 : (word 1514797590 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1392825042 1009774233 40213379 853211211 2075897418 922841569 734683481 166850569) = (word 714395078 415021973 1371638996 1659418616 1725348410 433742676 1715475518 2086118626) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-210449002940063160) 714395078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13291468417087515485) 415021973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3970227446792282924) 1371638996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10639699739934268129) 1659418616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3163390920113093546) 1725348410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11171119542393556799) 433742676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2746456824009282658) 1715475518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7448308650283383391) 2086118626 2147483647).mpr (by norm_num)
theorem First16Slot1Cell15 : (word 816943314 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 714395078 415021973 1371638996 1659418616 1725348410 433742676 1715475518 2086118626) = (word 1193332672 1781508285 441712111 1622128981 310925866 1672288821 1213348116 1850650197) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7271029763807865382) 1193332672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27290327534815295517) 1781508285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2452495235918460694) 441712111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13292186081559646129) 1622128981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1666722662261776121) 310925866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18844925528226388569) 1672288821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3568665792252040145) 1213348116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12809983639765009875) 1850650197 2147483647).mpr (by norm_num)
theorem First16Slot1Cell14 : (word 1741965474 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1193332672 1781508285 441712111 1622128981 310925866 1672288821 1213348116 1850650197) = (word 494591898 649692831 500564865 471808650 1487719706 1623803159 843737057 980674290) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13361980455464110983) 494591898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22027001307814577314) 649692831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4218668539551320863) 500564865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14395201859819350754) 471808650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7085546897932901418) 1487719706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19036876986017914768) 1623803159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2487508806593595381) 843737057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12478783105091031219) 980674290 2147483647).mpr (by norm_num)
theorem First16Slot1Cell13 : (word 1266045690 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 494591898 649692831 500564865 471808650 1487719706 1623803159 843737057 980674290) = (word 357799724 2082804418 839015744 575090801 2097593346 498980117 96219032 1578522798) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4399610147376155798) 357799724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15095789478954338726) 2082804418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (272803998945245611) 839015744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10616820763754898423) 575090801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1006806237889133084) 2097593346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12163740540560556524) 498980117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1638034810880737185) 96219032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8547078845425758931) 1578522798 2147483647).mpr (by norm_num)
theorem First16Slot1Cell12 : (word 649219724 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 357799724 2082804418 839015744 575090801 2097593346 498980117 96219032 1578522798) = (word 739970777 150740244 581562658 675983860 1936655435 1099769091 321754570 593815114) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7915176256649575272) 739970777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15887227964338115007) 150740244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (392567735751840917) 581562658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11305619348992782374) 675983860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5382507183326623787) 1936655435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13337640082834424582) 1099769091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1906764618269799719) 321754570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9168764629271767188) 593815114 2147483647).mpr (by norm_num)
theorem First16Slot1Cell11 : (word 686750474 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 739970777 150740244 581562658 675983860 1936655435 1099769091 321754570 593815114) = (word 1645612897 82641039 1420268981 1739648517 1400279711 2079824941 1340659133 380326025) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2165013107688249527) 1645612897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11902418533655591772) 82641039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2909129753651378563) 1420268981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8758053437274011550) 1739648517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1200026423975731014) 1400279711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8798875224842950496) 2079824941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2715629564885278806) 1340659133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7406087329076209192) 380326025 2147483647).mpr (by norm_num)
theorem First16Slot1Cell10 : (word 1624452120 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1645612897 82641039 1420268981 1739648517 1400279711 2079824941 1340659133 380326025) = (word 798560718 1768290581 966128021 780435275 1021219358 1318641975 1641840409 1778689547) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1008041467486952818) 798560718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22852361364185165286) 1768290581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3450719320027372468) 966128021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14282347645255700546) 780435275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3843371867971896682) 1021219358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16436285580664769510) 1318641975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3283690224482810208) 1641840409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12950830106335475534) 1778689547 2147483647).mpr (by norm_num)
theorem First16Slot1Cell9 : (word 1581395875 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 798560718 1768290581 966128021 780435275 1021219358 1318641975 1641840409 1778689547) = (word 2014032874 452232827 1677166505 604853694 1254632747 199146266 408451909 1540066705) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6981871530152762815) 2014032874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24330546059430697215) 452232827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-848115277777223586) 1677166505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14310170005123986977) 604853694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3422709804562907638) 1254632747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19835556939238121267) 199146266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1760025682072485684) 408451909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11721685695053690749) 1540066705 2147483647).mpr (by norm_num)
theorem First16Slot1Cell8 : (word 1884621250 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2014032874 452232827 1677166505 604853694 1254632747 199146266 408451909 1540066705) = (word 52093276 952004444 1978296195 1041896203 936572550 1098832571 2035020159 1069851630) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1717620829568151693) 52093276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17872043015824076411) 952004444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4848489707880304668) 1978296195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9446497961789401944) 1041896203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1320707949989643458) 936572550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13829884654458739989) 1098832571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4879030649134012530) 2035020159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9045657614980178067) 1069851630 2147483647).mpr (by norm_num)
theorem First16Slot1Cell7 : (word 1988556544 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 52093276 952004444 1978296195 1041896203 936572550 1098832571 2035020159 1069851630) = (word 371359008 1510505153 953346290 1970817675 26979774 408756828 1750614290 1148144337) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-886769761390731795) 371359008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26561976896244566073) 1510505153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1570512840634908347) 953346290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12862597216869943935) 1970817675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (376748230339639476) 26979774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18222597865712503276) 408756828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4463435014888334355) 1750614290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11825119721260893015) 1148144337 2147483647).mpr (by norm_num)
theorem First16Slot1Cell6 : (word 159312846 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 371359008 1510505153 953346290 1970817675 26979774 408756828 1750614290 1148144337) = (word 623809972 369565512 139241313 146973042 1218009050 2034058067 2131577066 1097121840) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7491691534537047750) 623809972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22799009375697136332) 369565512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1833148910601898541) 139241313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11254198924130696409) 146973042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3999748998534707993) 1218009050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16596998915309731368) 2034058067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-426775826832968288) 2131577066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10583315069433923127) 1097121840 2147483647).mpr (by norm_num)
theorem First16Slot1Cell5 : (word 932463725 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 623809972 369565512 139241313 146973042 1218009050 2034058067 2131577066 1097121840) = (word 1476131888 1591046095 316476282 321553054 665687862 1072621563 118329830 1217601509) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1982381589459261620) 1476131888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19727907068624386530) 1591046095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (439028378833358722) 316476282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12155356540886942173) 321553054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1778339053504150353) 665687862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15948835122154020322) 1072621563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2486740762176796365) 118329830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8864307388552474286) 1217601509 2147483647).mpr (by norm_num)
theorem First16Slot1Cell4 : (word 2010248770 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1476131888 1591046095 316476282 321553054 665687862 1072621563 118329830 1217601509) = (word 1539790942 1191707658 669282959 588554276 503669295 5206961 1891859868 112700332) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6765866924500731746) 1539790942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11198291928614919597) 1191707658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1047779336096489966) 669282959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9334896899808571799) 588554276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3604275261290361678) 503669295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11750978974634195314) 5206961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-261922718049857469) 1891859868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7131047351401744409) 112700332 2147483647).mpr (by norm_num)
theorem First16Slot1Cell3 : (word 682425963 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1539790942 1191707658 669282959 588554276 503669295 5206961 1891859868 112700332) = (word 812053230 1414722510 1856546917 384043966 464157985 205577668 852472440 1368261515) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5369310119527953591) 812053230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17577263532405488559) 1414722510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4607900704546459095) 1856546917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8745789936346953860) 384043966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5790238204144934704) 464157985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13797885978994081118) 205577668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4379734611907825566) 852472440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6064435995204098746) 1368261515 2147483647).mpr (by norm_num)
theorem First16Slot1Cell2 : (word 665934068 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 812053230 1414722510 1856546917 384043966 464157985 205577668 852472440 1368261515) = (word 999577075 1121539948 969630250 547029595 1984084343 1856938223 1143241757 1015127297) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1808204184227125708) 999577075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18845152544614415007) 1121539948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1534122407402850755) 969630250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9106272973208882254) 547029595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1554990067835234323) 1984084343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14459874173047474951) 1856938223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3738500567197079346) 1143241757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8467028424098038276) 1015127297 2147483647).mpr (by norm_num)
theorem First16Slot1Cell1 : (word 339621500 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 999577075 1121539948 969630250 547029595 1984084343 1856938223 1143241757 1015127297) = (word 1718060310 1549037517 2103155026 485544460 145950812 1724027143 798853075 913714482) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2554401297825684996) 1718060310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20667167088080806362) 1549037517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2153496614052173261) 2103155026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14134598420700099913) 485544460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (718207970101681068) 145950812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16628581445895021458) 1724027143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3623770084780611696) 798853075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11145981208823412602) 913714482 2147483647).mpr (by norm_num)
theorem First16Slot1Cell0 : (word 114521907 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1718060310 1549037517 2103155026 485544460 145950812 1724027143 798853075 913714482) = (word 1313712266 1439061633 555711716 306030836 214557779 1761291480 250480078 1778935678) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1025107165179708515) 1313712266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20487864493495242259) 1439061633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (816361592520631246) 555711716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12575797348911890131) 306030836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-118365080750199513) 214557779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17216791381647721407) 1761291480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3094394502443108094) 250480078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11091397191903693190) 1778935678 2147483647).mpr (by norm_num)
def First16Slot1Tail29 : List WideExact := []
theorem First16Slot1Horner29 : horner PinnedGamma First16Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First16Slot1Tail28 : List WideExact := (word 1185677518 819888186 1432573365 1317884008 0 0 0 0) :: First16Slot1Tail29
theorem First16Slot1Horner28 : horner PinnedGamma First16Slot1Tail28 = (word 1185677518 819888186 1432573365 1317884008 0 0 0 0) := by
  rw [First16Slot1Tail28]
  exact horner_step _ _ _ _ _ First16Slot1Horner29 First16Slot1Cell28
def First16Slot1Tail27 : List WideExact := (word 240797992 154139966 183598075 1155673902 0 0 0 0) :: First16Slot1Tail28
theorem First16Slot1Horner27 : horner PinnedGamma First16Slot1Tail27 = (word 647749109 1785772025 1312669615 445433222 1126945040 1509636507 963852386 2064744103) := by
  rw [First16Slot1Tail27]
  exact horner_step _ _ _ _ _ First16Slot1Horner28 First16Slot1Cell27
def First16Slot1Tail26 : List WideExact := (word 21778968 1916323189 838583092 159104161 0 0 0 0) :: First16Slot1Tail27
theorem First16Slot1Horner26 : horner PinnedGamma First16Slot1Tail26 = (word 1113664355 715184707 1794534549 1877643803 61595096 744480284 275338497 1913691180) := by
  rw [First16Slot1Tail26]
  exact horner_step _ _ _ _ _ First16Slot1Horner27 First16Slot1Cell26
def First16Slot1Tail25 : List WideExact := (word 1606055999 0 0 0 0 0 0 0) :: First16Slot1Tail26
theorem First16Slot1Horner25 : horner PinnedGamma First16Slot1Tail25 = (word 801633923 42219936 914874961 1877269982 787110750 556411003 1495567229 2003881227) := by
  rw [First16Slot1Tail25]
  exact horner_step _ _ _ _ _ First16Slot1Horner26 First16Slot1Cell25
def First16Slot1Tail24 : List WideExact := (word 680833510 0 0 0 0 0 0 0) :: First16Slot1Tail25
theorem First16Slot1Horner24 : horner PinnedGamma First16Slot1Tail24 = (word 540095384 177096189 1550829188 1252346882 1029839464 164236898 628695276 2046824757) := by
  rw [First16Slot1Tail24]
  exact horner_step _ _ _ _ _ First16Slot1Horner25 First16Slot1Cell24
def First16Slot1Tail23 : List WideExact := (word 1791951784 0 0 0 0 0 0 0) :: First16Slot1Tail24
theorem First16Slot1Horner23 : horner PinnedGamma First16Slot1Tail23 = (word 568496699 887071389 1737810933 360572828 789252895 205120013 312300779 422316151) := by
  rw [First16Slot1Tail23]
  exact horner_step _ _ _ _ _ First16Slot1Horner24 First16Slot1Cell23
def First16Slot1Tail22 : List WideExact := (word 2125522646 0 0 0 0 0 0 0) :: First16Slot1Tail23
theorem First16Slot1Horner22 : horner PinnedGamma First16Slot1Tail22 = (word 1449326359 9726509 281943024 1708330180 1811431878 1644910579 384600647 1862242417) := by
  rw [First16Slot1Tail22]
  exact horner_step _ _ _ _ _ First16Slot1Horner23 First16Slot1Cell22
def First16Slot1Tail21 : List WideExact := (word 1985146147 0 0 0 0 0 0 0) :: First16Slot1Tail22
theorem First16Slot1Horner21 : horner PinnedGamma First16Slot1Tail21 = (word 75806355 1117857098 2133860298 669544898 1923705499 1483680744 192330424 357173898) := by
  rw [First16Slot1Tail21]
  exact horner_step _ _ _ _ _ First16Slot1Horner22 First16Slot1Cell21
def First16Slot1Tail20 : List WideExact := (word 861848941 0 0 0 0 0 0 0) :: First16Slot1Tail21
theorem First16Slot1Horner20 : horner PinnedGamma First16Slot1Tail20 = (word 1891616838 1481451210 1525792347 149423048 1149564892 1464331383 1874549766 632460473) := by
  rw [First16Slot1Tail20]
  exact horner_step _ _ _ _ _ First16Slot1Horner21 First16Slot1Cell20
def First16Slot1Tail19 : List WideExact := (word 1629977144 0 0 0 0 0 0 0) :: First16Slot1Tail20
theorem First16Slot1Horner19 : horner PinnedGamma First16Slot1Tail19 = (word 559183643 396836553 764582843 1182674269 711963612 1472142504 634484076 1658444748) := by
  rw [First16Slot1Tail19]
  exact horner_step _ _ _ _ _ First16Slot1Horner20 First16Slot1Cell19
def First16Slot1Tail18 : List WideExact := (word 513468455 0 0 0 0 0 0 0) :: First16Slot1Tail19
theorem First16Slot1Horner18 : horner PinnedGamma First16Slot1Tail18 = (word 327608760 1708476787 131842253 1235912582 1806282912 976972215 645344956 1166099563) := by
  rw [First16Slot1Tail18]
  exact horner_step _ _ _ _ _ First16Slot1Horner19 First16Slot1Cell18
def First16Slot1Tail17 : List WideExact := (word 1787905401 0 0 0 0 0 0 0) :: First16Slot1Tail18
theorem First16Slot1Horner17 : horner PinnedGamma First16Slot1Tail17 = (word 1392825042 1009774233 40213379 853211211 2075897418 922841569 734683481 166850569) := by
  rw [First16Slot1Tail17]
  exact horner_step _ _ _ _ _ First16Slot1Horner18 First16Slot1Cell17
def First16Slot1Tail16 : List WideExact := (word 1514797590 0 0 0 0 0 0 0) :: First16Slot1Tail17
theorem First16Slot1Horner16 : horner PinnedGamma First16Slot1Tail16 = (word 714395078 415021973 1371638996 1659418616 1725348410 433742676 1715475518 2086118626) := by
  rw [First16Slot1Tail16]
  exact horner_step _ _ _ _ _ First16Slot1Horner17 First16Slot1Cell16
def First16Slot1Tail15 : List WideExact := (word 816943314 0 0 0 0 0 0 0) :: First16Slot1Tail16
theorem First16Slot1Horner15 : horner PinnedGamma First16Slot1Tail15 = (word 1193332672 1781508285 441712111 1622128981 310925866 1672288821 1213348116 1850650197) := by
  rw [First16Slot1Tail15]
  exact horner_step _ _ _ _ _ First16Slot1Horner16 First16Slot1Cell15
def First16Slot1Tail14 : List WideExact := (word 1741965474 0 0 0 0 0 0 0) :: First16Slot1Tail15
theorem First16Slot1Horner14 : horner PinnedGamma First16Slot1Tail14 = (word 494591898 649692831 500564865 471808650 1487719706 1623803159 843737057 980674290) := by
  rw [First16Slot1Tail14]
  exact horner_step _ _ _ _ _ First16Slot1Horner15 First16Slot1Cell14
def First16Slot1Tail13 : List WideExact := (word 1266045690 0 0 0 0 0 0 0) :: First16Slot1Tail14
theorem First16Slot1Horner13 : horner PinnedGamma First16Slot1Tail13 = (word 357799724 2082804418 839015744 575090801 2097593346 498980117 96219032 1578522798) := by
  rw [First16Slot1Tail13]
  exact horner_step _ _ _ _ _ First16Slot1Horner14 First16Slot1Cell13
def First16Slot1Tail12 : List WideExact := (word 649219724 0 0 0 0 0 0 0) :: First16Slot1Tail13
theorem First16Slot1Horner12 : horner PinnedGamma First16Slot1Tail12 = (word 739970777 150740244 581562658 675983860 1936655435 1099769091 321754570 593815114) := by
  rw [First16Slot1Tail12]
  exact horner_step _ _ _ _ _ First16Slot1Horner13 First16Slot1Cell12
def First16Slot1Tail11 : List WideExact := (word 686750474 0 0 0 0 0 0 0) :: First16Slot1Tail12
theorem First16Slot1Horner11 : horner PinnedGamma First16Slot1Tail11 = (word 1645612897 82641039 1420268981 1739648517 1400279711 2079824941 1340659133 380326025) := by
  rw [First16Slot1Tail11]
  exact horner_step _ _ _ _ _ First16Slot1Horner12 First16Slot1Cell11
def First16Slot1Tail10 : List WideExact := (word 1624452120 0 0 0 0 0 0 0) :: First16Slot1Tail11
theorem First16Slot1Horner10 : horner PinnedGamma First16Slot1Tail10 = (word 798560718 1768290581 966128021 780435275 1021219358 1318641975 1641840409 1778689547) := by
  rw [First16Slot1Tail10]
  exact horner_step _ _ _ _ _ First16Slot1Horner11 First16Slot1Cell10
def First16Slot1Tail9 : List WideExact := (word 1581395875 0 0 0 0 0 0 0) :: First16Slot1Tail10
theorem First16Slot1Horner9 : horner PinnedGamma First16Slot1Tail9 = (word 2014032874 452232827 1677166505 604853694 1254632747 199146266 408451909 1540066705) := by
  rw [First16Slot1Tail9]
  exact horner_step _ _ _ _ _ First16Slot1Horner10 First16Slot1Cell9
def First16Slot1Tail8 : List WideExact := (word 1884621250 0 0 0 0 0 0 0) :: First16Slot1Tail9
theorem First16Slot1Horner8 : horner PinnedGamma First16Slot1Tail8 = (word 52093276 952004444 1978296195 1041896203 936572550 1098832571 2035020159 1069851630) := by
  rw [First16Slot1Tail8]
  exact horner_step _ _ _ _ _ First16Slot1Horner9 First16Slot1Cell8
def First16Slot1Tail7 : List WideExact := (word 1988556544 0 0 0 0 0 0 0) :: First16Slot1Tail8
theorem First16Slot1Horner7 : horner PinnedGamma First16Slot1Tail7 = (word 371359008 1510505153 953346290 1970817675 26979774 408756828 1750614290 1148144337) := by
  rw [First16Slot1Tail7]
  exact horner_step _ _ _ _ _ First16Slot1Horner8 First16Slot1Cell7
def First16Slot1Tail6 : List WideExact := (word 159312846 0 0 0 0 0 0 0) :: First16Slot1Tail7
theorem First16Slot1Horner6 : horner PinnedGamma First16Slot1Tail6 = (word 623809972 369565512 139241313 146973042 1218009050 2034058067 2131577066 1097121840) := by
  rw [First16Slot1Tail6]
  exact horner_step _ _ _ _ _ First16Slot1Horner7 First16Slot1Cell6
def First16Slot1Tail5 : List WideExact := (word 932463725 0 0 0 0 0 0 0) :: First16Slot1Tail6
theorem First16Slot1Horner5 : horner PinnedGamma First16Slot1Tail5 = (word 1476131888 1591046095 316476282 321553054 665687862 1072621563 118329830 1217601509) := by
  rw [First16Slot1Tail5]
  exact horner_step _ _ _ _ _ First16Slot1Horner6 First16Slot1Cell5
def First16Slot1Tail4 : List WideExact := (word 2010248770 0 0 0 0 0 0 0) :: First16Slot1Tail5
theorem First16Slot1Horner4 : horner PinnedGamma First16Slot1Tail4 = (word 1539790942 1191707658 669282959 588554276 503669295 5206961 1891859868 112700332) := by
  rw [First16Slot1Tail4]
  exact horner_step _ _ _ _ _ First16Slot1Horner5 First16Slot1Cell4
def First16Slot1Tail3 : List WideExact := (word 682425963 0 0 0 0 0 0 0) :: First16Slot1Tail4
theorem First16Slot1Horner3 : horner PinnedGamma First16Slot1Tail3 = (word 812053230 1414722510 1856546917 384043966 464157985 205577668 852472440 1368261515) := by
  rw [First16Slot1Tail3]
  exact horner_step _ _ _ _ _ First16Slot1Horner4 First16Slot1Cell3
def First16Slot1Tail2 : List WideExact := (word 665934068 0 0 0 0 0 0 0) :: First16Slot1Tail3
theorem First16Slot1Horner2 : horner PinnedGamma First16Slot1Tail2 = (word 999577075 1121539948 969630250 547029595 1984084343 1856938223 1143241757 1015127297) := by
  rw [First16Slot1Tail2]
  exact horner_step _ _ _ _ _ First16Slot1Horner3 First16Slot1Cell2
def First16Slot1Tail1 : List WideExact := (word 339621500 0 0 0 0 0 0 0) :: First16Slot1Tail2
theorem First16Slot1Horner1 : horner PinnedGamma First16Slot1Tail1 = (word 1718060310 1549037517 2103155026 485544460 145950812 1724027143 798853075 913714482) := by
  rw [First16Slot1Tail1]
  exact horner_step _ _ _ _ _ First16Slot1Horner2 First16Slot1Cell1
def First16Slot1Tail0 : List WideExact := (word 114521907 0 0 0 0 0 0 0) :: First16Slot1Tail1
theorem First16Slot1Horner0 : horner PinnedGamma First16Slot1Tail0 = (word 1313712266 1439061633 555711716 306030836 214557779 1761291480 250480078 1778935678) := by
  rw [First16Slot1Tail0]
  exact horner_step _ _ _ _ _ First16Slot1Horner1 First16Slot1Cell0
theorem First16Slot1Spine : List.ofFn First16Slot1 = First16Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First16Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨252307,by omega⟩ : Fin 262144) 1) = (word 1313712266 1439061633 555711716 306030836 214557779 1761291480 250480078 1778935678) := by
  rw [first_batched_horner,First16Word1,First16Slot1Spine,First16Slot1Horner0]
#print axioms First16Slot1Actual
end AspisRefine.PinnedArithmetic
