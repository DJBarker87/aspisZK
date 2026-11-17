import AspisPinnedFirst21Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First21Slot3Cell28 : (word 1478895671 592397010 1929876004 2088493171 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1478895671 592397010 1929876004 2088493171 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First21Slot3Cell27 : (word 1310127156 187016595 663597027 669534428 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1478895671 592397010 1929876004 2088493171 0 0 0 0) = (word 1660176063 149827863 524854285 1938549431 1008521772 645636800 1706198029 380368089) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1140406253330409052) 1660176063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13720967847756749301) 149827863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2756071349771932536) 524854285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6865345143671534757) 1938549431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (650671538706417034) 1008521772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8781270386546373878) 645636800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1511193038045632494) 1706198029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8391686467969183764) 380368089 2147483647).mpr (by norm_num)
theorem First21Slot3Cell26 : (word 626628549 189324724 690646333 302055054 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1660176063 149827863 524854285 1938549431 1008521772 645636800 1706198029 380368089) = (word 185751575 2066690249 1795650584 1223665586 715355382 1496873367 247220099 1766637033) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-981767070103226371) 185751575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20125476794047861694) 2066690249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3809435581957261603) 1795650584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10956469561151799720) 1223665586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4094343945721439413) 715355382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14286585273305280091) 1496873367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2290859710039375353) 247220099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9621423478511004301) 1766637033 2147483647).mpr (by norm_num)
theorem First21Slot3Cell25 : (word 1740480024 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 185751575 2066690249 1795650584 1223665586 715355382 1496873367 247220099 1766637033) = (word 987823338 1628891477 872484477 1560227189 877795274 1255013988 590100904 893809819) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11738348864251430624) 987823338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20580416698806321516) 1628891477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3655345415639410414) 872484477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13165153638422094460) 1560227189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8862904590009314987) 877795274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16412250619353886826) 1255013988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-393755297331935649) 590100904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12664901226312297336) 893809819 2147483647).mpr (by norm_num)
theorem First21Slot3Cell24 : (word 408387719 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 987823338 1628891477 872484477 1560227189 877795274 1255013988 590100904 893809819) = (word 332627301 1305924446 2036896643 1840265101 638140082 1255736362 1498463020 278353148) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7662656582026399609) 332627301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17836977923937237381) 1305924446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1023635794560945618) 2036896643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12286899839306337007) 1840265101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3748112949180288912) 638140082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14529310584418340393) 1255736362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-317557323883012971) 1498463020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10796418119391652562) 278353148 2147483647).mpr (by norm_num)
theorem First21Slot3Cell23 : (word 90650001 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 332627301 1305924446 2036896643 1840265101 638140082 1255736362 1498463020 278353148) = (word 1755763965 899409068 1909717625 1552032657 371593867 11488834 239887601 827901706) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1260236010388629263) 1755763965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24271104058273780623) 899409068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (994790287059947900) 1909717625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13033204230880732971) 1552032657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (83908070565076647) 371593867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16515834253452721855) 11488834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2689276346695675843) 239887601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12368527317361564391) 827901706 2147483647).mpr (by norm_num)
theorem First21Slot3Cell22 : (word 831071300 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1755763965 899409068 1909717625 1552032657 371593867 11488834 239887601 827901706) = (word 542200708 1596772079 1782154890 1749414020 1676123133 431413686 1171657919 1114956040) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2524172975588989078) 542200708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17004650158567424121) 1596772079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2998166423177676182) 1782154890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8694773386333772763) 1749414020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-205202306439206704) 1676123133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12393175689736227442) 431413686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2590021663507799753) 1171657919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9317555067942316823) 1114956040 2147483647).mpr (by norm_num)
theorem First21Slot3Cell21 : (word 1485950264 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 542200708 1596772079 1782154890 1749414020 1676123133 431413686 1171657919 1114956040) = (word 403409081 2109060382 655642579 1916148245 1756259229 1402987981 74813299 997957) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4270218564619648244) 403409081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25050041780349596811) 2109060382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2517813648495356794) 655642579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13599337103061221373) 1916148245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1581257463115422160) 1756259229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17530868544064689580) 1402987981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3616021750457314867) 74813299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12563264833758944423) 997957 2147483647).mpr (by norm_num)
theorem First21Slot3Cell20 : (word 322087540 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 403409081 2109060382 655642579 1916148245 1756259229 1402987981 74813299 997957) = (word 28097948 754277903 1761110797 2005451749 1089511694 390180869 498871622 1997817373) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6675303052377612510) 28097948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14739459367210005925) 754277903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-520115682081763336) 1761110797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12776849659463715263) 2005451749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3532590959487536491) 1089511694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11667802554651702989) 390180869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-600334630035009637) 498871622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10644488313125380777) 1997817373 2147483647).mpr (by norm_num)
theorem First21Slot3Cell19 : (word 1100180139 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 28097948 754277903 1761110797 2005451749 1089511694 390180869 498871622 1997817373) = (word 2045967001 997907772 1271852726 824966856 231963957 450455565 1749940119 426770601) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11993585319785625800) 2045967001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21742215725695836468) 997907772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1063074676100528055) 1271852726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10878589004710344870) 824966856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7187285167473411898) 231963957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14421503266696361578) 450455565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (565277384800824837) 1749940119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12246476851262229767) 426770601 2147483647).mpr (by norm_num)
theorem First21Slot3Cell18 : (word 1490283032 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2045967001 997907772 1271852726 824966856 231963957 450455565 1749940119 426770601) = (word 503913318 1155230011 783182682 652035804 1120248980 1769399282 362469788 1600541709) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3855690230938257337) 503913318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20463342740371053980) 1155230011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4336787350522671389) 783182682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10309316258226056658) 652035804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5171159832337471395) 1120248980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16045167648662560257) 1769399282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4385096094252850759) 362469788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8369594259088132295) 1600541709 2147483647).mpr (by norm_num)
theorem First21Slot3Cell17 : (word 1871363204 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 503913318 1155230011 783182682 652035804 1120248980 1769399282 362469788 1600541709) = (word 855933052 1289232938 1762313125 1565507279 1953025024 1309386569 321516632 1863961251) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9813499277326574671) 855933052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15841911458467452180) 1289232938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2416335459537134529) 1762313125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11512475645607587736) 1565507279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5705371561406241172) 1953025024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13541472434031539305) 1309386569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-217584960495420139) 321516632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10077030484567142134) 1863961251 2147483647).mpr (by norm_num)
theorem First21Slot3Cell16 : (word 1950288932 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 855933052 1289232938 1762313125 1565507279 1953025024 1309386569 321516632 1863961251) = (word 1221359937 285683299 1563280454 934958744 1760942776 444182314 690936310 1141198347) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10166553635149173095) 1221359937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23236318994118423639) 285683299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (560358682842377669) 1563280454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14712525685472071235) 934958744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5158103270616440341) 1760942776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17447159974143207433) 444182314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2064201530325848384) 690936310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14069120889044480056) 1141198347 2147483647).mpr (by norm_num)
theorem First21Slot3Cell15 : (word 87636852 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1221359937 285683299 1563280454 934958744 1760942776 444182314 690936310 1141198347) = (word 1450666710 2088029887 742570477 1682731374 1450592757 869416318 1009646557 1387129468) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1191721369569911966) 1450666710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18868577318677217416) 2088029887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4851799335426891352) 742570477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10157497888492426342) 1682731374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1842127597154414433) 1450592757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13208481476099069348) 869416318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4965654512021463788) 1009646557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9621945585093173611) 1387129468 2147483647).mpr (by norm_num)
theorem First21Slot3Cell14 : (word 2125003156 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1450666710 2088029887 742570477 1682731374 1450592757 869416318 1009646557 1387129468) = (word 451887382 1469319574 45824214 26837964 543441178 1796955434 1118123762 178542434) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8426990323052011726) 451887382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22675298083753319074) 1469319574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (426297973096722775) 45824214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14806601003199252853) 26837964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3441991498299796693) 543441178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18685696670409785577) 1796955434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (803696241339177984) 1118123762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12321623067668640148) 178542434 2147483647).mpr (by norm_num)
theorem First21Slot3Cell13 : (word 1772503303 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 451887382 1469319574 45824214 26837964 543441178 1796955434 1118123762 178542434) = (word 1540492570 602668682 1323089043 900380032 1906819776 1963824282 673375520 1317351515) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1088224939153663299) 1540492570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11577987156589769364) 602668682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1412066671634541852) 1323089043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9435084960089925102) 900380032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-129904131463526146) 1906819776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11067322603325589006) 1963824282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (361104499812407262) 673375520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6053695802369316822) 1317351515 2147483647).mpr (by norm_num)
theorem First21Slot3Cell12 : (word 2076955474 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1540492570 602668682 1323089043 900380032 1906819776 1963824282 673375520 1317351515) = (word 430730363 1226536093 1161455314 971415230 1018315630 1514108435 841669202 58004399) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4758762656821577899) 430730363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20796476578611829266) 1226536093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2406198570847917342) 1161455314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14207109744125216935) 971415230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (59398067254474490) 1018315630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16509991800207895021) 1514108435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3292886096551443815) 841669202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12405075194751072088) 58004399 2147483647).mpr (by norm_num)
theorem First21Slot3Cell11 : (word 1668275047 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 430730363 1226536093 1161455314 971415230 1018315630 1514108435 841669202 58004399) = (word 280674574 1134761191 1590272107 1629050244 1755107685 495263196 1770050746 462293492) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-681600812377058890) 280674574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16080470151028307989) 1134761191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (837009356763320645) 1590272107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10869057298415487349) 1629050244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (454818449571259253) 1755107685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12084828406384508681) 495263196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2026995582651738430) 1770050746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9110018740802778724) 462293492 2147483647).mpr (by norm_num)
theorem First21Slot3Cell10 : (word 162264694 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 280674574 1134761191 1590272107 1629050244 1755107685 495263196 1770050746 462293492) = (word 753631029 1198078828 1357885388 1682905132 915133475 1183221974 301053272 868871542) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (598791443096327147) 753631029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24866994989242424069) 1198078828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4081212880578997456) 1357885388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12842463213066643370) 1682905132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2338789162001480559) 915133475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16427406283257334494) 1183221974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4885953945699412707) 301053272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11350998835447741146) 868871542 2147483647).mpr (by norm_num)
theorem First21Slot3Cell9 : (word 1462895421 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 753631029 1198078828 1357885388 1682905132 915133475 1183221974 301053272 868871542) = (word 51580739 838235561 2073866724 882755795 533196569 754446760 892021109 1406122921) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7343294114384556685) 51580739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17444250479940442847) 838235561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-511773813754490614) 2073866724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11367209236030089131) 882755795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3749766161653587964) 533196569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13068366313422822861) 754446760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (258015601971288528) 892021109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11018731803819831107) 1406122921 2147483647).mpr (by norm_num)
theorem First21Slot3Cell8 : (word 344906223 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 51580739 838235561 2073866724 882755795 533196569 754446760 892021109 1406122921) = (word 1601718270 2138152492 450183718 571013 1217147588 1123920324 1392388911 1518824980) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4499444582117096956) 1601718270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20296984765985644018) 2138152492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-51062139858709596) 450183718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9677520005917166635) 571013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3222237932660485267) 1217147588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13994283508438289496) 1123920324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2743858115070255705) 1392388911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10114181644224944342) 1518824980 2147483647).mpr (by norm_num)
theorem First21Slot3Cell7 : (word 77671947 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1601718270 2138152492 450183718 571013 1217147588 1123920324 1392388911 1518824980) = (word 1659872345 1980352102 2123220547 1293357886 1536767559 253850654 1175671655 243848816) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3481166248206741281) 1659872345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20070412418444487391) 1980352102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (965444096455991727) 2123220547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13366826196119457798) 1293357886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-853783627575872089) 1536767559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18636649497431382054) 253850654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2717084892913026758) 1175671655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9236303790631351221) 243848816 2147483647).mpr (by norm_num)
theorem First21Slot3Cell6 : (word 1216523725 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1659872345 1980352102 2123220547 1293357886 1536767559 253850654 1175671655 243848816) = (word 1311780518 451511665 2029241612 1248987872 1514726430 1021722669 1289159710 1477560776) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3995714104777567496) 1311780518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24044907197958204933) 451511665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6279641901283425016) 2029241612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13457050350681846496) 1248987872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4189867833070327533) 1514726430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17744511321524922905) 1021722669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6358034867659109904) 1289159710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11325738849205195474) 1477560776 2147483647).mpr (by norm_num)
theorem First21Slot3Cell5 : (word 1637988655 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1311780518 451511665 2029241612 1248987872 1514726430 1021722669 1289159710 1477560776) = (word 1792124220 1871923086 2016142464 1689130401 1582239193 654613665 611616730 1311464651) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2606443291898967560) 1792124220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25663343385058361820) 1871923086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3872492586886245765) 2016142464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13461817096950914808) 1689130401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1140402947300524281) 1582239193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18223340528080518476) 654613665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5028398988741811039) 611616730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12855276012813754864) 1311464651 2147483647).mpr (by norm_num)
theorem First21Slot3Cell4 : (word 865757702 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1792124220 1871923086 2016142464 1689130401 1582239193 654613665 611616730 1311464651) = (word 2033737054 1704649258 1176602517 765240064 671189143 1847875320 1093444473 1653108644) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4914696107161722492) 2033737054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24848060351555488683) 1704649258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3263764459843950237) 1176602517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14906155663605499850) 765240064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1441128128247145117) 671189143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19117032219240671212) 1847875320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3678639769724802230) 1093444473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13639476885727879093) 1653108644 2147483647).mpr (by norm_num)
theorem First21Slot3Cell3 : (word 1318958233 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2033737054 1704649258 1176602517 765240064 671189143 1847875320 1093444473 1653108644) = (word 1227504326 1513935796 2052115251 413610394 1596573487 1790274116 437697388 1826966877) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6630827936851879799) 1227504326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22806617157636067519) 1513935796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-353422338196241743) 2052115251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15011236676666257700) 413610394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2353999062459485558) 1596573487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20192435782708987784) 1790274116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1439045351538799405) 437697388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12432366142408099605) 1826966877 2147483647).mpr (by norm_num)
theorem First21Slot3Cell2 : (word 1217976390 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1227504326 1513935796 2052115251 413610394 1596573487 1790274116 437697388 1826966877) = (word 2138397135 1374389815 359326345 711351508 124318867 330689326 540772842 1736102328) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5825392745066970754) 2138397135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22556464894208258963) 1374389815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1050833585004626785) 359326345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14659894870412462948) 711351508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3077147283510171935) 124318867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18469619548736938219) 330689326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3794307952126155764) 540772842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13002993955104816510) 1736102328 2147483647).mpr (by norm_num)
theorem First21Slot3Cell1 : (word 446871804 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2138397135 1374389815 359326345 711351508 124318867 330689326 540772842 1736102328) = (word 276298117 1547735200 1419703696 1707153511 1161855561 1075644924 851655021 1735219384) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7859735694000864904) 276298117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14406808754456758311) 1547735200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-410609001567059203) 1419703696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9007475751510810996) 1707153511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3409900090471133588) 1161855561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14005476826665853961) 1075644924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-272569878587378906) 851655021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7504974099062410331) 1735219384 2147483647).mpr (by norm_num)
theorem First21Slot3Cell0 : (word 285946297 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 276298117 1547735200 1419703696 1707153511 1161855561 1075644924 851655021 1735219384) = (word 1501409883 1867737584 1493268325 727276830 1798913136 1591360016 1592647406 1234128582) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10897204597521973745) 1501409883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23130096594729709904) 1867737584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1732660001851784811) 1493268325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13529390215857521579) 727276830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6518611723767332327) 1798913136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17187793553310063541) 1591360016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (360045293077502044) 1592647406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12924087962233742262) 1234128582 2147483647).mpr (by norm_num)
def First21Slot3Tail29 : List WideExact := []
theorem First21Slot3Horner29 : horner PinnedGamma First21Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First21Slot3Tail28 : List WideExact := (word 1478895671 592397010 1929876004 2088493171 0 0 0 0) :: First21Slot3Tail29
theorem First21Slot3Horner28 : horner PinnedGamma First21Slot3Tail28 = (word 1478895671 592397010 1929876004 2088493171 0 0 0 0) := by
  rw [First21Slot3Tail28]
  exact horner_step _ _ _ _ _ First21Slot3Horner29 First21Slot3Cell28
def First21Slot3Tail27 : List WideExact := (word 1310127156 187016595 663597027 669534428 0 0 0 0) :: First21Slot3Tail28
theorem First21Slot3Horner27 : horner PinnedGamma First21Slot3Tail27 = (word 1660176063 149827863 524854285 1938549431 1008521772 645636800 1706198029 380368089) := by
  rw [First21Slot3Tail27]
  exact horner_step _ _ _ _ _ First21Slot3Horner28 First21Slot3Cell27
def First21Slot3Tail26 : List WideExact := (word 626628549 189324724 690646333 302055054 0 0 0 0) :: First21Slot3Tail27
theorem First21Slot3Horner26 : horner PinnedGamma First21Slot3Tail26 = (word 185751575 2066690249 1795650584 1223665586 715355382 1496873367 247220099 1766637033) := by
  rw [First21Slot3Tail26]
  exact horner_step _ _ _ _ _ First21Slot3Horner27 First21Slot3Cell26
def First21Slot3Tail25 : List WideExact := (word 1740480024 0 0 0 0 0 0 0) :: First21Slot3Tail26
theorem First21Slot3Horner25 : horner PinnedGamma First21Slot3Tail25 = (word 987823338 1628891477 872484477 1560227189 877795274 1255013988 590100904 893809819) := by
  rw [First21Slot3Tail25]
  exact horner_step _ _ _ _ _ First21Slot3Horner26 First21Slot3Cell25
def First21Slot3Tail24 : List WideExact := (word 408387719 0 0 0 0 0 0 0) :: First21Slot3Tail25
theorem First21Slot3Horner24 : horner PinnedGamma First21Slot3Tail24 = (word 332627301 1305924446 2036896643 1840265101 638140082 1255736362 1498463020 278353148) := by
  rw [First21Slot3Tail24]
  exact horner_step _ _ _ _ _ First21Slot3Horner25 First21Slot3Cell24
def First21Slot3Tail23 : List WideExact := (word 90650001 0 0 0 0 0 0 0) :: First21Slot3Tail24
theorem First21Slot3Horner23 : horner PinnedGamma First21Slot3Tail23 = (word 1755763965 899409068 1909717625 1552032657 371593867 11488834 239887601 827901706) := by
  rw [First21Slot3Tail23]
  exact horner_step _ _ _ _ _ First21Slot3Horner24 First21Slot3Cell23
def First21Slot3Tail22 : List WideExact := (word 831071300 0 0 0 0 0 0 0) :: First21Slot3Tail23
theorem First21Slot3Horner22 : horner PinnedGamma First21Slot3Tail22 = (word 542200708 1596772079 1782154890 1749414020 1676123133 431413686 1171657919 1114956040) := by
  rw [First21Slot3Tail22]
  exact horner_step _ _ _ _ _ First21Slot3Horner23 First21Slot3Cell22
def First21Slot3Tail21 : List WideExact := (word 1485950264 0 0 0 0 0 0 0) :: First21Slot3Tail22
theorem First21Slot3Horner21 : horner PinnedGamma First21Slot3Tail21 = (word 403409081 2109060382 655642579 1916148245 1756259229 1402987981 74813299 997957) := by
  rw [First21Slot3Tail21]
  exact horner_step _ _ _ _ _ First21Slot3Horner22 First21Slot3Cell21
def First21Slot3Tail20 : List WideExact := (word 322087540 0 0 0 0 0 0 0) :: First21Slot3Tail21
theorem First21Slot3Horner20 : horner PinnedGamma First21Slot3Tail20 = (word 28097948 754277903 1761110797 2005451749 1089511694 390180869 498871622 1997817373) := by
  rw [First21Slot3Tail20]
  exact horner_step _ _ _ _ _ First21Slot3Horner21 First21Slot3Cell20
def First21Slot3Tail19 : List WideExact := (word 1100180139 0 0 0 0 0 0 0) :: First21Slot3Tail20
theorem First21Slot3Horner19 : horner PinnedGamma First21Slot3Tail19 = (word 2045967001 997907772 1271852726 824966856 231963957 450455565 1749940119 426770601) := by
  rw [First21Slot3Tail19]
  exact horner_step _ _ _ _ _ First21Slot3Horner20 First21Slot3Cell19
def First21Slot3Tail18 : List WideExact := (word 1490283032 0 0 0 0 0 0 0) :: First21Slot3Tail19
theorem First21Slot3Horner18 : horner PinnedGamma First21Slot3Tail18 = (word 503913318 1155230011 783182682 652035804 1120248980 1769399282 362469788 1600541709) := by
  rw [First21Slot3Tail18]
  exact horner_step _ _ _ _ _ First21Slot3Horner19 First21Slot3Cell18
def First21Slot3Tail17 : List WideExact := (word 1871363204 0 0 0 0 0 0 0) :: First21Slot3Tail18
theorem First21Slot3Horner17 : horner PinnedGamma First21Slot3Tail17 = (word 855933052 1289232938 1762313125 1565507279 1953025024 1309386569 321516632 1863961251) := by
  rw [First21Slot3Tail17]
  exact horner_step _ _ _ _ _ First21Slot3Horner18 First21Slot3Cell17
def First21Slot3Tail16 : List WideExact := (word 1950288932 0 0 0 0 0 0 0) :: First21Slot3Tail17
theorem First21Slot3Horner16 : horner PinnedGamma First21Slot3Tail16 = (word 1221359937 285683299 1563280454 934958744 1760942776 444182314 690936310 1141198347) := by
  rw [First21Slot3Tail16]
  exact horner_step _ _ _ _ _ First21Slot3Horner17 First21Slot3Cell16
def First21Slot3Tail15 : List WideExact := (word 87636852 0 0 0 0 0 0 0) :: First21Slot3Tail16
theorem First21Slot3Horner15 : horner PinnedGamma First21Slot3Tail15 = (word 1450666710 2088029887 742570477 1682731374 1450592757 869416318 1009646557 1387129468) := by
  rw [First21Slot3Tail15]
  exact horner_step _ _ _ _ _ First21Slot3Horner16 First21Slot3Cell15
def First21Slot3Tail14 : List WideExact := (word 2125003156 0 0 0 0 0 0 0) :: First21Slot3Tail15
theorem First21Slot3Horner14 : horner PinnedGamma First21Slot3Tail14 = (word 451887382 1469319574 45824214 26837964 543441178 1796955434 1118123762 178542434) := by
  rw [First21Slot3Tail14]
  exact horner_step _ _ _ _ _ First21Slot3Horner15 First21Slot3Cell14
def First21Slot3Tail13 : List WideExact := (word 1772503303 0 0 0 0 0 0 0) :: First21Slot3Tail14
theorem First21Slot3Horner13 : horner PinnedGamma First21Slot3Tail13 = (word 1540492570 602668682 1323089043 900380032 1906819776 1963824282 673375520 1317351515) := by
  rw [First21Slot3Tail13]
  exact horner_step _ _ _ _ _ First21Slot3Horner14 First21Slot3Cell13
def First21Slot3Tail12 : List WideExact := (word 2076955474 0 0 0 0 0 0 0) :: First21Slot3Tail13
theorem First21Slot3Horner12 : horner PinnedGamma First21Slot3Tail12 = (word 430730363 1226536093 1161455314 971415230 1018315630 1514108435 841669202 58004399) := by
  rw [First21Slot3Tail12]
  exact horner_step _ _ _ _ _ First21Slot3Horner13 First21Slot3Cell12
def First21Slot3Tail11 : List WideExact := (word 1668275047 0 0 0 0 0 0 0) :: First21Slot3Tail12
theorem First21Slot3Horner11 : horner PinnedGamma First21Slot3Tail11 = (word 280674574 1134761191 1590272107 1629050244 1755107685 495263196 1770050746 462293492) := by
  rw [First21Slot3Tail11]
  exact horner_step _ _ _ _ _ First21Slot3Horner12 First21Slot3Cell11
def First21Slot3Tail10 : List WideExact := (word 162264694 0 0 0 0 0 0 0) :: First21Slot3Tail11
theorem First21Slot3Horner10 : horner PinnedGamma First21Slot3Tail10 = (word 753631029 1198078828 1357885388 1682905132 915133475 1183221974 301053272 868871542) := by
  rw [First21Slot3Tail10]
  exact horner_step _ _ _ _ _ First21Slot3Horner11 First21Slot3Cell10
def First21Slot3Tail9 : List WideExact := (word 1462895421 0 0 0 0 0 0 0) :: First21Slot3Tail10
theorem First21Slot3Horner9 : horner PinnedGamma First21Slot3Tail9 = (word 51580739 838235561 2073866724 882755795 533196569 754446760 892021109 1406122921) := by
  rw [First21Slot3Tail9]
  exact horner_step _ _ _ _ _ First21Slot3Horner10 First21Slot3Cell9
def First21Slot3Tail8 : List WideExact := (word 344906223 0 0 0 0 0 0 0) :: First21Slot3Tail9
theorem First21Slot3Horner8 : horner PinnedGamma First21Slot3Tail8 = (word 1601718270 2138152492 450183718 571013 1217147588 1123920324 1392388911 1518824980) := by
  rw [First21Slot3Tail8]
  exact horner_step _ _ _ _ _ First21Slot3Horner9 First21Slot3Cell8
def First21Slot3Tail7 : List WideExact := (word 77671947 0 0 0 0 0 0 0) :: First21Slot3Tail8
theorem First21Slot3Horner7 : horner PinnedGamma First21Slot3Tail7 = (word 1659872345 1980352102 2123220547 1293357886 1536767559 253850654 1175671655 243848816) := by
  rw [First21Slot3Tail7]
  exact horner_step _ _ _ _ _ First21Slot3Horner8 First21Slot3Cell7
def First21Slot3Tail6 : List WideExact := (word 1216523725 0 0 0 0 0 0 0) :: First21Slot3Tail7
theorem First21Slot3Horner6 : horner PinnedGamma First21Slot3Tail6 = (word 1311780518 451511665 2029241612 1248987872 1514726430 1021722669 1289159710 1477560776) := by
  rw [First21Slot3Tail6]
  exact horner_step _ _ _ _ _ First21Slot3Horner7 First21Slot3Cell6
def First21Slot3Tail5 : List WideExact := (word 1637988655 0 0 0 0 0 0 0) :: First21Slot3Tail6
theorem First21Slot3Horner5 : horner PinnedGamma First21Slot3Tail5 = (word 1792124220 1871923086 2016142464 1689130401 1582239193 654613665 611616730 1311464651) := by
  rw [First21Slot3Tail5]
  exact horner_step _ _ _ _ _ First21Slot3Horner6 First21Slot3Cell5
def First21Slot3Tail4 : List WideExact := (word 865757702 0 0 0 0 0 0 0) :: First21Slot3Tail5
theorem First21Slot3Horner4 : horner PinnedGamma First21Slot3Tail4 = (word 2033737054 1704649258 1176602517 765240064 671189143 1847875320 1093444473 1653108644) := by
  rw [First21Slot3Tail4]
  exact horner_step _ _ _ _ _ First21Slot3Horner5 First21Slot3Cell4
def First21Slot3Tail3 : List WideExact := (word 1318958233 0 0 0 0 0 0 0) :: First21Slot3Tail4
theorem First21Slot3Horner3 : horner PinnedGamma First21Slot3Tail3 = (word 1227504326 1513935796 2052115251 413610394 1596573487 1790274116 437697388 1826966877) := by
  rw [First21Slot3Tail3]
  exact horner_step _ _ _ _ _ First21Slot3Horner4 First21Slot3Cell3
def First21Slot3Tail2 : List WideExact := (word 1217976390 0 0 0 0 0 0 0) :: First21Slot3Tail3
theorem First21Slot3Horner2 : horner PinnedGamma First21Slot3Tail2 = (word 2138397135 1374389815 359326345 711351508 124318867 330689326 540772842 1736102328) := by
  rw [First21Slot3Tail2]
  exact horner_step _ _ _ _ _ First21Slot3Horner3 First21Slot3Cell2
def First21Slot3Tail1 : List WideExact := (word 446871804 0 0 0 0 0 0 0) :: First21Slot3Tail2
theorem First21Slot3Horner1 : horner PinnedGamma First21Slot3Tail1 = (word 276298117 1547735200 1419703696 1707153511 1161855561 1075644924 851655021 1735219384) := by
  rw [First21Slot3Tail1]
  exact horner_step _ _ _ _ _ First21Slot3Horner2 First21Slot3Cell1
def First21Slot3Tail0 : List WideExact := (word 285946297 0 0 0 0 0 0 0) :: First21Slot3Tail1
theorem First21Slot3Horner0 : horner PinnedGamma First21Slot3Tail0 = (word 1501409883 1867737584 1493268325 727276830 1798913136 1591360016 1592647406 1234128582) := by
  rw [First21Slot3Tail0]
  exact horner_step _ _ _ _ _ First21Slot3Horner1 First21Slot3Cell0
theorem First21Slot3Spine : List.ofFn First21Slot3 = First21Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First21Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨187875,by omega⟩ : Fin 262144) 3) = (word 1501409883 1867737584 1493268325 727276830 1798913136 1591360016 1592647406 1234128582) := by
  rw [first_batched_horner,First21Word3,First21Slot3Spine,First21Slot3Horner0]
#print axioms First21Slot3Actual
end AspisRefine.PinnedArithmetic
