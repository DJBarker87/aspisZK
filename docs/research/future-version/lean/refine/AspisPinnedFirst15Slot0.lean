import AspisPinnedFirst15Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First15Slot0Cell28 : (word 1335389841 95916349 1676926112 1415955120 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1335389841 95916349 1676926112 1415955120 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First15Slot0Cell27 : (word 1293903907 141915885 218623058 1127727619 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1335389841 95916349 1676926112 1415955120 0 0 0 0) = (word 1997603044 565635572 278591508 1265190786 349961719 1393918317 1152747312 1714698125) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (820983236468904214) 1997603044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10443609470127348476) 565635572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3202555086890299983) 278591508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4773748778658808080) 1265190786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1972711414440855758) 349961719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6447156476348970012) 1393918317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2160808316030947266) 1152747312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6190917439419521620) 1714698125 2147483647).mpr (by norm_num)
theorem First15Slot0Cell26 : (word 2095121997 179884147 896163809 2730819 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1997603044 565635572 278591508 1265190786 349961719 1393918317 1152747312 1714698125) = (word 1878843831 2106851237 1277255916 300778225 1914769223 1420220858 1894420429 533499729) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9312344200174038746) 1878843831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18751778251526150578) 2106851237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1032842489359488392) 1277255916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11756926074407847676) 300778225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2501143091150536688) 1914769223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16289530293541848761) 1420220858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-778340061387882463) 1894420429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10305858545295362002) 533499729 2147483647).mpr (by norm_num)
theorem First15Slot0Cell25 : (word 1701593058 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1878843831 2106851237 1277255916 300778225 1914769223 1420220858 1894420429 533499729) = (word 845572981 833457372 603522420 1902836883 190799821 1293380327 73673247 1139216771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4436158280142003853) 845572981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25373898520100677710) 833457372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5415916675589906024) 603522420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16212953992847361293) 1902836883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5422471087325603417) 190799821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21075384676644932988) 1293380327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6573905514687480229) 73673247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11437444159987983302) 1139216771 2147483647).mpr (by norm_num)
theorem First15Slot0Cell24 : (word 1711532740 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 845572981 833457372 603522420 1902836883 190799821 1293380327 73673247 1139216771) = (word 519402459 1749405682 771106459 1059038670 846608360 294927539 829799664 931881715) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12337591083207405744) 519402459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13365035521631421938) 1749405682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3586589498386782489) 771106459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9507076894940450219) 1059038670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6684106338647431548) 846608360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10837250942555451408) 294927539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3234957304742838784) 829799664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9764655008376510196) 931881715 2147483647).mpr (by norm_num)
theorem First15Slot0Cell23 : (word 241588297 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 519402459 1749405682 771106459 1059038670 846608360 294927539 829799664 931881715) = (word 297473329 216851598 1446229823 1152868440 2028757131 1504983640 1942459642 1526105739) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4968791670789998440) 297473329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16378704194297869099) 216851598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2835747159642382) 1446229823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9689774618206102268) 1152868440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2964520577593470959) 2028757131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12941553015361435273) 1504983640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (984550095073832650) 1942459642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8143446275873823758) 1526105739 2147483647).mpr (by norm_num)
theorem First15Slot0Cell22 : (word 226120464 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 297473329 216851598 1446229823 1152868440 2028757131 1504983640 1942459642 1526105739) = (word 1039982853 1078419599 538242273 45521898 1482843912 454541144 1881874876 1554758022) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3712974859273558285) 1039982853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27047564442078207853) 1078419599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2581568250264274838) 538242273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14424455422798377046) 45521898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (667202404438877422) 1482843912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18600299707659234114) 454541144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4610091977557833031) 1881874876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13010493734470458183) 1554758022 2147483647).mpr (by norm_num)
theorem First15Slot0Cell21 : (word 1864552310 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1039982853 1078419599 538242273 45521898 1482843912 454541144 1881874876 1554758022) = (word 429797410 1824656611 1067045163 340820120 870790887 1876181591 398408817 1054176056) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-876455307181439219) 429797410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20914779653731883598) 1824656611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3120723994949172554) 1067045163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11130803809593287271) 340820120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1639389364882941701) 870790887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16862303861708055113) 1876181591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4587015136131057795) 398408817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8053786363533450025) 1054176056 2147483647).mpr (by norm_num)
theorem First15Slot0Cell20 : (word 2091936240 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 429797410 1824656611 1067045163 340820120 870790887 1876181591 398408817 1054176056) = (word 447291243 1176416156 1250267055 618276349 708114865 488769790 269088403 1387915785) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6250237174027666787) 447291243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15449964646606050719) 1176416156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2240314778931956600) 1250267055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11692497824398832726) 618276349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4564271973237779443) 708114865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13711880573474915204) 488769790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (506581383175109736) 269088403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9560895994411592071) 1387915785 2147483647).mpr (by norm_num)
theorem First15Slot0Cell19 : (word 626135755 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 447291243 1176416156 1250267055 618276349 708114865 488769790 269088403 1387915785) = (word 1083084999 1943044626 1706004810 593453420 1925435086 1656129149 951517570 4297412) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6152726462889438970) 1083084999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14372505299898971960) 1943044626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-448471714957744489) 1706004810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8214390357872386150) 593453420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4280500104914102491) 1925435086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11274486323912145748) 1656129149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1289500573764980129) 951517570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7876139662583413804) 4297412 2147483647).mpr (by norm_num)
theorem First15Slot0Cell18 : (word 138790275 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1083084999 1943044626 1706004810 593453420 1925435086 1656129149 951517570 4297412) = (word 1603272971 1952981945 865547840 1870780907 107221482 707626683 1880806563 1152597702) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3444770685735628715) 1603272971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20679352436831322305) 1952981945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4165760376420938820) 865547840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14417054908213265357) 1870780907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3418451143989298049) 107221482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16307128371560605954) 707626683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5442566029803459251) 1880806563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11083931464378559714) 1152597702 2147483647).mpr (by norm_num)
theorem First15Slot0Cell17 : (word 450874245 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1603272971 1952981945 865547840 1870780907 107221482 707626683 1880806563 1152597702) = (word 54525819 1276703753 404647792 551088468 550415417 1205975985 761153577 826923159) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6129677214844585629) 54525819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25044792004486561983) 1276703753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-430164246369734747) 404647792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13846431397663220052) 551088468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1943461387040732187) 550415417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20125650986323173835) 1205975985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (284563653678093796) 761153577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11800784730457127476) 826923159 2147483647).mpr (by norm_num)
theorem First15Slot0Cell16 : (word 1957983712 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 54525819 1276703753 404647792 551088468 550415417 1205975985 761153577 826923159) = (word 272824104 23205492 1617574926 406009820 1581503009 2138081122 93059580 1802363510) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5728299470743864525) 272824104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12670070519227732589) 23205492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2324455309567951965) 1617574926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8660912356765711373) 406009820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3711890970048306054) 1581503009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10653742271272133396) 2138081122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-423536079207046752) 93059580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6994983371185555924) 1802363510 2147483647).mpr (by norm_num)
theorem First15Slot0Cell15 : (word 136212791 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 272824104 23205492 1617574926 406009820 1581503009 2138081122 93059580 1802363510) = (word 1440045577 1620232406 341929695 1650330037 526577963 1493103059 410417825 2015273635) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8196337717096491648) 1440045577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16634960301151504463) 1620232406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-628287718302830701) 341929695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11061830366340252027) 1650330037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4184736528376182637) 526577963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12421798441619341844) 1493103059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2091946619332611557) 410417825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11016850937319207812) 2015273635 2147483647).mpr (by norm_num)
theorem First15Slot0Cell14 : (word 718976072 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1440045577 1620232406 341929695 1650330037 526577963 1493103059 410417825 2015273635) = (word 549605827 563833805 25969387 1180882953 999229340 1853189203 401743449 808967111) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15596685636790685778) 549605827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18174023924666152665) 563833805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4187221779489209608) 25969387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13134970972280013571) 1180882953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8493672973246516031) 999229340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16500367861172879877) 1853189203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3216476486106575105) 401743449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11815151909286193061) 808967111 2147483647).mpr (by norm_num)
theorem First15Slot0Cell13 : (word 302870307 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 549605827 563833805 25969387 1180882953 999229340 1853189203 401743449 808967111) = (word 1732742604 1174875174 223696208 410962232 1437341678 926743618 1356888161 1702663173) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8933778389240783352) 1732742604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11770087603122449283) 1174875174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2349155607740082567) 223696208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9911620117117304127) 410962232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3718864395055122723) 1437341678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9974578572169533318) 926743618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1836137369102253363) 1356888161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8535268570254661870) 1702663173 2147483647).mpr (by norm_num)
theorem First15Slot0Cell12 : (word 206082759 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1732742604 1174875174 223696208 410962232 1437341678 926743618 1356888161 1702663173) = (word 1558464232 1580015059 819405753 123461116 310713135 840377004 625140503 290047835) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4927970462120829705) 1558464232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19481293529810350928) 1580015059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1818216665341488864) 819405753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12346569092355602336) 123461116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-228398204241315559) 310713135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17140219166211083679) 840377004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2476323386084003095) 625140503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9180828380348027343) 290047835 2147483647).mpr (by norm_num)
theorem First15Slot0Cell11 : (word 665955289 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1558464232 1580015059 819405753 123461116 310713135 840377004 625140503 290047835) = (word 2070885586 1121302461 1611410755 144716369 1707656477 119038271 1391369092 1695752368) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1337495831519934996) 2070885586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11979666573051105581) 1121302461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1622372819021366860) 1611410755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8409753565483322800) 144716369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1537243539398590312) 1707656477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11413866611737361105) 119038271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2270248992068306088) 1391369092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5987508707479736779) 1695752368 2147483647).mpr (by norm_num)
theorem First15Slot0Cell10 : (word 1762963727 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2070885586 1121302461 1611410755 144716369 1707656477 119038271 1391369092 1695752368) = (word 1155217817 1693753727 1355298066 76178260 1309158048 430720924 849679429 1772541018) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1505873226579794472) 1155217817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23664388848744597740) 1693753727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6427981414437660413) 1355298066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12207008717114859472) 76178260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3558032864224662156) 1309158048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18772467410100412492) 430720924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7242545175537365846) 849679429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9856011396659521550) 1772541018 2147483647).mpr (by norm_num)
theorem First15Slot0Cell9 : (word 1504589032 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1155217817 1693753727 1355298066 76178260 1309158048 430720924 849679429 1772541018) = (word 922085377 714988868 2108951619 1266872843 1709379263 1752594777 1445405640 573321095) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3303207897627583444) 922085377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19677595148704031792) 714988868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2132520449060607018) 2108951619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11205558334746700330) 1266872843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1725480648123656764) 1709379263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16422125625833701591) 1752594777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4145142667826307377) 1445405640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9109476469080684122) 573321095 2147483647).mpr (by norm_num)
theorem First15Slot0Cell8 : (word 161754199 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 922085377 714988868 2108951619 1266872843 1709379263 1752594777 1445405640 573321095) = (word 307658241 2044356312 540174612 1331414160 1591499091 826404207 1256554642 630216387) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (832210745289426810) 307658241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25578843631752956238) 2044356312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3979297306636701041) 540174612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14774088971819126084) 1331414160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3127582665252637081) 1591499091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17882654784665290204) 826404207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5404539690133221412) 1256554642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13294619858144616987) 630216387 2147483647).mpr (by norm_num)
theorem First15Slot0Cell7 : (word 1636976282 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 307658241 2044356312 540174612 1331414160 1591499091 826404207 1256554642 630216387) = (word 986377984 1713928334 936326338 1584715958 1590350927 605478657 1319055947 111513646) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4475927927400804230) 986377984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19640962886173657389) 1713928334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (454421366141245724) 936326338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12801081248187920783) 1584715958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1908465550107653395) 1590350927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15254188410298128362) 605478657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1383174528074196604) 1319055947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9963461737856035033) 111513646 2147483647).mpr (by norm_num)
theorem First15Slot0Cell6 : (word 728649005 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 986377984 1713928334 936326338 1584715958 1590350927 605478657 1319055947 111513646) = (word 1621202845 1145930046 1175941723 819081525 1137007633 2033460072 2141073645 134637530) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4694969956711300) 1621202845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20520873097120444035) 1145930046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3450735175108951971) 1175941723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12692539347216909983) 819081525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2120037965314758009) 1137007633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15221356013135980058) 2033460072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3176586071520784518) 2141073645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10138987559307219177) 134637530 2147483647).mpr (by norm_num)
theorem First15Slot0Cell5 : (word 406868037 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1621202845 1145930046 1175941723 819081525 1137007633 2033460072 2141073645 134637530) = (word 1330774827 1411607942 1206261462 1069694315 1666247833 1005645109 945401327 553050588) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3771255407455347083) 1330774827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24313443820600427733) 1411607942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3634873320819835592) 1206261462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15073736483038881401) 1069694315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5810915960311767562) 1666247833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19152527393631635664) 1005645109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4649818283049663423) 945401327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11479738115390074845) 553050588 2147483647).mpr (by norm_num)
theorem First15Slot0Cell4 : (word 1347612311 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1330774827 1411607942 1206261462 1069694315 1666247833 1005645109 945401327 553050588) = (word 1456367976 1895673539 2009592319 1093455846 1951829354 283391324 1944422255 699630939) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-643804764006716556) 1456367976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19833953064855599179) 1895673539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3540172378724467188) 2009592319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12807234189924757660) 1093455846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1757079237267931367) 1951829354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15426068673902372324) 283391324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3784773184119183646) 1944422255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10453180796286088255) 699630939 2147483647).mpr (by norm_num)
theorem First15Slot0Cell3 : (word 1629253946 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1456367976 1895673539 2009592319 1093455846 1951829354 283391324 1944422255 699630939) = (word 2048052346 2073754760 2029237393 937432252 1147993512 125374074 2058008604 1248909231) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4178562541235491710) 2048052346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28725772756575983682) 2073754760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6876195206104442457) 2029237393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15181530831169573123) 937432252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4902812676722813273) 1147993512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21006938500426745837) 125374074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7650622406034310917) 2058008604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12302695878018788925) 1248909231 2147483647).mpr (by norm_num)
theorem First15Slot0Cell2 : (word 1067696636 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2048052346 2073754760 2029237393 937432252 1147993512 125374074 2058008604 1248909231) = (word 1005456895 1961967281 11486742 982737030 1853661810 1191894173 1402240668 1881722890) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2324123635489188283) 1005456895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29690200423164522166) 1961967281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5662240930573754836) 11486742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14977701269808638109) 982737030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3501996357764871214) 1853661810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22954268750525692153) 1191894173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6797727091466419471) 1402240668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12272992889868645380) 1881722890 2147483647).mpr (by norm_num)
theorem First15Slot0Cell1 : (word 1804003056 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1005456895 1961967281 11486742 982737030 1853661810 1191894173 1402240668 1881722890) = (word 706037247 1762183687 195391521 743739689 1618300099 1118304747 1062209721 997399399) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9915681484318151282) 706037247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22197513589263038466) 1762183687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-684286869975624014) 195391521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15028551706645645528) 743739689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4260891917371784700) 1618300099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19155450962948935573) 1118304747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (612563880950858116) 1062209721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11370754138940443163) 997399399 2147483647).mpr (by norm_num)
theorem First15Slot0Cell0 : (word 627539981 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 706037247 1762183687 195391521 743739689 1618300099 1118304747 1062209721 997399399) = (word 1047661522 1003955293 168667887 1515716859 464659675 1761994433 1315635251 1864854350) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5302841461524332479) 1047661522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17273919535436828610) 1003955293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (197973985702378074) 168667887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12288590679558607038) 1515716859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1987734998767248958) 464659675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14762128328002022334) 1761994433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1204860194832118854) 1315635251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9037499194403725320) 1864854350 2147483647).mpr (by norm_num)
def First15Slot0Tail29 : List WideExact := []
theorem First15Slot0Horner29 : horner PinnedGamma First15Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First15Slot0Tail28 : List WideExact := (word 1335389841 95916349 1676926112 1415955120 0 0 0 0) :: First15Slot0Tail29
theorem First15Slot0Horner28 : horner PinnedGamma First15Slot0Tail28 = (word 1335389841 95916349 1676926112 1415955120 0 0 0 0) := by
  rw [First15Slot0Tail28]
  exact horner_step _ _ _ _ _ First15Slot0Horner29 First15Slot0Cell28
def First15Slot0Tail27 : List WideExact := (word 1293903907 141915885 218623058 1127727619 0 0 0 0) :: First15Slot0Tail28
theorem First15Slot0Horner27 : horner PinnedGamma First15Slot0Tail27 = (word 1997603044 565635572 278591508 1265190786 349961719 1393918317 1152747312 1714698125) := by
  rw [First15Slot0Tail27]
  exact horner_step _ _ _ _ _ First15Slot0Horner28 First15Slot0Cell27
def First15Slot0Tail26 : List WideExact := (word 2095121997 179884147 896163809 2730819 0 0 0 0) :: First15Slot0Tail27
theorem First15Slot0Horner26 : horner PinnedGamma First15Slot0Tail26 = (word 1878843831 2106851237 1277255916 300778225 1914769223 1420220858 1894420429 533499729) := by
  rw [First15Slot0Tail26]
  exact horner_step _ _ _ _ _ First15Slot0Horner27 First15Slot0Cell26
def First15Slot0Tail25 : List WideExact := (word 1701593058 0 0 0 0 0 0 0) :: First15Slot0Tail26
theorem First15Slot0Horner25 : horner PinnedGamma First15Slot0Tail25 = (word 845572981 833457372 603522420 1902836883 190799821 1293380327 73673247 1139216771) := by
  rw [First15Slot0Tail25]
  exact horner_step _ _ _ _ _ First15Slot0Horner26 First15Slot0Cell25
def First15Slot0Tail24 : List WideExact := (word 1711532740 0 0 0 0 0 0 0) :: First15Slot0Tail25
theorem First15Slot0Horner24 : horner PinnedGamma First15Slot0Tail24 = (word 519402459 1749405682 771106459 1059038670 846608360 294927539 829799664 931881715) := by
  rw [First15Slot0Tail24]
  exact horner_step _ _ _ _ _ First15Slot0Horner25 First15Slot0Cell24
def First15Slot0Tail23 : List WideExact := (word 241588297 0 0 0 0 0 0 0) :: First15Slot0Tail24
theorem First15Slot0Horner23 : horner PinnedGamma First15Slot0Tail23 = (word 297473329 216851598 1446229823 1152868440 2028757131 1504983640 1942459642 1526105739) := by
  rw [First15Slot0Tail23]
  exact horner_step _ _ _ _ _ First15Slot0Horner24 First15Slot0Cell23
def First15Slot0Tail22 : List WideExact := (word 226120464 0 0 0 0 0 0 0) :: First15Slot0Tail23
theorem First15Slot0Horner22 : horner PinnedGamma First15Slot0Tail22 = (word 1039982853 1078419599 538242273 45521898 1482843912 454541144 1881874876 1554758022) := by
  rw [First15Slot0Tail22]
  exact horner_step _ _ _ _ _ First15Slot0Horner23 First15Slot0Cell22
def First15Slot0Tail21 : List WideExact := (word 1864552310 0 0 0 0 0 0 0) :: First15Slot0Tail22
theorem First15Slot0Horner21 : horner PinnedGamma First15Slot0Tail21 = (word 429797410 1824656611 1067045163 340820120 870790887 1876181591 398408817 1054176056) := by
  rw [First15Slot0Tail21]
  exact horner_step _ _ _ _ _ First15Slot0Horner22 First15Slot0Cell21
def First15Slot0Tail20 : List WideExact := (word 2091936240 0 0 0 0 0 0 0) :: First15Slot0Tail21
theorem First15Slot0Horner20 : horner PinnedGamma First15Slot0Tail20 = (word 447291243 1176416156 1250267055 618276349 708114865 488769790 269088403 1387915785) := by
  rw [First15Slot0Tail20]
  exact horner_step _ _ _ _ _ First15Slot0Horner21 First15Slot0Cell20
def First15Slot0Tail19 : List WideExact := (word 626135755 0 0 0 0 0 0 0) :: First15Slot0Tail20
theorem First15Slot0Horner19 : horner PinnedGamma First15Slot0Tail19 = (word 1083084999 1943044626 1706004810 593453420 1925435086 1656129149 951517570 4297412) := by
  rw [First15Slot0Tail19]
  exact horner_step _ _ _ _ _ First15Slot0Horner20 First15Slot0Cell19
def First15Slot0Tail18 : List WideExact := (word 138790275 0 0 0 0 0 0 0) :: First15Slot0Tail19
theorem First15Slot0Horner18 : horner PinnedGamma First15Slot0Tail18 = (word 1603272971 1952981945 865547840 1870780907 107221482 707626683 1880806563 1152597702) := by
  rw [First15Slot0Tail18]
  exact horner_step _ _ _ _ _ First15Slot0Horner19 First15Slot0Cell18
def First15Slot0Tail17 : List WideExact := (word 450874245 0 0 0 0 0 0 0) :: First15Slot0Tail18
theorem First15Slot0Horner17 : horner PinnedGamma First15Slot0Tail17 = (word 54525819 1276703753 404647792 551088468 550415417 1205975985 761153577 826923159) := by
  rw [First15Slot0Tail17]
  exact horner_step _ _ _ _ _ First15Slot0Horner18 First15Slot0Cell17
def First15Slot0Tail16 : List WideExact := (word 1957983712 0 0 0 0 0 0 0) :: First15Slot0Tail17
theorem First15Slot0Horner16 : horner PinnedGamma First15Slot0Tail16 = (word 272824104 23205492 1617574926 406009820 1581503009 2138081122 93059580 1802363510) := by
  rw [First15Slot0Tail16]
  exact horner_step _ _ _ _ _ First15Slot0Horner17 First15Slot0Cell16
def First15Slot0Tail15 : List WideExact := (word 136212791 0 0 0 0 0 0 0) :: First15Slot0Tail16
theorem First15Slot0Horner15 : horner PinnedGamma First15Slot0Tail15 = (word 1440045577 1620232406 341929695 1650330037 526577963 1493103059 410417825 2015273635) := by
  rw [First15Slot0Tail15]
  exact horner_step _ _ _ _ _ First15Slot0Horner16 First15Slot0Cell15
def First15Slot0Tail14 : List WideExact := (word 718976072 0 0 0 0 0 0 0) :: First15Slot0Tail15
theorem First15Slot0Horner14 : horner PinnedGamma First15Slot0Tail14 = (word 549605827 563833805 25969387 1180882953 999229340 1853189203 401743449 808967111) := by
  rw [First15Slot0Tail14]
  exact horner_step _ _ _ _ _ First15Slot0Horner15 First15Slot0Cell14
def First15Slot0Tail13 : List WideExact := (word 302870307 0 0 0 0 0 0 0) :: First15Slot0Tail14
theorem First15Slot0Horner13 : horner PinnedGamma First15Slot0Tail13 = (word 1732742604 1174875174 223696208 410962232 1437341678 926743618 1356888161 1702663173) := by
  rw [First15Slot0Tail13]
  exact horner_step _ _ _ _ _ First15Slot0Horner14 First15Slot0Cell13
def First15Slot0Tail12 : List WideExact := (word 206082759 0 0 0 0 0 0 0) :: First15Slot0Tail13
theorem First15Slot0Horner12 : horner PinnedGamma First15Slot0Tail12 = (word 1558464232 1580015059 819405753 123461116 310713135 840377004 625140503 290047835) := by
  rw [First15Slot0Tail12]
  exact horner_step _ _ _ _ _ First15Slot0Horner13 First15Slot0Cell12
def First15Slot0Tail11 : List WideExact := (word 665955289 0 0 0 0 0 0 0) :: First15Slot0Tail12
theorem First15Slot0Horner11 : horner PinnedGamma First15Slot0Tail11 = (word 2070885586 1121302461 1611410755 144716369 1707656477 119038271 1391369092 1695752368) := by
  rw [First15Slot0Tail11]
  exact horner_step _ _ _ _ _ First15Slot0Horner12 First15Slot0Cell11
def First15Slot0Tail10 : List WideExact := (word 1762963727 0 0 0 0 0 0 0) :: First15Slot0Tail11
theorem First15Slot0Horner10 : horner PinnedGamma First15Slot0Tail10 = (word 1155217817 1693753727 1355298066 76178260 1309158048 430720924 849679429 1772541018) := by
  rw [First15Slot0Tail10]
  exact horner_step _ _ _ _ _ First15Slot0Horner11 First15Slot0Cell10
def First15Slot0Tail9 : List WideExact := (word 1504589032 0 0 0 0 0 0 0) :: First15Slot0Tail10
theorem First15Slot0Horner9 : horner PinnedGamma First15Slot0Tail9 = (word 922085377 714988868 2108951619 1266872843 1709379263 1752594777 1445405640 573321095) := by
  rw [First15Slot0Tail9]
  exact horner_step _ _ _ _ _ First15Slot0Horner10 First15Slot0Cell9
def First15Slot0Tail8 : List WideExact := (word 161754199 0 0 0 0 0 0 0) :: First15Slot0Tail9
theorem First15Slot0Horner8 : horner PinnedGamma First15Slot0Tail8 = (word 307658241 2044356312 540174612 1331414160 1591499091 826404207 1256554642 630216387) := by
  rw [First15Slot0Tail8]
  exact horner_step _ _ _ _ _ First15Slot0Horner9 First15Slot0Cell8
def First15Slot0Tail7 : List WideExact := (word 1636976282 0 0 0 0 0 0 0) :: First15Slot0Tail8
theorem First15Slot0Horner7 : horner PinnedGamma First15Slot0Tail7 = (word 986377984 1713928334 936326338 1584715958 1590350927 605478657 1319055947 111513646) := by
  rw [First15Slot0Tail7]
  exact horner_step _ _ _ _ _ First15Slot0Horner8 First15Slot0Cell7
def First15Slot0Tail6 : List WideExact := (word 728649005 0 0 0 0 0 0 0) :: First15Slot0Tail7
theorem First15Slot0Horner6 : horner PinnedGamma First15Slot0Tail6 = (word 1621202845 1145930046 1175941723 819081525 1137007633 2033460072 2141073645 134637530) := by
  rw [First15Slot0Tail6]
  exact horner_step _ _ _ _ _ First15Slot0Horner7 First15Slot0Cell6
def First15Slot0Tail5 : List WideExact := (word 406868037 0 0 0 0 0 0 0) :: First15Slot0Tail6
theorem First15Slot0Horner5 : horner PinnedGamma First15Slot0Tail5 = (word 1330774827 1411607942 1206261462 1069694315 1666247833 1005645109 945401327 553050588) := by
  rw [First15Slot0Tail5]
  exact horner_step _ _ _ _ _ First15Slot0Horner6 First15Slot0Cell5
def First15Slot0Tail4 : List WideExact := (word 1347612311 0 0 0 0 0 0 0) :: First15Slot0Tail5
theorem First15Slot0Horner4 : horner PinnedGamma First15Slot0Tail4 = (word 1456367976 1895673539 2009592319 1093455846 1951829354 283391324 1944422255 699630939) := by
  rw [First15Slot0Tail4]
  exact horner_step _ _ _ _ _ First15Slot0Horner5 First15Slot0Cell4
def First15Slot0Tail3 : List WideExact := (word 1629253946 0 0 0 0 0 0 0) :: First15Slot0Tail4
theorem First15Slot0Horner3 : horner PinnedGamma First15Slot0Tail3 = (word 2048052346 2073754760 2029237393 937432252 1147993512 125374074 2058008604 1248909231) := by
  rw [First15Slot0Tail3]
  exact horner_step _ _ _ _ _ First15Slot0Horner4 First15Slot0Cell3
def First15Slot0Tail2 : List WideExact := (word 1067696636 0 0 0 0 0 0 0) :: First15Slot0Tail3
theorem First15Slot0Horner2 : horner PinnedGamma First15Slot0Tail2 = (word 1005456895 1961967281 11486742 982737030 1853661810 1191894173 1402240668 1881722890) := by
  rw [First15Slot0Tail2]
  exact horner_step _ _ _ _ _ First15Slot0Horner3 First15Slot0Cell2
def First15Slot0Tail1 : List WideExact := (word 1804003056 0 0 0 0 0 0 0) :: First15Slot0Tail2
theorem First15Slot0Horner1 : horner PinnedGamma First15Slot0Tail1 = (word 706037247 1762183687 195391521 743739689 1618300099 1118304747 1062209721 997399399) := by
  rw [First15Slot0Tail1]
  exact horner_step _ _ _ _ _ First15Slot0Horner2 First15Slot0Cell1
def First15Slot0Tail0 : List WideExact := (word 627539981 0 0 0 0 0 0 0) :: First15Slot0Tail1
theorem First15Slot0Horner0 : horner PinnedGamma First15Slot0Tail0 = (word 1047661522 1003955293 168667887 1515716859 464659675 1761994433 1315635251 1864854350) := by
  rw [First15Slot0Tail0]
  exact horner_step _ _ _ _ _ First15Slot0Horner1 First15Slot0Cell0
theorem First15Slot0Spine : List.ofFn First15Slot0 = First15Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First15Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨175893,by omega⟩ : Fin 262144) 0) = (word 1047661522 1003955293 168667887 1515716859 464659675 1761994433 1315635251 1864854350) := by
  rw [first_batched_horner,First15Word0,First15Slot0Spine,First15Slot0Horner0]
#print axioms First15Slot0Actual
end AspisRefine.PinnedArithmetic
