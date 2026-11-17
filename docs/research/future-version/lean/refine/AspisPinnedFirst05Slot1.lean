import AspisPinnedFirst05Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First05Slot1Cell28 : (word 557416045 1787829031 1546381928 1434175550 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 557416045 1787829031 1546381928 1434175550 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First05Slot1Cell27 : (word 1629790841 430807481 1415723807 1716050530 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 557416045 1787829031 1546381928 1434175550 0 0 0 0) = (word 551830630 922961703 412636701 1691765631 936408706 481405910 16839222 1106117145) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2079053255402793922) 551830630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11703209099472599502) 922961703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (185122438780352092) 412636701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6750464006784900351) 1691765631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2423765654997411186) 936408706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8507208944258797800) 481405910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (534285899801599442) 16839222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6910183697297847084) 1106117145 2147483647).mpr (by norm_num)
theorem First05Slot1Cell26 : (word 1211365536 239754328 1292293433 111708112 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 551830630 922961703 412636701 1691765631 936408706 481405910 16839222 1106117145) = (word 17381532 167371894 2140256458 1417692979 1232719776 47745710 100706452 479218866) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10435064082357104740) 17381532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12093023929503042065) 167371894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1440409275954597375) 2140256458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8302569825403599017) 1417692979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5566764871535817230) 1232719776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9281024196786185729) 47745710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1637471319564773489) 100706452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8222327315583542894) 479218866 2147483647).mpr (by norm_num)
theorem First05Slot1Cell25 : (word 425896102 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 17381532 167371894 2140256458 1417692979 1232719776 47745710 100706452 479218866) = (word 150588030 1065092239 2009881259 1052345747 1125413522 1626266274 1797325711 1821469464) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1025086791017990015) 150588030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14817911946635144124) 1065092239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3387165229732927746) 2009881259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6757132458265490747) 1052345747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-136547851795780181) 1125413522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7902571891512554521) 1626266274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3818190887820141259) 1797325711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8328950182794537719) 1821469464 2147483647).mpr (by norm_num)
theorem First05Slot1Cell24 : (word 1173636728 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 150588030 1065092239 2009881259 1052345747 1125413522 1626266274 1797325711 1821469464) = (word 1016848883 1306165246 185451354 1853401606 994377566 1828788225 1744400282 1404176838) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5969038348243143818) 1016848883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28458074653475977147) 1306165246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-238922798382225052) 185451354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14927357072808307117) 1853401606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2943311735924818885) 994377566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20515315289865781982) 1828788225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3386744195971099596) 1744400282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13894391616808710821) 1404176838 2147483647).mpr (by norm_num)
theorem First05Slot1Cell23 : (word 1843984032 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1016848883 1306165246 185451354 1853401606 994377566 1828788225 1744400282 1404176838) = (word 479977899 412808887 1016147743 1398261617 277326907 2078077968 606782702 1206401260) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10512884201304986972) 479977899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23762643759834020223) 412808887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2204428940150269950) 1016147743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15356262374019365093) 1398261617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3727815690023901831) 277326907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19190711189398536128) 2078077968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1193650538725758307) 606782702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12846668715715405478) 1206401260 2147483647).mpr (by norm_num)
theorem First05Slot1Cell22 : (word 488102391 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 479977899 412808887 1016147743 1398261617 277326907 2078077968 606782702 1206401260) = (word 1040433513 1450077407 1500557445 397200496 1950352253 1864756858 607991100 869378885) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9941849839237801746) 1040433513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16568036088393986759) 1450077407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3416179042405967359) 1500557445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10821978751924831169) 397200496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5063073178414788619) 1950352253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12733271112976865598) 1864756858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1575600421106842187) 607991100 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10818619757260619920) 869378885 2147483647).mpr (by norm_num)
theorem First05Slot1Cell21 : (word 1974835860 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1040433513 1450077407 1500557445 397200496 1950352253 1864756858 607991100 869378885) = (word 402875903 1297096026 831086019 420230125 1540694035 896729946 703370303 913140505) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1657147133519584493) 402875903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19457422601671069646) 1297096026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2397965077412760754) 831086019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13902572469810396137) 420230125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (255939950153469957) 1540694035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15861876594213755365) 896729946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4151140339802239988) 703370303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11246570874004158936) 913140505 2147483647).mpr (by norm_num)
theorem First05Slot1Cell20 : (word 1046834827 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 402875903 1297096026 831086019 420230125 1540694035 896729946 703370303 913140505) = (word 1973459153 1702566225 1460891914 271207103 704854750 2127880468 993484979 1125383900) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2889124739642486756) 1973459153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15389530944022374296) 1702566225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1243236518023247613) 1460891914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10102159743906095414) 271207103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1187071499136802471) 704854750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12229581379341679138) 2127880468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2652682487370018653) 993484979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8030982782365494854) 1125383900 2147483647).mpr (by norm_num)
theorem First05Slot1Cell19 : (word 549429705 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1973459153 1702566225 1460891914 271207103 704854750 2127880468 993484979 1125383900) = (word 728823474 387160834 1926231764 1644644500 1431192613 806516288 2020421539 976354992) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2274826067873852618) 728823474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21049444325265919696) 387160834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (758764867002867092) 1926231764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14444569806354805031) 1644644500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18097924161252407) 1431192613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18879170748999656114) 806516288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2864194850791480206) 2020421539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11509504257795427429) 976354992 2147483647).mpr (by norm_num)
theorem First05Slot1Cell18 : (word 704044393 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 728823474 387160834 1926231764 1644644500 1431192613 806516288 2020421539 976354992) = (word 444558792 2140985909 12199317 1565172089 2128399198 85943479 1158730948 366271600) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-256469000092008403) 444558792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27807123153464810452) 2140985909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4214491742352728514) 12199317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13396759036791418556) 1565172089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2833435441896097363) 2128399198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18393991185251580325) 85943479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5303321883739846260) 1158730948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12702558431719178558) 366271600 2147483647).mpr (by norm_num)
theorem First05Slot1Cell17 : (word 1175221063 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 444558792 2140985909 12199317 1565172089 2128399198 85943479 1158730948 366271600) = (word 1711832891 428733643 905699965 1773558134 2051864955 1154072957 713217322 2087992912) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3562468480086615129) 1711832891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17566027985025225219) 428733643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2248245004404597926) 905699965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11847436666151190451) 1773558134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-632201333740861181) 2051864955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13515366954795879476) 1154072957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1641012190200118625) 713217322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8578757702209536244) 2087992912 2147483647).mpr (by norm_num)
theorem First05Slot1Cell16 : (word 1082773250 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1711832891 428733643 905699965 1773558134 2051864955 1154072957 713217322 2087992912) = (word 64406373 205669871 1665672120 1681366269 1464745994 1559160186 1840258017 588102606) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10803418069629556123) 64406373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22903763423822954226) 205669871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1863280792328780724) 1665672120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14336326019866026973) 1681366269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2845973712702006254) 1464745994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17589748699678390008) 1559160186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1649031225977538958) 1840258017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13397487408580320298) 588102606 2147483647).mpr (by norm_num)
theorem First05Slot1Cell15 : (word 923867447 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 64406373 205669871 1665672120 1681366269 1464745994 1559160186 1840258017 588102606) = (word 1534746980 141888126 2083326341 1036659090 1992103672 800019737 1779930848 372163232) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1406286132923947784) 1534746980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25067004367310504742) 141888126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2245031566887428324) 2083326341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13228058544930236221) 1036659090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1750951603174888591) 1992103672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16122570165286180044) 800019737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3760232644927391626) 1779930848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12513151634632570979) 372163232 2147483647).mpr (by norm_num)
theorem First05Slot1Cell14 : (word 1739217648 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1534746980 141888126 2083326341 1036659090 1992103672 800019737 1779930848 372163232) = (word 1576097700 40976660 946553670 1498263010 1679963043 798156811 1764923504 1219502459) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6637921937134981625) 1576097700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25397171967821839966) 40976660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8402061075850659636) 946553670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12884760624171446997) 1498263010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8325164299979872765) 1679963043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16999985318628867808) 798156811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8385742200259104827) 1764923504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11345667503633748098) 1219502459 2147483647).mpr (by norm_num)
theorem First05Slot1Cell13 : (word 359904804 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1576097700 40976660 946553670 1498263010 1679963043 798156811 1764923504 1219502459) = (word 993953263 226637418 269017341 965733069 1917192808 384876189 363919182 822373160) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2240179283707562927) 993953263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24007610416864289137) 226637418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4560602938274470033) 269017341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12759369068522972585) 965733069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3262572358052352476) 1917192808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17151697094334126933) 384876189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4152019845685385011) 363919182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11332606685936707500) 822373160 2147483647).mpr (by norm_num)
theorem First05Slot1Cell12 : (word 608019463 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 993953263 226637418 269017341 965733069 1917192808 384876189 363919182 822373160) = (word 1685988956 383759592 1592668632 866129766 1545605908 958583857 1103271974 1405345242) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3551460655031596118) 1685988956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11871625037945420992) 383759592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3320925288770148847) 1592668632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8050218673600714990) 866129766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (708205995548473313) 1545605908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8816346510723574606) 958583857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2257288139844065521) 1103271974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6844158808211403136) 1405345242 2147483647).mpr (by norm_num)
theorem First05Slot1Cell11 : (word 1056029453 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1685988956 383759592 1592668632 866129766 1545605908 958583857 1103271974 1405345242) = (word 781046435 27782595 1242951990 1267884643 1145652875 1474290299 1082314998 152893472) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1701369763520395210) 781046435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22313704867434300681) 27782595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4365530311495973845) 1242951990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12331185207847684903) 1267884643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2104090775383101368) 1145652875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16693105879616863171) 1474290299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4948235548531326190) 1082314998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11173513050076242503) 152893472 2147483647).mpr (by norm_num)
theorem First05Slot1Cell10 : (word 64114309 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 781046435 27782595 1242951990 1267884643 1145652875 1474290299 1082314998 152893472) = (word 818235744 1966999315 566837215 1463560840 102037924 1377111320 855613180 495582965) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (311175253908930787) 818235744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17362145940656918419) 1966999315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2776145977553947585) 566837215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10308493652541696462) 1463560840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3092628519117555490) 102037924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11719715825321211440) 1377111320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3023506205299724604) 855613180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9515822001838359440) 495582965 2147483647).mpr (by norm_num)
theorem First05Slot1Cell9 : (word 1474796081 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 818235744 1966999315 566837215 1463560840 102037924 1377111320 855613180 495582965) = (word 726253300 1972392823 882794973 982687827 1105778262 955896985 581794311 561319858) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6825161323924852970) 726253300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16089271458974346537) 1972392823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2812648205203836122) 882794973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11360895052239772826) 982687827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3942230882545036661) 1105778262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13842142166702849706) 955896985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1744306427203713808) 581794311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9461374332150871049) 561319858 2147483647).mpr (by norm_num)
theorem First05Slot1Cell8 : (word 1274995104 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 726253300 1972392823 882794973 982687827 1105778262 955896985 581794311 561319858) = (word 1895432950 688895625 144591888 1252968684 443775403 2126884172 763140547 847093254) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3875819992921579913) 1895432950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15938339188071399534) 688895625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (212076145715931085) 144591888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11215150364647381310) 1252968684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2162711835349190763) 443775403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13225612381757901955) 2126884172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1180138843571697078) 763140547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9012974466280756472) 847093254 2147483647).mpr (by norm_num)
theorem First05Slot1Cell7 : (word 1292788191 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1895432950 688895625 144591888 1252968684 443775403 2126884172 763140547 847093254) = (word 420165279 1365290411 1734997748 126575953 969327072 1656064715 1047974242 1238223444) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7438412770401300317) 420165279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15016585956303399661) 1365290411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1417258537209286344) 1734997748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11870236285783526217) 126575953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1432235840548411470) 969327072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13841432750475198280) 1656064715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1472937104473806241) 1047974242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9870166506667117065) 1238223444 2147483647).mpr (by norm_num)
theorem First05Slot1Cell6 : (word 2120945090 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 420165279 1365290411 1734997748 126575953 969327072 1656064715 1047974242 1238223444) = (word 814110467 53791270 368606507 1776790472 405464561 415295321 641880691 745947384) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2388997250629685325) 814110467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20380400592188167530) 53791270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (172025515793853588) 368606507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12156426358565572875) 1776790472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1618651994495902523) 405464561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16096380356285775368) 415295321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3512032587017606243) 641880691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10365237411092680690) 745947384 2147483647).mpr (by norm_num)
theorem First05Slot1Cell5 : (word 604120584 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 814110467 53791270 368606507 1776790472 405464561 415295321 641880691 745947384) = (word 1699633641 535169577 1515544922 2074106618 1567776733 1365339921 2071454930 1778799130) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6704085874958549226) 1699633641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12550221879762180490) 535169577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-116112732028245713) 1515544922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6888285219106858279) 2074106618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1805224732634823545) 1567776733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8689978085030718722) 1365339921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-914691215367394700) 2071454930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7256933686268572831) 1778799130 2147483647).mpr (by norm_num)
theorem First05Slot1Cell4 : (word 873592921 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1699633641 535169577 1515544922 2074106618 1567776733 1365339921 2071454930 1778799130) = (word 1529679192 814875760 1673167612 1072576248 1408158658 1998362724 903672992 921492425) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6296332471341469850) 1529679192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31527260166767729727) 814875760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2885477817840301417) 1673167612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17019911471771449431) 1072576248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (524362471601928699) 1408158658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22941081301216553109) 1998362724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3528545428707287521) 903672992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15681129812715354831) 921492425 2147483647).mpr (by norm_num)
theorem First05Slot1Cell3 : (word 1334453124 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1529679192 814875760 1673167612 1072576248 1408158658 1998362724 903672992 921492425) = (word 1638205463 1745167415 2066919536 1607946205 1208965612 1222821331 592640613 1203563321) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2653235088115276133) 1638205463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22108256276874299469) 1745167415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2332720088751519569) 2066919536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14352159515506185671) 1607946205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (977784586696902175) 1208965612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17154537423615587332) 1222821331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3447296965159974334) 592640613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12706493077864307443) 1203563321 2147483647).mpr (by norm_num)
theorem First05Slot1Cell2 : (word 452187806 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1638205463 1745167415 2066919536 1607946205 1208965612 1222821331 592640613 1203563321) = (word 1610235999 774984585 764117650 2124741233 1404015420 1318924618 1913524075 796224495) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5411377876493899931) 1610235999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24117831196710917154) 774984585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1772088362213839006) 764117650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14931558592622747539) 2124741233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2049648581310991286) 1404015420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18761054173207454345) 1318924618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2789319023695937964) 1913524075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13815714826908785933) 796224495 2147483647).mpr (by norm_num)
theorem First05Slot1Cell1 : (word 1654198825 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1610235999 774984585 764117650 2124741233 1404015420 1318924618 1913524075 796224495) = (word 1601946533 38043708 725222646 1186685736 1843121 1758893373 2140950446 2048327025) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3989574536311380619) 1601946533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25670174041226801573) 38043708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2618338745355442823) 725222646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15154621501964768056) 1186685736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1971391424614402964) 1843121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19041346677011492196) 1758893373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2135405260512385060) 2140950446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13028626781936617312) 2048327025 2147483647).mpr (by norm_num)
theorem First05Slot1Cell0 : (word 956508122 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1601946533 38043708 725222646 1186685736 1843121 1758893373 2140950446 2048327025) = (word 1267623169 1169371112 130259172 1250137112 1299781774 1344807236 1984331602 1033687992) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8239387566026079312) 1267623169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24803771868055194033) 1169371112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1343899913316952936) 130259172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12959917238693778421) 1250137112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1522535584101606233) 1299781774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19660555927451826778) 1344807236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (382685268666702560) 1984331602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11868307264407563919) 1033687992 2147483647).mpr (by norm_num)
def First05Slot1Tail29 : List WideExact := []
theorem First05Slot1Horner29 : horner PinnedGamma First05Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First05Slot1Tail28 : List WideExact := (word 557416045 1787829031 1546381928 1434175550 0 0 0 0) :: First05Slot1Tail29
theorem First05Slot1Horner28 : horner PinnedGamma First05Slot1Tail28 = (word 557416045 1787829031 1546381928 1434175550 0 0 0 0) := by
  rw [First05Slot1Tail28]
  exact horner_step _ _ _ _ _ First05Slot1Horner29 First05Slot1Cell28
def First05Slot1Tail27 : List WideExact := (word 1629790841 430807481 1415723807 1716050530 0 0 0 0) :: First05Slot1Tail28
theorem First05Slot1Horner27 : horner PinnedGamma First05Slot1Tail27 = (word 551830630 922961703 412636701 1691765631 936408706 481405910 16839222 1106117145) := by
  rw [First05Slot1Tail27]
  exact horner_step _ _ _ _ _ First05Slot1Horner28 First05Slot1Cell27
def First05Slot1Tail26 : List WideExact := (word 1211365536 239754328 1292293433 111708112 0 0 0 0) :: First05Slot1Tail27
theorem First05Slot1Horner26 : horner PinnedGamma First05Slot1Tail26 = (word 17381532 167371894 2140256458 1417692979 1232719776 47745710 100706452 479218866) := by
  rw [First05Slot1Tail26]
  exact horner_step _ _ _ _ _ First05Slot1Horner27 First05Slot1Cell26
def First05Slot1Tail25 : List WideExact := (word 425896102 0 0 0 0 0 0 0) :: First05Slot1Tail26
theorem First05Slot1Horner25 : horner PinnedGamma First05Slot1Tail25 = (word 150588030 1065092239 2009881259 1052345747 1125413522 1626266274 1797325711 1821469464) := by
  rw [First05Slot1Tail25]
  exact horner_step _ _ _ _ _ First05Slot1Horner26 First05Slot1Cell25
def First05Slot1Tail24 : List WideExact := (word 1173636728 0 0 0 0 0 0 0) :: First05Slot1Tail25
theorem First05Slot1Horner24 : horner PinnedGamma First05Slot1Tail24 = (word 1016848883 1306165246 185451354 1853401606 994377566 1828788225 1744400282 1404176838) := by
  rw [First05Slot1Tail24]
  exact horner_step _ _ _ _ _ First05Slot1Horner25 First05Slot1Cell24
def First05Slot1Tail23 : List WideExact := (word 1843984032 0 0 0 0 0 0 0) :: First05Slot1Tail24
theorem First05Slot1Horner23 : horner PinnedGamma First05Slot1Tail23 = (word 479977899 412808887 1016147743 1398261617 277326907 2078077968 606782702 1206401260) := by
  rw [First05Slot1Tail23]
  exact horner_step _ _ _ _ _ First05Slot1Horner24 First05Slot1Cell23
def First05Slot1Tail22 : List WideExact := (word 488102391 0 0 0 0 0 0 0) :: First05Slot1Tail23
theorem First05Slot1Horner22 : horner PinnedGamma First05Slot1Tail22 = (word 1040433513 1450077407 1500557445 397200496 1950352253 1864756858 607991100 869378885) := by
  rw [First05Slot1Tail22]
  exact horner_step _ _ _ _ _ First05Slot1Horner23 First05Slot1Cell22
def First05Slot1Tail21 : List WideExact := (word 1974835860 0 0 0 0 0 0 0) :: First05Slot1Tail22
theorem First05Slot1Horner21 : horner PinnedGamma First05Slot1Tail21 = (word 402875903 1297096026 831086019 420230125 1540694035 896729946 703370303 913140505) := by
  rw [First05Slot1Tail21]
  exact horner_step _ _ _ _ _ First05Slot1Horner22 First05Slot1Cell21
def First05Slot1Tail20 : List WideExact := (word 1046834827 0 0 0 0 0 0 0) :: First05Slot1Tail21
theorem First05Slot1Horner20 : horner PinnedGamma First05Slot1Tail20 = (word 1973459153 1702566225 1460891914 271207103 704854750 2127880468 993484979 1125383900) := by
  rw [First05Slot1Tail20]
  exact horner_step _ _ _ _ _ First05Slot1Horner21 First05Slot1Cell20
def First05Slot1Tail19 : List WideExact := (word 549429705 0 0 0 0 0 0 0) :: First05Slot1Tail20
theorem First05Slot1Horner19 : horner PinnedGamma First05Slot1Tail19 = (word 728823474 387160834 1926231764 1644644500 1431192613 806516288 2020421539 976354992) := by
  rw [First05Slot1Tail19]
  exact horner_step _ _ _ _ _ First05Slot1Horner20 First05Slot1Cell19
def First05Slot1Tail18 : List WideExact := (word 704044393 0 0 0 0 0 0 0) :: First05Slot1Tail19
theorem First05Slot1Horner18 : horner PinnedGamma First05Slot1Tail18 = (word 444558792 2140985909 12199317 1565172089 2128399198 85943479 1158730948 366271600) := by
  rw [First05Slot1Tail18]
  exact horner_step _ _ _ _ _ First05Slot1Horner19 First05Slot1Cell18
def First05Slot1Tail17 : List WideExact := (word 1175221063 0 0 0 0 0 0 0) :: First05Slot1Tail18
theorem First05Slot1Horner17 : horner PinnedGamma First05Slot1Tail17 = (word 1711832891 428733643 905699965 1773558134 2051864955 1154072957 713217322 2087992912) := by
  rw [First05Slot1Tail17]
  exact horner_step _ _ _ _ _ First05Slot1Horner18 First05Slot1Cell17
def First05Slot1Tail16 : List WideExact := (word 1082773250 0 0 0 0 0 0 0) :: First05Slot1Tail17
theorem First05Slot1Horner16 : horner PinnedGamma First05Slot1Tail16 = (word 64406373 205669871 1665672120 1681366269 1464745994 1559160186 1840258017 588102606) := by
  rw [First05Slot1Tail16]
  exact horner_step _ _ _ _ _ First05Slot1Horner17 First05Slot1Cell16
def First05Slot1Tail15 : List WideExact := (word 923867447 0 0 0 0 0 0 0) :: First05Slot1Tail16
theorem First05Slot1Horner15 : horner PinnedGamma First05Slot1Tail15 = (word 1534746980 141888126 2083326341 1036659090 1992103672 800019737 1779930848 372163232) := by
  rw [First05Slot1Tail15]
  exact horner_step _ _ _ _ _ First05Slot1Horner16 First05Slot1Cell15
def First05Slot1Tail14 : List WideExact := (word 1739217648 0 0 0 0 0 0 0) :: First05Slot1Tail15
theorem First05Slot1Horner14 : horner PinnedGamma First05Slot1Tail14 = (word 1576097700 40976660 946553670 1498263010 1679963043 798156811 1764923504 1219502459) := by
  rw [First05Slot1Tail14]
  exact horner_step _ _ _ _ _ First05Slot1Horner15 First05Slot1Cell14
def First05Slot1Tail13 : List WideExact := (word 359904804 0 0 0 0 0 0 0) :: First05Slot1Tail14
theorem First05Slot1Horner13 : horner PinnedGamma First05Slot1Tail13 = (word 993953263 226637418 269017341 965733069 1917192808 384876189 363919182 822373160) := by
  rw [First05Slot1Tail13]
  exact horner_step _ _ _ _ _ First05Slot1Horner14 First05Slot1Cell13
def First05Slot1Tail12 : List WideExact := (word 608019463 0 0 0 0 0 0 0) :: First05Slot1Tail13
theorem First05Slot1Horner12 : horner PinnedGamma First05Slot1Tail12 = (word 1685988956 383759592 1592668632 866129766 1545605908 958583857 1103271974 1405345242) := by
  rw [First05Slot1Tail12]
  exact horner_step _ _ _ _ _ First05Slot1Horner13 First05Slot1Cell12
def First05Slot1Tail11 : List WideExact := (word 1056029453 0 0 0 0 0 0 0) :: First05Slot1Tail12
theorem First05Slot1Horner11 : horner PinnedGamma First05Slot1Tail11 = (word 781046435 27782595 1242951990 1267884643 1145652875 1474290299 1082314998 152893472) := by
  rw [First05Slot1Tail11]
  exact horner_step _ _ _ _ _ First05Slot1Horner12 First05Slot1Cell11
def First05Slot1Tail10 : List WideExact := (word 64114309 0 0 0 0 0 0 0) :: First05Slot1Tail11
theorem First05Slot1Horner10 : horner PinnedGamma First05Slot1Tail10 = (word 818235744 1966999315 566837215 1463560840 102037924 1377111320 855613180 495582965) := by
  rw [First05Slot1Tail10]
  exact horner_step _ _ _ _ _ First05Slot1Horner11 First05Slot1Cell10
def First05Slot1Tail9 : List WideExact := (word 1474796081 0 0 0 0 0 0 0) :: First05Slot1Tail10
theorem First05Slot1Horner9 : horner PinnedGamma First05Slot1Tail9 = (word 726253300 1972392823 882794973 982687827 1105778262 955896985 581794311 561319858) := by
  rw [First05Slot1Tail9]
  exact horner_step _ _ _ _ _ First05Slot1Horner10 First05Slot1Cell9
def First05Slot1Tail8 : List WideExact := (word 1274995104 0 0 0 0 0 0 0) :: First05Slot1Tail9
theorem First05Slot1Horner8 : horner PinnedGamma First05Slot1Tail8 = (word 1895432950 688895625 144591888 1252968684 443775403 2126884172 763140547 847093254) := by
  rw [First05Slot1Tail8]
  exact horner_step _ _ _ _ _ First05Slot1Horner9 First05Slot1Cell8
def First05Slot1Tail7 : List WideExact := (word 1292788191 0 0 0 0 0 0 0) :: First05Slot1Tail8
theorem First05Slot1Horner7 : horner PinnedGamma First05Slot1Tail7 = (word 420165279 1365290411 1734997748 126575953 969327072 1656064715 1047974242 1238223444) := by
  rw [First05Slot1Tail7]
  exact horner_step _ _ _ _ _ First05Slot1Horner8 First05Slot1Cell7
def First05Slot1Tail6 : List WideExact := (word 2120945090 0 0 0 0 0 0 0) :: First05Slot1Tail7
theorem First05Slot1Horner6 : horner PinnedGamma First05Slot1Tail6 = (word 814110467 53791270 368606507 1776790472 405464561 415295321 641880691 745947384) := by
  rw [First05Slot1Tail6]
  exact horner_step _ _ _ _ _ First05Slot1Horner7 First05Slot1Cell6
def First05Slot1Tail5 : List WideExact := (word 604120584 0 0 0 0 0 0 0) :: First05Slot1Tail6
theorem First05Slot1Horner5 : horner PinnedGamma First05Slot1Tail5 = (word 1699633641 535169577 1515544922 2074106618 1567776733 1365339921 2071454930 1778799130) := by
  rw [First05Slot1Tail5]
  exact horner_step _ _ _ _ _ First05Slot1Horner6 First05Slot1Cell5
def First05Slot1Tail4 : List WideExact := (word 873592921 0 0 0 0 0 0 0) :: First05Slot1Tail5
theorem First05Slot1Horner4 : horner PinnedGamma First05Slot1Tail4 = (word 1529679192 814875760 1673167612 1072576248 1408158658 1998362724 903672992 921492425) := by
  rw [First05Slot1Tail4]
  exact horner_step _ _ _ _ _ First05Slot1Horner5 First05Slot1Cell4
def First05Slot1Tail3 : List WideExact := (word 1334453124 0 0 0 0 0 0 0) :: First05Slot1Tail4
theorem First05Slot1Horner3 : horner PinnedGamma First05Slot1Tail3 = (word 1638205463 1745167415 2066919536 1607946205 1208965612 1222821331 592640613 1203563321) := by
  rw [First05Slot1Tail3]
  exact horner_step _ _ _ _ _ First05Slot1Horner4 First05Slot1Cell3
def First05Slot1Tail2 : List WideExact := (word 452187806 0 0 0 0 0 0 0) :: First05Slot1Tail3
theorem First05Slot1Horner2 : horner PinnedGamma First05Slot1Tail2 = (word 1610235999 774984585 764117650 2124741233 1404015420 1318924618 1913524075 796224495) := by
  rw [First05Slot1Tail2]
  exact horner_step _ _ _ _ _ First05Slot1Horner3 First05Slot1Cell2
def First05Slot1Tail1 : List WideExact := (word 1654198825 0 0 0 0 0 0 0) :: First05Slot1Tail2
theorem First05Slot1Horner1 : horner PinnedGamma First05Slot1Tail1 = (word 1601946533 38043708 725222646 1186685736 1843121 1758893373 2140950446 2048327025) := by
  rw [First05Slot1Tail1]
  exact horner_step _ _ _ _ _ First05Slot1Horner2 First05Slot1Cell1
def First05Slot1Tail0 : List WideExact := (word 956508122 0 0 0 0 0 0 0) :: First05Slot1Tail1
theorem First05Slot1Horner0 : horner PinnedGamma First05Slot1Tail0 = (word 1267623169 1169371112 130259172 1250137112 1299781774 1344807236 1984331602 1033687992) := by
  rw [First05Slot1Tail0]
  exact horner_step _ _ _ _ _ First05Slot1Horner1 First05Slot1Cell0
theorem First05Slot1Spine : List.ofFn First05Slot1 = First05Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First05Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨79656,by omega⟩ : Fin 262144) 1) = (word 1267623169 1169371112 130259172 1250137112 1299781774 1344807236 1984331602 1033687992) := by
  rw [first_batched_horner,First05Word1,First05Slot1Spine,First05Slot1Horner0]
#print axioms First05Slot1Actual
end AspisRefine.PinnedArithmetic
