import AspisPinnedFirst11Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First11Slot0Cell28 : (word 1192939350 165381761 488283393 990797268 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1192939350 165381761 488283393 990797268 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First11Slot0Cell27 : (word 287192600 864210136 717092378 1895887918 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1192939350 165381761 488283393 990797268 0 0 0 0) = (word 726999228 448655943 1283218052 916213107 996980137 973529520 1427125005 1488963533) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-773832661883975130) 726999228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5290268989944517386) 448655943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1628617829987668977) 1283218052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3149205488440433161) 916213107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1064591776781718656) 996980137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3998389598480538976) 973529520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (252056992515963406) 1427125005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3451238882743763160) 1488963533 2147483647).mpr (by norm_num)
theorem First11Slot0Cell26 : (word 1264920761 2118187251 1871395864 661219061 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 726999228 448655943 1283218052 916213107 996980137 973529520 1427125005 1488963533) = (word 2102334151 380674052 1428215273 949779477 573044252 520159526 1033439792 1657310781) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4176445199813541799) 2102334151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21632247015263323111) 380674052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1306023942634404403) 1428215273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11152338578645867104) 949779477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-652003977713370512) 573044252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15745626148609563141) 520159526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2968141220904640706) 1033439792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10325757544356618925) 1657310781 2147483647).mpr (by norm_num)
theorem First11Slot0Cell25 : (word 123773767 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2102334151 380674052 1428215273 949779477 573044252 520159526 1033439792 1657310781) = (word 714822095 2059190909 1985366226 905513527 430768131 1890243511 293338076 459032428) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3550534512877804936) 714822095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20543885605809400896) 2059190909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2960678688265954729) 1985366226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10405221042056036196) 905513527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (653989230712070280) 430768131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16065671807612574957) 1890243511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3278957143406516111) 293338076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9954332293446401652) 459032428 2147483647).mpr (by norm_num)
theorem First11Slot0Cell24 : (word 1519598621 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 714822095 2059190909 1985366226 905513527 430768131 1890243511 293338076 459032428) = (word 546886542 1901509292 1221980706 2077418457 467996793 1318428938 177158243 1976995065) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3500145986817303547) 546886542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17780194273607997871) 1901509292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1262858734847977269) 1221980706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12475710100038591326) 2077418457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3144257807140103140) 467996793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14575392467546881172) 1318428938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1242301841662026368) 177158243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11159792637145740394) 1976995065 2147483647).mpr (by norm_num)
theorem First11Slot0Cell23 : (word 1381624216 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 546886542 1901509292 1221980706 2077418457 467996793 1318428938 177158243 1976995065) = (word 2048568651 356330200 862507154 1195304126 376142346 1873002737 79704978 1202061430) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-16639361286044355796) 2048568651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20281617777100299009) 356330200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5080735534567023443) 862507154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13257417912865998344) 1195304126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10920992079584048405) 376142346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16359887622116459188) 1873002737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3083771834666600483) 79704978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13273848336025756412) 1202061430 2147483647).mpr (by norm_num)
theorem First11Slot0Cell22 : (word 1924706130 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2048568651 356330200 862507154 1195304126 376142346 1873002737 79704978 1202061430) = (word 1125261735 219609206 1126045312 979687133 570543357 1582485837 1576769721 670078742) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8268034370954195822) 1125261735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14042031502902449649) 219609206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-833367110112541582) 1126045312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10619543610215133583) 979687133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2502808012943961537) 570543357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12573147943778466410) 1582485837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-777523730156864473) 1576769721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10123391178535965132) 670078742 2147483647).mpr (by norm_num)
theorem First11Slot0Cell21 : (word 1779896681 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1125261735 219609206 1126045312 979687133 570543357 1582485837 1576769721 670078742) = (word 655339061 1192938832 376583713 1820965527 639624422 1376004527 1190149579 1094492782) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-831664329997352240) 655339061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19876903370600540337) 1192938832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1559531639479538330) 376583713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11092804921163422714) 1820965527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2340399862508051033) 639624422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14761489240777652522) 1376004527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2595506983153307160) 1190149579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9828969528131689217) 1094492782 2147483647).mpr (by norm_num)
theorem First11Slot0Cell20 : (word 1826262622 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 655339061 1192938832 376583713 1820965527 639624422 1376004527 1190149579 1094492782) = (word 925486533 1194215116 594903468 1946532388 1853294881 330984316 691476717 1639642276) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9776594968351821714) 925486533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19192852730074422027) 1194215116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2477594798262198180) 594903468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12260704638465486417) 1946532388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4385042931079404605) 1853294881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15089040105751205737) 330984316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1632059720313105340) 691476717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10862378467517603150) 1639642276 2147483647).mpr (by norm_num)
theorem First11Slot0Cell19 : (word 2109562501 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 925486533 1194215116 594903468 1946532388 1853294881 330984316 691476717 1639642276) = (word 1593786383 1546931672 376083794 552796313 2032189087 604660774 1928579091 1734333752) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10477078260451942808) 1593786383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20210609687462103288) 1546931672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (883252312773407417) 376083794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12359370773233165342) 552796313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4313079583510952784) 2032189087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15156023121009467054) 604660774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (604124934656964409) 1928579091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11302995303275640967) 1734333752 2147483647).mpr (by norm_num)
theorem First11Slot0Cell18 : (word 286879869 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1593786383 1546931672 376083794 552796313 2032189087 604660774 1928579091 1734333752) = (word 37492368 1104096090 70366552 501302013 2108659903 196170575 1499897932 919274081) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3155825387148962943) 37492368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24421252157264346224) 1104096090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3587280776361708447) 70366552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14389116230495662343) 501302013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1170076571918513117) 2108659903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20201067368295701455) 196170575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4330567965867251470) 1499897932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10468674261806127826) 919274081 2147483647).mpr (by norm_num)
theorem First11Slot0Cell17 : (word 1056044272 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 37492368 1104096090 70366552 501302013 2108659903 196170575 1499897932 919274081) = (word 1843218245 1506934463 925427091 1091617873 205423288 1634120711 62768058 641547609) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1600840886096498718) 1843218245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16716234836873445555) 1506934463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2752331458009130961) 925427091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9666175497293690242) 1091617873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (713629365374541431) 205423288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12400779816716328176) 1634120711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3453159674443306718) 62768058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6767375130217162161) 641547609 2147483647).mpr (by norm_num)
theorem First11Slot0Cell16 : (word 279589149 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1843218245 1506934463 925427091 1091617873 205423288 1634120711 62768058 641547609) = (word 373441792 1626616774 177645912 543108842 115355286 738977517 1299699605 285415272) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5959254864362384779) 373441792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13396877910810142926) 1626616774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1125214648403899682) 177645912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10879297064146641108) 543108842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2613786968241454749) 115355286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12747826455362741677) 738977517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-758714662051719804) 1299699605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9420522172784984420) 285415272 2147483647).mpr (by norm_num)
theorem First11Slot0Cell15 : (word 758942315 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 373441792 1626616774 177645912 543108842 115355286 738977517 1299699605 285415272) = (word 832179357 1195466984 1208073324 796157347 711993890 1024208180 375150006 374514447) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1607771802531400579) 832179357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12849088410083597628) 1195466984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1163400716253122048) 1208073324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8015178902269665316) 796157347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-868755274502174010) 711993890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11057356538802138834) 1024208180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (121250154752691447) 375150006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5574964287829844503) 374514447 2147483647).mpr (by norm_num)
theorem First11Slot0Cell14 : (word 1903679007 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 832179357 1195466984 1208073324 796157347 711993890 1024208180 375150006 374514447) = (word 2096090041 468171014 2078729101 968461440 774810627 866307645 1194922534 1053691149) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1714183066982560624) 2096090041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13526087046446913537) 468171014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (887192818119278904) 2078729101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9059301392384481090) 968461440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-544190093589913593) 774810627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10738020486917690560) 866307645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1732213654358914014) 1194922534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7934943280625673037) 1053691149 2147483647).mpr (by norm_num)
theorem First11Slot0Cell13 : (word 1298110315 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2096090041 468171014 2078729101 968461440 774810627 866307645 1194922534 1053691149) = (word 1292991888 2088603215 829229049 1511746036 1096685698 549910569 2011871076 1780961067) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1010514359275051687) 1292991888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22939853537661163466) 2088603215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4774627717509759679) 829229049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11805388369145435545) 1511746036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3587868739083223370) 1096685698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17098631420667093703) 549910569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5295596520478817647) 2011871076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11125525949064130906) 1780961067 2147483647).mpr (by norm_num)
theorem First11Slot0Cell12 : (word 2072103317 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1292991888 2088603215 829229049 1511746036 1096685698 549910569 2011871076 1780961067) = (word 1979397498 34866793 866173991 992797985 1199874112 1246106822 670467325 1210997030) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7174846214593081671) 1979397498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27718687369593546696) 34866793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (577204731430795997) 866173991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15327617299699965867) 992797985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2608169794181478023) 1199874112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22070567012804937019) 1246106822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1890508562547713522) 670467325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12593365073866857348) 1210997030 2147483647).mpr (by norm_num)
theorem First11Slot0Cell11 : (word 859999694 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1979397498 34866793 866173991 992797985 1199874112 1246106822 670467325 1210997030) = (word 2078515315 1499444246 398260059 1683966806 927245655 1570556658 1765225117 403445238) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4067241780179427800) 2078515315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16859742095876556763) 1499444246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2775233870213529178) 398260059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10725554882035426471) 1683966806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1234268134005974191) 927245655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13518326851250376100) 1570556658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2372168525526592820) 1765225117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9692291259985049307) 403445238 2147483647).mpr (by norm_num)
theorem First11Slot0Cell10 : (word 2136770626 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2078515315 1499444246 398260059 1683966806 927245655 1570556658 1765225117 403445238) = (word 1237561445 430014104 1558537953 1800539402 1243726777 801059326 655416865 990847863) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2540491385299601585) 1237561445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22474010658762001237) 430014104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1718442114824741602) 1558537953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14980280924619980996) 1800539402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2286438785236050893) 1243726777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18709458369809514357) 801059326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1209707537209581808) 655416865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11601424636735000314) 990847863 2147483647).mpr (by norm_num)
theorem First11Slot0Cell9 : (word 1335940933 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1237561445 430014104 1558537953 1800539402 1243726777 801059326 655416865 990847863) = (word 427303248 1651374870 881310312 1852973194 1251407407 1420434980 553942301 1718940978) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4723244576531231449) 427303248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20064792635947421154) 1651374870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2588704351651225759) 881310312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11315358787656854221) 1852973194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-350634752751804650) 1251407407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13966599792382670107) 1420434980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2458067423518711428) 553942301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11376245648336871143) 1718940978 2147483647).mpr (by norm_num)
theorem First11Slot0Cell8 : (word 1082690615 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 427303248 1651374870 881310312 1852973194 1251407407 1420434980 553942301 1718940978) = (word 1575325804 1645246546 1823593577 1886441511 375377749 684594879 1288056230 1737802496) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13700984829943944535) 1575325804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20795231109382240070) 1645246546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3077474882588730722) 1823593577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13920704120237343452) 1886441511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7973194511320038485) 375377749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16387443570593123463) 684594879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1473024113828649752) 1288056230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12895691803653004352) 1737802496 2147483647).mpr (by norm_num)
theorem First11Slot0Cell7 : (word 843419000 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1575325804 1645246546 1823593577 1886441511 375377749 684594879 1288056230 1737802496) = (word 55411699 1784170121 1628549764 186222950 168410482 13297013 1115558117 1459973972) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7914255873760317561) 55411699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26789810604928874727) 1784170121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (147068372641429173) 1628549764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14156408453298271339) 186222950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3619006393853652037) 168410482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20558076310994352761) 13297013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1481618899838339025) 1115558117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13596861915100998547) 1459973972 2147483647).mpr (by norm_num)
theorem First11Slot0Cell6 : (word 665912382 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 55411699 1784170121 1628549764 186222950 168410482 13297013 1115558117 1459973972) = (word 1676524216 701900184 1881874389 1606091046 646267450 1064646904 1447889302 907600732) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2815663142601476059) 1676524216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18363541716736497097) 701900184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-379212946952054741) 1881874389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8217977801184297627) 1606091046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3529196310123399956) 646267450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14074208885465543714) 1064646904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2835935554562326749) 1447889302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7401989827725792843) 907600732 2147483647).mpr (by norm_num)
theorem First11Slot0Cell5 : (word 45365836 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1676524216 701900184 1881874389 1606091046 646267450 1064646904 1447889302 907600732) = (word 2118497216 1966474418 430025473 1642620264 1988987358 967339581 1607695582 1503245322) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1501906625589058562) 2118497216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24656245059472907311) 1966474418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2974465224634192455) 430025473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12988216982597374038) 1642620264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1880912657743665581) 1988987358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17941367908985690141) 967339581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3568287715265431379) 1607695582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12330570368482523953) 1503245322 2147483647).mpr (by norm_num)
theorem First11Slot0Cell4 : (word 343567622 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2118497216 1966474418 430025473 1642620264 1988987358 967339581 1607695582 1503245322) = (word 803052814 2061096562 1736980873 1489333254 2098114697 2097384272 1794574259 1352832904) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6697534066456890225) 803052814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26267075221094337264) 2061096562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2601085845567333874) 1736980873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17027383315120428593) 1489333254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-461582533874782649) 2098114697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21873980684810555448) 2097384272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2288044755662503561) 1794574259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13290284600485048490) 1352832904 2147483647).mpr (by norm_num)
theorem First11Slot0Cell3 : (word 298425506 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 803052814 2061096562 1736980873 1489333254 2098114697 2097384272 1794574259 1352832904) = (word 1032714530 2140310080 1371395686 63849933 235977017 2039204310 458622370 1313217207) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5453249951307291388) 1032714530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31340834209299203303) 2140310080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1189478843266241789) 1371395686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19531396005405875050) 63849933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1591214156600902934) 235977017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23939627608320671968) 2039204310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3736830588739272291) 458622370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16397388104134535039) 1313217207 2147483647).mpr (by norm_num)
theorem First11Slot0Cell2 : (word 1757941454 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1032714530 2140310080 1371395686 63849933 235977017 2039204310 458622370 1313217207) = (word 1432041190 1093282210 1499037205 1017462155 126790942 256582446 653241822 332937600) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6102143026401276823) 1432041190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16902101706476192184) 1093282210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2799194734935214170) 1499037205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12343452248369249457) 1017462155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4833946431121658251) 126790942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16017942897445097157) 256582446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (531729407055594422) 653241822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10067108638288059790) 332937600 2147483647).mpr (by norm_num)
theorem First11Slot0Cell1 : (word 307793975 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1432041190 1093282210 1499037205 1017462155 126790942 256582446 653241822 332937600) = (word 1808912625 1633036142 1434835848 2078261547 1767754010 1033593451 1418970995 1066998751) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (705615134101085822) 1808912625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15034337865998582311) 1633036142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2523015851099996271) 1434835848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7920304903535893113) 2078261547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1431047597633934512) 1767754010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11465540379925795316) 1033593451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2629214573900207616) 1418970995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7426211205745390688) 1066998751 2147483647).mpr (by norm_num)
theorem First11Slot0Cell0 : (word 1695471091 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1808912625 1633036142 1434835848 2078261547 1767754010 1033593451 1418970995 1066998751) = (word 1975902255 2026142267 1915820298 425377246 1866527255 360258821 1101126671 2117307243) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4527056108284769464) 1975902255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27677159687153937925) 2026142267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3376029609953654516) 1915820298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16704501350216900328) 425377246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (432225929578793909) 1866527255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21001970688086319838) 360258821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3282924313161975685) 1101126671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14509918030558421060) 2117307243 2147483647).mpr (by norm_num)
def First11Slot0Tail29 : List WideExact := []
theorem First11Slot0Horner29 : horner PinnedGamma First11Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First11Slot0Tail28 : List WideExact := (word 1192939350 165381761 488283393 990797268 0 0 0 0) :: First11Slot0Tail29
theorem First11Slot0Horner28 : horner PinnedGamma First11Slot0Tail28 = (word 1192939350 165381761 488283393 990797268 0 0 0 0) := by
  rw [First11Slot0Tail28]
  exact horner_step _ _ _ _ _ First11Slot0Horner29 First11Slot0Cell28
def First11Slot0Tail27 : List WideExact := (word 287192600 864210136 717092378 1895887918 0 0 0 0) :: First11Slot0Tail28
theorem First11Slot0Horner27 : horner PinnedGamma First11Slot0Tail27 = (word 726999228 448655943 1283218052 916213107 996980137 973529520 1427125005 1488963533) := by
  rw [First11Slot0Tail27]
  exact horner_step _ _ _ _ _ First11Slot0Horner28 First11Slot0Cell27
def First11Slot0Tail26 : List WideExact := (word 1264920761 2118187251 1871395864 661219061 0 0 0 0) :: First11Slot0Tail27
theorem First11Slot0Horner26 : horner PinnedGamma First11Slot0Tail26 = (word 2102334151 380674052 1428215273 949779477 573044252 520159526 1033439792 1657310781) := by
  rw [First11Slot0Tail26]
  exact horner_step _ _ _ _ _ First11Slot0Horner27 First11Slot0Cell26
def First11Slot0Tail25 : List WideExact := (word 123773767 0 0 0 0 0 0 0) :: First11Slot0Tail26
theorem First11Slot0Horner25 : horner PinnedGamma First11Slot0Tail25 = (word 714822095 2059190909 1985366226 905513527 430768131 1890243511 293338076 459032428) := by
  rw [First11Slot0Tail25]
  exact horner_step _ _ _ _ _ First11Slot0Horner26 First11Slot0Cell25
def First11Slot0Tail24 : List WideExact := (word 1519598621 0 0 0 0 0 0 0) :: First11Slot0Tail25
theorem First11Slot0Horner24 : horner PinnedGamma First11Slot0Tail24 = (word 546886542 1901509292 1221980706 2077418457 467996793 1318428938 177158243 1976995065) := by
  rw [First11Slot0Tail24]
  exact horner_step _ _ _ _ _ First11Slot0Horner25 First11Slot0Cell24
def First11Slot0Tail23 : List WideExact := (word 1381624216 0 0 0 0 0 0 0) :: First11Slot0Tail24
theorem First11Slot0Horner23 : horner PinnedGamma First11Slot0Tail23 = (word 2048568651 356330200 862507154 1195304126 376142346 1873002737 79704978 1202061430) := by
  rw [First11Slot0Tail23]
  exact horner_step _ _ _ _ _ First11Slot0Horner24 First11Slot0Cell23
def First11Slot0Tail22 : List WideExact := (word 1924706130 0 0 0 0 0 0 0) :: First11Slot0Tail23
theorem First11Slot0Horner22 : horner PinnedGamma First11Slot0Tail22 = (word 1125261735 219609206 1126045312 979687133 570543357 1582485837 1576769721 670078742) := by
  rw [First11Slot0Tail22]
  exact horner_step _ _ _ _ _ First11Slot0Horner23 First11Slot0Cell22
def First11Slot0Tail21 : List WideExact := (word 1779896681 0 0 0 0 0 0 0) :: First11Slot0Tail22
theorem First11Slot0Horner21 : horner PinnedGamma First11Slot0Tail21 = (word 655339061 1192938832 376583713 1820965527 639624422 1376004527 1190149579 1094492782) := by
  rw [First11Slot0Tail21]
  exact horner_step _ _ _ _ _ First11Slot0Horner22 First11Slot0Cell21
def First11Slot0Tail20 : List WideExact := (word 1826262622 0 0 0 0 0 0 0) :: First11Slot0Tail21
theorem First11Slot0Horner20 : horner PinnedGamma First11Slot0Tail20 = (word 925486533 1194215116 594903468 1946532388 1853294881 330984316 691476717 1639642276) := by
  rw [First11Slot0Tail20]
  exact horner_step _ _ _ _ _ First11Slot0Horner21 First11Slot0Cell20
def First11Slot0Tail19 : List WideExact := (word 2109562501 0 0 0 0 0 0 0) :: First11Slot0Tail20
theorem First11Slot0Horner19 : horner PinnedGamma First11Slot0Tail19 = (word 1593786383 1546931672 376083794 552796313 2032189087 604660774 1928579091 1734333752) := by
  rw [First11Slot0Tail19]
  exact horner_step _ _ _ _ _ First11Slot0Horner20 First11Slot0Cell19
def First11Slot0Tail18 : List WideExact := (word 286879869 0 0 0 0 0 0 0) :: First11Slot0Tail19
theorem First11Slot0Horner18 : horner PinnedGamma First11Slot0Tail18 = (word 37492368 1104096090 70366552 501302013 2108659903 196170575 1499897932 919274081) := by
  rw [First11Slot0Tail18]
  exact horner_step _ _ _ _ _ First11Slot0Horner19 First11Slot0Cell18
def First11Slot0Tail17 : List WideExact := (word 1056044272 0 0 0 0 0 0 0) :: First11Slot0Tail18
theorem First11Slot0Horner17 : horner PinnedGamma First11Slot0Tail17 = (word 1843218245 1506934463 925427091 1091617873 205423288 1634120711 62768058 641547609) := by
  rw [First11Slot0Tail17]
  exact horner_step _ _ _ _ _ First11Slot0Horner18 First11Slot0Cell17
def First11Slot0Tail16 : List WideExact := (word 279589149 0 0 0 0 0 0 0) :: First11Slot0Tail17
theorem First11Slot0Horner16 : horner PinnedGamma First11Slot0Tail16 = (word 373441792 1626616774 177645912 543108842 115355286 738977517 1299699605 285415272) := by
  rw [First11Slot0Tail16]
  exact horner_step _ _ _ _ _ First11Slot0Horner17 First11Slot0Cell16
def First11Slot0Tail15 : List WideExact := (word 758942315 0 0 0 0 0 0 0) :: First11Slot0Tail16
theorem First11Slot0Horner15 : horner PinnedGamma First11Slot0Tail15 = (word 832179357 1195466984 1208073324 796157347 711993890 1024208180 375150006 374514447) := by
  rw [First11Slot0Tail15]
  exact horner_step _ _ _ _ _ First11Slot0Horner16 First11Slot0Cell15
def First11Slot0Tail14 : List WideExact := (word 1903679007 0 0 0 0 0 0 0) :: First11Slot0Tail15
theorem First11Slot0Horner14 : horner PinnedGamma First11Slot0Tail14 = (word 2096090041 468171014 2078729101 968461440 774810627 866307645 1194922534 1053691149) := by
  rw [First11Slot0Tail14]
  exact horner_step _ _ _ _ _ First11Slot0Horner15 First11Slot0Cell14
def First11Slot0Tail13 : List WideExact := (word 1298110315 0 0 0 0 0 0 0) :: First11Slot0Tail14
theorem First11Slot0Horner13 : horner PinnedGamma First11Slot0Tail13 = (word 1292991888 2088603215 829229049 1511746036 1096685698 549910569 2011871076 1780961067) := by
  rw [First11Slot0Tail13]
  exact horner_step _ _ _ _ _ First11Slot0Horner14 First11Slot0Cell13
def First11Slot0Tail12 : List WideExact := (word 2072103317 0 0 0 0 0 0 0) :: First11Slot0Tail13
theorem First11Slot0Horner12 : horner PinnedGamma First11Slot0Tail12 = (word 1979397498 34866793 866173991 992797985 1199874112 1246106822 670467325 1210997030) := by
  rw [First11Slot0Tail12]
  exact horner_step _ _ _ _ _ First11Slot0Horner13 First11Slot0Cell12
def First11Slot0Tail11 : List WideExact := (word 859999694 0 0 0 0 0 0 0) :: First11Slot0Tail12
theorem First11Slot0Horner11 : horner PinnedGamma First11Slot0Tail11 = (word 2078515315 1499444246 398260059 1683966806 927245655 1570556658 1765225117 403445238) := by
  rw [First11Slot0Tail11]
  exact horner_step _ _ _ _ _ First11Slot0Horner12 First11Slot0Cell11
def First11Slot0Tail10 : List WideExact := (word 2136770626 0 0 0 0 0 0 0) :: First11Slot0Tail11
theorem First11Slot0Horner10 : horner PinnedGamma First11Slot0Tail10 = (word 1237561445 430014104 1558537953 1800539402 1243726777 801059326 655416865 990847863) := by
  rw [First11Slot0Tail10]
  exact horner_step _ _ _ _ _ First11Slot0Horner11 First11Slot0Cell10
def First11Slot0Tail9 : List WideExact := (word 1335940933 0 0 0 0 0 0 0) :: First11Slot0Tail10
theorem First11Slot0Horner9 : horner PinnedGamma First11Slot0Tail9 = (word 427303248 1651374870 881310312 1852973194 1251407407 1420434980 553942301 1718940978) := by
  rw [First11Slot0Tail9]
  exact horner_step _ _ _ _ _ First11Slot0Horner10 First11Slot0Cell9
def First11Slot0Tail8 : List WideExact := (word 1082690615 0 0 0 0 0 0 0) :: First11Slot0Tail9
theorem First11Slot0Horner8 : horner PinnedGamma First11Slot0Tail8 = (word 1575325804 1645246546 1823593577 1886441511 375377749 684594879 1288056230 1737802496) := by
  rw [First11Slot0Tail8]
  exact horner_step _ _ _ _ _ First11Slot0Horner9 First11Slot0Cell8
def First11Slot0Tail7 : List WideExact := (word 843419000 0 0 0 0 0 0 0) :: First11Slot0Tail8
theorem First11Slot0Horner7 : horner PinnedGamma First11Slot0Tail7 = (word 55411699 1784170121 1628549764 186222950 168410482 13297013 1115558117 1459973972) := by
  rw [First11Slot0Tail7]
  exact horner_step _ _ _ _ _ First11Slot0Horner8 First11Slot0Cell7
def First11Slot0Tail6 : List WideExact := (word 665912382 0 0 0 0 0 0 0) :: First11Slot0Tail7
theorem First11Slot0Horner6 : horner PinnedGamma First11Slot0Tail6 = (word 1676524216 701900184 1881874389 1606091046 646267450 1064646904 1447889302 907600732) := by
  rw [First11Slot0Tail6]
  exact horner_step _ _ _ _ _ First11Slot0Horner7 First11Slot0Cell6
def First11Slot0Tail5 : List WideExact := (word 45365836 0 0 0 0 0 0 0) :: First11Slot0Tail6
theorem First11Slot0Horner5 : horner PinnedGamma First11Slot0Tail5 = (word 2118497216 1966474418 430025473 1642620264 1988987358 967339581 1607695582 1503245322) := by
  rw [First11Slot0Tail5]
  exact horner_step _ _ _ _ _ First11Slot0Horner6 First11Slot0Cell5
def First11Slot0Tail4 : List WideExact := (word 343567622 0 0 0 0 0 0 0) :: First11Slot0Tail5
theorem First11Slot0Horner4 : horner PinnedGamma First11Slot0Tail4 = (word 803052814 2061096562 1736980873 1489333254 2098114697 2097384272 1794574259 1352832904) := by
  rw [First11Slot0Tail4]
  exact horner_step _ _ _ _ _ First11Slot0Horner5 First11Slot0Cell4
def First11Slot0Tail3 : List WideExact := (word 298425506 0 0 0 0 0 0 0) :: First11Slot0Tail4
theorem First11Slot0Horner3 : horner PinnedGamma First11Slot0Tail3 = (word 1032714530 2140310080 1371395686 63849933 235977017 2039204310 458622370 1313217207) := by
  rw [First11Slot0Tail3]
  exact horner_step _ _ _ _ _ First11Slot0Horner4 First11Slot0Cell3
def First11Slot0Tail2 : List WideExact := (word 1757941454 0 0 0 0 0 0 0) :: First11Slot0Tail3
theorem First11Slot0Horner2 : horner PinnedGamma First11Slot0Tail2 = (word 1432041190 1093282210 1499037205 1017462155 126790942 256582446 653241822 332937600) := by
  rw [First11Slot0Tail2]
  exact horner_step _ _ _ _ _ First11Slot0Horner3 First11Slot0Cell2
def First11Slot0Tail1 : List WideExact := (word 307793975 0 0 0 0 0 0 0) :: First11Slot0Tail2
theorem First11Slot0Horner1 : horner PinnedGamma First11Slot0Tail1 = (word 1808912625 1633036142 1434835848 2078261547 1767754010 1033593451 1418970995 1066998751) := by
  rw [First11Slot0Tail1]
  exact horner_step _ _ _ _ _ First11Slot0Horner2 First11Slot0Cell1
def First11Slot0Tail0 : List WideExact := (word 1695471091 0 0 0 0 0 0 0) :: First11Slot0Tail1
theorem First11Slot0Horner0 : horner PinnedGamma First11Slot0Tail0 = (word 1975902255 2026142267 1915820298 425377246 1866527255 360258821 1101126671 2117307243) := by
  rw [First11Slot0Tail0]
  exact horner_step _ _ _ _ _ First11Slot0Horner1 First11Slot0Cell0
theorem First11Slot0Spine : List.ofFn First11Slot0 = First11Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First11Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨126201,by omega⟩ : Fin 262144) 0) = (word 1975902255 2026142267 1915820298 425377246 1866527255 360258821 1101126671 2117307243) := by
  rw [first_batched_horner,First11Word0,First11Slot0Spine,First11Slot0Horner0]
#print axioms First11Slot0Actual
end AspisRefine.PinnedArithmetic
