import AspisPinnedArithmeticFinalFold1
import AspisPinnedArithmeticFinal02
import AspisPinnedFiniteIndexCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem FinalFold2Delta00 : (word 2136273245 443191010 2044317840 1979566915 431065447 1962417709 184061121 1084138060) - (word 954006665 458937292 1121891622 95041174 912080022 1049550895 1647329641 1435340814) = (word 1182266580 2131737365 922426218 1884525741 1666469072 912866814 684215127 1796280893) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-15746282) 2131737365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-481014575) 1666469072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1463268520) 684215127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-351202754) 1796280893 2147483647).mpr (by norm_num)
theorem FinalFold2Cell00 : (word 954006665 458937292 1121891622 95041174 912080022 1049550895 1647329641 1435340814) + (word 877733559 1761497112 1616413571 179616767 0 0 0 0) * (word 1182266580 2131737365 922426218 1884525741 1666469072 912866814 684215127 1796280893) = (word 1519952517 1553546142 758904355 191826774 331398509 2102911492 1334653998 2065303541) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3624130683620843050) 1519952517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11529898822521348052) 1553546142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-981806231041860283) 758904355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6937086712235693084) 191826774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1605060847593496038) 331398509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10572925389936704195) 2102911492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-33847987369298608) 1334653998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4556795086492405243) 2065303541 2147483647).mpr (by norm_num)
theorem FinalFold2Delta01 : (word 1341384930 550561465 725015153 932086681 1940969573 2101502066 1129296013 1795279453) - (word 1263611431 1380881108 175832644 1050128156 727214640 74606696 683263968 1121913828) = (word 77773499 1317164004 549182509 2029442172 1213754933 2026895370 446032045 673365625) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-830319643) 1317164004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-118041475) 2029442172 2147483647).mpr (by norm_num)
theorem FinalFold2Cell01 : (word 1263611431 1380881108 175832644 1050128156 727214640 74606696 683263968 1121913828) + (word 877733559 1761497112 1616413571 179616767 0 0 0 0) * (word 77773499 1317164004 549182509 2029442172 1213754933 2026895370 446032045 673365625) = (word 173949653 1304065894 1172631303 446681497 909029906 2073876591 2082312058 1870943882) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4584607995368973261) 173949653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8574421573312547177) 1304065894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3203691207367555228) 1172631303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4891744100775748329) 446681497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2473520083019359003) 909029906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6854228726920421122) 2073876591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (803231243374314076) 2082312058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4871031686849205124) 1870943882 2147483647).mpr (by norm_num)
theorem FinalFold2Delta02 : (word 368046593 733293427 1616276653 273946369 1881828177 1036337965 1901771008 726585180) - (word 1722263690 1729725126 1344580039 143929539 1131924625 439023437 2128340995 784733585) = (word 793266550 1151051948 271696614 130016830 749903552 597314528 1920913660 2089335242) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1354217097) 793266550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-996431699) 1151051948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-226569987) 1920913660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-58148405) 2089335242 2147483647).mpr (by norm_num)
theorem FinalFold2Cell02 : (word 1722263690 1729725126 1344580039 143929539 1131924625 439023437 2128340995 784733585) + (word 877733559 1761497112 1616413571 179616767 0 0 0 0) * (word 793266550 1151051948 271696614 130016830 749903552 597314528 1920913660 2089335242) = (word 1178318814 2075041741 1208322000 303621785 1052483963 920545454 659395973 2017491719) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-758618461348165936) 1178318814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3341399024680865378) 2075041741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1084951554054192239) 1208322000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2595772898724336435) 303621785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1343212092667431147) 1052483963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12019463497130900463) 920545454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-889441035338550953) 659395973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6317766083967585655) 2017491719 2147483647).mpr (by norm_num)
theorem FinalFold2Delta03 : (word 837664598 1532040919 1505566836 1230032606 1937504580 1623095463 282052175 867953669) - (word 182563892 1116545324 81080492 2088682701 2086496797 181651438 864523793 1016377091) = (word 655100706 415495595 1424486344 1288833552 1998491430 1441444025 1565012029 1999060225) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-858650095) 1288833552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-148992217) 1998491430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-582471618) 1565012029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-148423422) 1999060225 2147483647).mpr (by norm_num)
theorem FinalFold2Cell03 : (word 182563892 1116545324 81080492 2088682701 2086496797 181651438 864523793 1016377091) + (word 877733559 1761497112 1616413571 179616767 0 0 0 0) * (word 655100706 415495595 1424486344 1288833552 1998491430 1441444025 1565012029 1999060225) = (word 1031456383 1798927614 1299732388 1980812640 633046406 139326177 112991484 1141896374) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1646085792433086946) 1031456383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8268014724403015121) 1798927614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-35673415076163275) 1299732388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4429760833003550044) 1980812640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (43916928124942617) 633046406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13981003580249796993) 139326177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (823805919302164159) 112991484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7200338669670398199) 1141896374 2147483647).mpr (by norm_num)
theorem FinalFold2Delta04 : (word 896624106 288116808 719835880 351228271 2023288873 193954072 582532330 136723815) - (word 181373897 648991283 617450999 2027067173 2041383041 1152878475 931296638 1844488943) = (word 715250209 1786609172 102384881 471644745 2129389479 1188559244 1798719339 439718519) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-360874475) 1786609172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1675838902) 471644745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-18094168) 2129389479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-958924403) 1188559244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-348764308) 1798719339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1707765128) 439718519 2147483647).mpr (by norm_num)
theorem FinalFold2Cell04 : (word 181373897 648991283 617450999 2027067173 2041383041 1152878475 931296638 1844488943) + (word 877733559 1761497112 1616413571 179616767 0 0 0 0) * (word 715250209 1786609172 102384881 471644745 2129389479 1188559244 1798719339 439718519) = (word 2100553494 1599483910 1744417236 2094075868 250055779 1865047915 2057624058 1338071004) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3138508779183646386) 2100553494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4470385027733139719) 1599483910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (94300971518895453) 1744417236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3610699336664055815) 2094075868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4398532860665010104) 250055779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9690339553146330739) 1865047915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4032722309687452372) 2057624058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5858071969272511749) 1338071004 2147483647).mpr (by norm_num)
theorem FinalFold2Delta05 : (word 1387443495 1294016272 152354609 694262772 1517751182 922244458 1545471823 1831079277) - (word 1042347002 1139592490 1334371844 237170379 489328596 72658286 607288283 1195956076) = (word 345096493 154423782 965466412 457092393 1028422586 849586172 938183540 635123201) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-1182017235) 965466412 2147483647).mpr (by norm_num)
theorem FinalFold2Cell05 : (word 1042347002 1139592490 1334371844 237170379 489328596 72658286 607288283 1195956076) + (word 877733559 1761497112 1616413571 179616767 0 0 0 0) * (word 345096493 154423782 965466412 457092393 1028422586 849586172 938183540 635123201) = (word 547461574 463453180 1075879500 384469527 162766985 1732957414 851337888 39175383) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2075604530908990240) 547461574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4046449571173235479) 463453180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (572336895166376845) 1075879500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2413469442893532863) 384469527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1015829833290201301) 162766985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6349958051110038141) 1732957414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1214463797071780313) 851337888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3768081103210934589) 39175383 2147483647).mpr (by norm_num)
theorem FinalFold2Delta06 : (word 976163205 1443750097 552993046 927711337 1980155675 1195927934 1943992877 1654166401) - (word 876843196 2134640614 1819529538 996108460 601612305 1174072978 1940972116 1938695430) = (word 99320009 1456593130 880947155 2079086524 1378543370 21854956 3020761 1862954618) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-690890517) 1456593130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1266536492) 880947155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-68397123) 2079086524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-284529029) 1862954618 2147483647).mpr (by norm_num)
theorem FinalFold2Cell06 : (word 876843196 2134640614 1819529538 996108460 601612305 1174072978 1940972116 1938695430) + (word 877733559 1761497112 1616413571 179616767 0 0 0 0) * (word 99320009 1456593130 880947155 2079086524 1378543370 21854956 3020761 1862954618) = (word 637060436 2145229444 1338427681 850602402 504553894 1566152711 918291902 665794097) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3896432364710095228) 637060436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9541781825195027067) 2145229444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2990154362581083076) 1338427681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5748966326205041869) 850602402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2499821541861806452) 504553894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8141443320063797477) 1566152711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1054567059209245683) 918291902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1923435001589555790) 665794097 2147483647).mpr (by norm_num)
theorem FinalFold2Delta07 : (word 785569283 164207673 1469519115 405438591 510943146 1713551965 38417755 230342154) - (word 1371740176 503441780 1852381492 1217809780 887461034 1941675624 940029980 875674743) = (word 1561312754 1808249540 1764621270 1335112458 1770965759 1919359988 1245871422 1502151058) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (-586170893) 1561312754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-339234107) 1808249540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-382862377) 1764621270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-812371189) 1335112458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-376517888) 1770965759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-228123659) 1919359988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-901612225) 1245871422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-645332589) 1502151058 2147483647).mpr (by norm_num)
theorem FinalFold2Cell07 : (word 1371740176 503441780 1852381492 1217809780 887461034 1941675624 940029980 875674743) + (word 877733559 1761497112 1616413571 179616767 0 0 0 0) * (word 1561312754 1808249540 1764621270 1335112458 1770965759 1919359988 1245871422 1502151058) = (word 572399264 198329483 1752956294 837906445 1051895203 2056057242 1934121239 849799728) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (935239166179465342) 572399264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11900057323961796188) 198329483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1396005758331307480) 1752956294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7483565326882013700) 837906445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-990323833792671181) 1051895203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11852023208319860984) 2056057242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (965372258643932975) 1934121239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6933661983282841730) 849799728 2147483647).mpr (by norm_num)
def FinalFold2Values : Fin 8 → WideExact := ![(word 1519952517 1553546142 758904355 191826774 331398509 2102911492 1334653998 2065303541),(word 173949653 1304065894 1172631303 446681497 909029906 2073876591 2082312058 1870943882),(word 1178318814 2075041741 1208322000 303621785 1052483963 920545454 659395973 2017491719),(word 1031456383 1798927614 1299732388 1980812640 633046406 139326177 112991484 1141896374),(word 2100553494 1599483910 1744417236 2094075868 250055779 1865047915 2057624058 1338071004),(word 547461574 463453180 1075879500 384469527 162766985 1732957414 851337888 39175383),(word 637060436 2145229444 1338427681 850602402 504553894 1566152711 918291902 665794097),(word 572399264 198329483 1752956294 837906445 1051895203 2056057242 1934121239 849799728)]
theorem FinalFold2Input00 : FinalFold1Values ⟨0,by omega⟩ = (word 954006665 458937292 1121891622 95041174 912080022 1049550895 1647329641 1435340814) := by rfl
theorem FinalFold2Input01 : FinalFold1Values ⟨1,by omega⟩ = (word 2136273245 443191010 2044317840 1979566915 431065447 1962417709 184061121 1084138060) := by rfl
theorem FinalFold2Input02 : FinalFold1Values ⟨2,by omega⟩ = (word 1263611431 1380881108 175832644 1050128156 727214640 74606696 683263968 1121913828) := by rfl
theorem FinalFold2Input03 : FinalFold1Values ⟨3,by omega⟩ = (word 1341384930 550561465 725015153 932086681 1940969573 2101502066 1129296013 1795279453) := by rfl
theorem FinalFold2Input04 : FinalFold1Values ⟨4,by omega⟩ = (word 1722263690 1729725126 1344580039 143929539 1131924625 439023437 2128340995 784733585) := by rfl
theorem FinalFold2Input05 : FinalFold1Values ⟨5,by omega⟩ = (word 368046593 733293427 1616276653 273946369 1881828177 1036337965 1901771008 726585180) := by rfl
theorem FinalFold2Input06 : FinalFold1Values ⟨6,by omega⟩ = (word 182563892 1116545324 81080492 2088682701 2086496797 181651438 864523793 1016377091) := by rfl
theorem FinalFold2Input07 : FinalFold1Values ⟨7,by omega⟩ = (word 837664598 1532040919 1505566836 1230032606 1937504580 1623095463 282052175 867953669) := by rfl
theorem FinalFold2Input08 : FinalFold1Values ⟨8,by omega⟩ = (word 181373897 648991283 617450999 2027067173 2041383041 1152878475 931296638 1844488943) := by rfl
theorem FinalFold2Input09 : FinalFold1Values ⟨9,by omega⟩ = (word 896624106 288116808 719835880 351228271 2023288873 193954072 582532330 136723815) := by rfl
theorem FinalFold2Input10 : FinalFold1Values ⟨10,by omega⟩ = (word 1042347002 1139592490 1334371844 237170379 489328596 72658286 607288283 1195956076) := by rfl
theorem FinalFold2Input11 : FinalFold1Values ⟨11,by omega⟩ = (word 1387443495 1294016272 152354609 694262772 1517751182 922244458 1545471823 1831079277) := by rfl
theorem FinalFold2Input12 : FinalFold1Values ⟨12,by omega⟩ = (word 876843196 2134640614 1819529538 996108460 601612305 1174072978 1940972116 1938695430) := by rfl
theorem FinalFold2Input13 : FinalFold1Values ⟨13,by omega⟩ = (word 976163205 1443750097 552993046 927711337 1980155675 1195927934 1943992877 1654166401) := by rfl
theorem FinalFold2Input14 : FinalFold1Values ⟨14,by omega⟩ = (word 1371740176 503441780 1852381492 1217809780 887461034 1941675624 940029980 875674743) := by rfl
theorem FinalFold2Input15 : FinalFold1Values ⟨15,by omega⟩ = (word 785569283 164207673 1469519115 405438591 510943146 1713551965 38417755 230342154) := by rfl
theorem FinalFold2Output00 : FinalFold2Values ⟨0,by omega⟩ = (word 1519952517 1553546142 758904355 191826774 331398509 2102911492 1334653998 2065303541) := by rfl
theorem FinalFold2Output01 : FinalFold2Values ⟨1,by omega⟩ = (word 173949653 1304065894 1172631303 446681497 909029906 2073876591 2082312058 1870943882) := by rfl
theorem FinalFold2Output02 : FinalFold2Values ⟨2,by omega⟩ = (word 1178318814 2075041741 1208322000 303621785 1052483963 920545454 659395973 2017491719) := by rfl
theorem FinalFold2Output03 : FinalFold2Values ⟨3,by omega⟩ = (word 1031456383 1798927614 1299732388 1980812640 633046406 139326177 112991484 1141896374) := by rfl
theorem FinalFold2Output04 : FinalFold2Values ⟨4,by omega⟩ = (word 2100553494 1599483910 1744417236 2094075868 250055779 1865047915 2057624058 1338071004) := by rfl
theorem FinalFold2Output05 : FinalFold2Values ⟨5,by omega⟩ = (word 547461574 463453180 1075879500 384469527 162766985 1732957414 851337888 39175383) := by rfl
theorem FinalFold2Output06 : FinalFold2Values ⟨6,by omega⟩ = (word 637060436 2145229444 1338427681 850602402 504553894 1566152711 918291902 665794097) := by rfl
theorem FinalFold2Output07 : FinalFold2Values ⟨7,by omega⟩ = (word 572399264 198329483 1752956294 837906445 1051895203 2056057242 1934121239 849799728) := by rfl
theorem FinalFold2PointValue : AspisR1.LiteralOpeningView.eK Final02Point = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) := by rfl
theorem FinalFold2Index00 : FinalFold1Values ⟨0,by omega⟩ + AspisR1.LiteralOpeningView.eK Final02Point * (FinalFold1Values ⟨1,by omega⟩ - FinalFold1Values ⟨0,by omega⟩) = FinalFold2Values ⟨0,by omega⟩ := by
  rw [FinalFold2Input00,FinalFold2Input01,FinalFold2Output00,FinalFold2PointValue]
  exact fold_cell _ _ _ _ _ FinalFold2Delta00 FinalFold2Cell00
theorem FinalFold2Index01 : FinalFold1Values ⟨2,by omega⟩ + AspisR1.LiteralOpeningView.eK Final02Point * (FinalFold1Values ⟨3,by omega⟩ - FinalFold1Values ⟨2,by omega⟩) = FinalFold2Values ⟨1,by omega⟩ := by
  rw [FinalFold2Input02,FinalFold2Input03,FinalFold2Output01,FinalFold2PointValue]
  exact fold_cell _ _ _ _ _ FinalFold2Delta01 FinalFold2Cell01
theorem FinalFold2Index02 : FinalFold1Values ⟨4,by omega⟩ + AspisR1.LiteralOpeningView.eK Final02Point * (FinalFold1Values ⟨5,by omega⟩ - FinalFold1Values ⟨4,by omega⟩) = FinalFold2Values ⟨2,by omega⟩ := by
  rw [FinalFold2Input04,FinalFold2Input05,FinalFold2Output02,FinalFold2PointValue]
  exact fold_cell _ _ _ _ _ FinalFold2Delta02 FinalFold2Cell02
theorem FinalFold2Index03 : FinalFold1Values ⟨6,by omega⟩ + AspisR1.LiteralOpeningView.eK Final02Point * (FinalFold1Values ⟨7,by omega⟩ - FinalFold1Values ⟨6,by omega⟩) = FinalFold2Values ⟨3,by omega⟩ := by
  rw [FinalFold2Input06,FinalFold2Input07,FinalFold2Output03,FinalFold2PointValue]
  exact fold_cell _ _ _ _ _ FinalFold2Delta03 FinalFold2Cell03
theorem FinalFold2Index04 : FinalFold1Values ⟨8,by omega⟩ + AspisR1.LiteralOpeningView.eK Final02Point * (FinalFold1Values ⟨9,by omega⟩ - FinalFold1Values ⟨8,by omega⟩) = FinalFold2Values ⟨4,by omega⟩ := by
  rw [FinalFold2Input08,FinalFold2Input09,FinalFold2Output04,FinalFold2PointValue]
  exact fold_cell _ _ _ _ _ FinalFold2Delta04 FinalFold2Cell04
theorem FinalFold2Index05 : FinalFold1Values ⟨10,by omega⟩ + AspisR1.LiteralOpeningView.eK Final02Point * (FinalFold1Values ⟨11,by omega⟩ - FinalFold1Values ⟨10,by omega⟩) = FinalFold2Values ⟨5,by omega⟩ := by
  rw [FinalFold2Input10,FinalFold2Input11,FinalFold2Output05,FinalFold2PointValue]
  exact fold_cell _ _ _ _ _ FinalFold2Delta05 FinalFold2Cell05
theorem FinalFold2Index06 : FinalFold1Values ⟨12,by omega⟩ + AspisR1.LiteralOpeningView.eK Final02Point * (FinalFold1Values ⟨13,by omega⟩ - FinalFold1Values ⟨12,by omega⟩) = FinalFold2Values ⟨6,by omega⟩ := by
  rw [FinalFold2Input12,FinalFold2Input13,FinalFold2Output06,FinalFold2PointValue]
  exact fold_cell _ _ _ _ _ FinalFold2Delta06 FinalFold2Cell06
theorem FinalFold2Index07 : FinalFold1Values ⟨14,by omega⟩ + AspisR1.LiteralOpeningView.eK Final02Point * (FinalFold1Values ⟨15,by omega⟩ - FinalFold1Values ⟨14,by omega⟩) = FinalFold2Values ⟨7,by omega⟩ := by
  rw [FinalFold2Input14,FinalFold2Input15,FinalFold2Output07,FinalFold2PointValue]
  exact fold_cell _ _ _ _ _ FinalFold2Delta07 FinalFold2Cell07
attribute [local irreducible] FinalFold1Values FinalFold2Values
def FinalFold2Predicate (j : Fin 8) : Prop := FinalFold1Values ⟨2*j.val,by omega⟩ + AspisR1.LiteralOpeningView.eK Final02Point * (FinalFold1Values ⟨2*j.val+1,by omega⟩ - FinalFold1Values ⟨2*j.val,by omega⟩) = FinalFold2Values j
theorem FinalFold2All : ∀ j, FinalFold2Predicate j := by
  intro j
  fin_cases j
  · exact FinalFold2Index00
  · exact FinalFold2Index01
  · exact FinalFold2Index02
  · exact FinalFold2Index03
  · exact FinalFold2Index04
  · exact FinalFold2Index05
  · exact FinalFold2Index06
  · exact FinalFold2Index07
theorem FinalFold2Stage : AspisFuture.StageD.fold (AspisR1.LiteralOpeningView.eK Final02Point)
    (finiteValues FinalFold1Values) = finiteValues FinalFold2Values := by
  exact finite_fold (K := WideExact) (n := 8) (AspisR1.LiteralOpeningView.eK Final02Point) FinalFold1Values FinalFold2Values FinalFold2All
#print axioms FinalFold2Stage
end AspisRefine.PinnedArithmetic
