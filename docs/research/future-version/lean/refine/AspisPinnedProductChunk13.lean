import AspisPinnedProductChunk12
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode0975 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0974
theorem ProductNode0975Value : ProductNode0975 = (word 1887746321 1251572856 1356225688 2064046553 13838074 604273371 223785724 1937070963) := by
  unfold ProductNode0975
  rw [QuarterValue,ProductNode0974Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1108534343 711324130 1129935458 1813735271 55352296 269609837 895142896 1305832911 1887746321 1251572856 1356225688 2064046553 13838074 604273371 223785724 1937070963
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0975Value
def ProductNode0976 : WideExact := ProductNode0945 * ProductNode0756
theorem ProductNode0976Value : ProductNode0976 = (word 667701602 1476579154 1504646453 1903335608 0 0 0 0) := by
  unfold ProductNode0976
  rw [ProductNode0945Value,ProductNode0756Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0976Value
def ProductNode0977 : WideExact := ProductNode0946 * ProductNode0772
theorem ProductNode0977Value : ProductNode0977 = (word 844186931 544204266 1400879232 853112528 1746478407 1698798203 671708474 857516881) := by
  unfold ProductNode0977
  rw [ProductNode0946Value,ProductNode0772Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 155558531 1370486348 311486630 1001752934 0 0 0 0 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383 844186931 544204266 1400879232 853112528 1746478407 1698798203 671708474 857516881
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0977Value
def ProductNode0978 : WideExact := ProductNode0947 * ProductNode0771
theorem ProductNode0978Value : ProductNode0978 = (word 808136948 1067614540 1188454983 2085009167 742448862 2092065111 1121908908 2122991332) := by
  unfold ProductNode0978
  rw [ProductNode0947Value,ProductNode0771Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1073101466 1293108934 81220979 1818538013 0 0 0 0 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466 808136948 1067614540 1188454983 2085009167 742448862 2092065111 1121908908 2122991332
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0978Value
def ProductNode0979 : WideExact := ProductNode0948 * ProductNode0770
theorem ProductNode0979Value : ProductNode0979 = (word 1179962658 1617929434 154887640 1661393481 471015718 423383940 2024102881 1789185076) := by
  unfold ProductNode0979
  rw [ProductNode0948Value,ProductNode0770Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 251122049 154792858 250129585 1718824386 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 1179962658 1617929434 154887640 1661393481 471015718 423383940 2024102881 1789185076
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0979Value
def ProductNode0980 : WideExact := ProductNode0979 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0980Value : ProductNode0980 = (word 1179962658 1617929434 154887640 1661393481 471015718 423383940 2024102881 1789185076) := by
  unfold ProductNode0980
  rw [ProductNode0979Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0980Value
def ProductNode0981 : WideExact := ProductNode0978 + ProductNode0980
theorem ProductNode0981Value : ProductNode0981 = (word 1988099606 538060327 1343342623 1598919001 1213464580 367965404 998528142 1764692761) := by
  unfold ProductNode0981
  rw [ProductNode0978Value,ProductNode0980Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 808136948 1067614540 1188454983 2085009167 742448862 2092065111 1121908908 2122991332 1 0 0 0 0 0 0 0 1179962658 1617929434 154887640 1661393481 471015718 423383940 2024102881 1789185076 1988099606 538060327 1343342623 1598919001 1213464580 367965404 998528142 1764692761
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0981Value
def ProductNode0982 : WideExact := ProductNode0977 + ProductNode0981
theorem ProductNode0982Value : ProductNode0982 = (word 684802890 1082264593 596738208 304547882 812459340 2066763607 1670236616 474725995) := by
  unfold ProductNode0982
  rw [ProductNode0977Value,ProductNode0981Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 844186931 544204266 1400879232 853112528 1746478407 1698798203 671708474 857516881 1 0 0 0 0 0 0 0 1988099606 538060327 1343342623 1598919001 1213464580 367965404 998528142 1764692761 684802890 1082264593 596738208 304547882 812459340 2066763607 1670236616 474725995
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0982Value
def ProductNode0983 : WideExact := ProductNode0976 + ProductNode0982
theorem ProductNode0983Value : ProductNode0983 = (word 1352504492 411360100 2101384661 60399843 812459340 2066763607 1670236616 474725995) := by
  unfold ProductNode0983
  rw [ProductNode0976Value,ProductNode0982Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 667701602 1476579154 1504646453 1903335608 0 0 0 0 1 0 0 0 0 0 0 0 684802890 1082264593 596738208 304547882 812459340 2066763607 1670236616 474725995 1352504492 411360100 2101384661 60399843 812459340 2066763607 1670236616 474725995
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0983Value
def ProductNode0984 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0983
theorem ProductNode0984Value : ProductNode0984 = (word 338126123 102840025 1062217077 1625712696 203114835 2127303637 417559154 1729294234) := by
  unfold ProductNode0984
  rw [QuarterValue,ProductNode0983Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1352504492 411360100 2101384661 60399843 812459340 2066763607 1670236616 474725995 338126123 102840025 1062217077 1625712696 203114835 2127303637 417559154 1729294234
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0984Value
def ProductNode0985 : WideExact := ProductNode0975 * ProductNode0984
theorem ProductNode0985Value : ProductNode0985 = (word 99358648 1244782853 272659108 1721417105 869193810 584659953 564464683 496234798) := by
  unfold ProductNode0985
  rw [ProductNode0975Value,ProductNode0984Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1887746321 1251572856 1356225688 2064046553 13838074 604273371 223785724 1937070963 338126123 102840025 1062217077 1625712696 203114835 2127303637 417559154 1729294234 99358648 1244782853 272659108 1721417105 869193810 584659953 564464683 496234798
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0985Value
def ProductNode0986 : WideExact := ProductNode0887 * ProductNode0951
theorem ProductNode0986Value : ProductNode0986 = (word 1336708714 385236095 1327164672 693486693 0 0 0 0) := by
  unfold ProductNode0986
  rw [ProductNode0887Value,ProductNode0951Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1130136217 1408506513 373945108 693745312 0 0 0 0 252696023 914869862 1971739947 22407401 0 0 0 0 1336708714 385236095 1327164672 693486693 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0986Value
def ProductNode0987 : WideExact := ProductNode0889 * ProductNode0952
theorem ProductNode0987Value : ProductNode0987 = (word 1178095159 1771505047 553455036 2038523645 0 0 0 0) := by
  unfold ProductNode0987
  rw [ProductNode0889Value,ProductNode0952Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2128509317 1171790296 1215385065 890044841 0 0 0 0 1611092769 889223549 83592934 1889200099 0 0 0 0 1178095159 1771505047 553455036 2038523645 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0987Value
def ProductNode0988 : WideExact := ProductNode0891 * ProductNode0953
theorem ProductNode0988Value : ProductNode0988 = (word 209866215 1609689418 352929881 1434038319 0 0 0 0) := by
  unfold ProductNode0988
  rw [ProductNode0891Value,ProductNode0953Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1302136825 889292559 674103110 655592679 0 0 0 0 701766320 978506509 723323275 1273509219 0 0 0 0 209866215 1609689418 352929881 1434038319 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0988Value
def ProductNode0989 : WideExact := ProductNode0893 * ProductNode0954
theorem ProductNode0989Value : ProductNode0989 = (word 49111076 1938265477 1394394731 199513267 0 0 0 0) := by
  unfold ProductNode0989
  rw [ProductNode0893Value,ProductNode0954Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1881668583 825377926 2031534011 2055584462 0 0 0 0 1729412183 1512367374 1516311138 1109850575 0 0 0 0 49111076 1938265477 1394394731 199513267 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0989Value
def ProductNode0990 : WideExact := ProductNode0989 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0990Value : ProductNode0990 = (word 49111076 1938265477 1394394731 199513267 0 0 0 0) := by
  unfold ProductNode0990
  rw [ProductNode0989Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0990Value
def ProductNode0991 : WideExact := ProductNode0988 + ProductNode0990
theorem ProductNode0991Value : ProductNode0991 = (word 258977291 1400471248 1747324612 1633551586 0 0 0 0) := by
  unfold ProductNode0991
  rw [ProductNode0988Value,ProductNode0990Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 209866215 1609689418 352929881 1434038319 0 0 0 0 1 0 0 0 0 0 0 0 49111076 1938265477 1394394731 199513267 0 0 0 0 258977291 1400471248 1747324612 1633551586 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0991Value
def ProductNode0992 : WideExact := ProductNode0987 + ProductNode0991
theorem ProductNode0992Value : ProductNode0992 = (word 1437072450 1024492648 153296001 1524591584 0 0 0 0) := by
  unfold ProductNode0992
  rw [ProductNode0987Value,ProductNode0991Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1178095159 1771505047 553455036 2038523645 0 0 0 0 1 0 0 0 0 0 0 0 258977291 1400471248 1747324612 1633551586 0 0 0 0 1437072450 1024492648 153296001 1524591584 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0992Value
def ProductNode0993 : WideExact := ProductNode0986 + ProductNode0992
theorem ProductNode0993Value : ProductNode0993 = (word 626297517 1409728743 1480460673 70594630 0 0 0 0) := by
  unfold ProductNode0993
  rw [ProductNode0986Value,ProductNode0992Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1336708714 385236095 1327164672 693486693 0 0 0 0 1 0 0 0 0 0 0 0 1437072450 1024492648 153296001 1524591584 0 0 0 0 626297517 1409728743 1480460673 70594630 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0993Value
def ProductNode0994 : WideExact := ProductNode0985 * ProductNode0993
theorem ProductNode0994Value : ProductNode0994 = (word 1192937494 313475349 511523207 1285226793 470190963 584408544 1298274950 1800587129) := by
  unfold ProductNode0994
  rw [ProductNode0985Value,ProductNode0993Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 99358648 1244782853 272659108 1721417105 869193810 584659953 564464683 496234798 626297517 1409728743 1480460673 70594630 0 0 0 0 1192937494 313475349 511523207 1285226793 470190963 584408544 1298274950 1800587129
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0994Value
def ProductNode0995 : WideExact := ProductNode0904 * ProductNode0957
theorem ProductNode0995Value : ProductNode0995 = (word 613147921 996467323 232562928 79009334 0 0 0 0) := by
  unfold ProductNode0995
  rw [ProductNode0904Value,ProductNode0957Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 323836452 270823219 1310412563 2040462057 0 0 0 0 1441249173 1935069364 295789703 1100215671 0 0 0 0 613147921 996467323 232562928 79009334 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0995Value
def ProductNode0996 : WideExact := ProductNode0906 * ProductNode0958
theorem ProductNode0996Value : ProductNode0996 = (word 1246849044 579737478 1287929735 433641001 0 0 0 0) := by
  unfold ProductNode0996
  rw [ProductNode0906Value,ProductNode0958Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1060676639 1688242967 1779444320 777283277 0 0 0 0 1500028770 85800903 1847070348 519918797 0 0 0 0 1246849044 579737478 1287929735 433641001 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0996Value
def ProductNode0997 : WideExact := ProductNode0908 * ProductNode0959
theorem ProductNode0997Value : ProductNode0997 = (word 228617575 1161164241 762847017 843281170 0 0 0 0) := by
  unfold ProductNode0997
  rw [ProductNode0908Value,ProductNode0959Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 945913637 115163316 1368141160 2074888470 0 0 0 0 229721181 2044698169 1788906095 21831611 0 0 0 0 228617575 1161164241 762847017 843281170 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0997Value
def ProductNode0998 : WideExact := ProductNode0910 * ProductNode0960
theorem ProductNode0998Value : ProductNode0998 = (word 2134185038 1970991776 1502477752 1557982905 0 0 0 0) := by
  unfold ProductNode0998
  rw [ProductNode0910Value,ProductNode0960Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1964540567 73254145 1984452898 1549817137 0 0 0 0 1123968171 229398858 363201148 505517568 0 0 0 0 2134185038 1970991776 1502477752 1557982905 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode0998Value
def ProductNode0999 : WideExact := ProductNode0998 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0999Value : ProductNode0999 = (word 2134185038 1970991776 1502477752 1557982905 0 0 0 0) := by
  unfold ProductNode0999
  rw [ProductNode0998Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0999Value
def ProductNode1000 : WideExact := ProductNode0997 + ProductNode0999
theorem ProductNode1000Value : ProductNode1000 = (word 215318966 984672370 117841122 253780428 0 0 0 0) := by
  unfold ProductNode1000
  rw [ProductNode0997Value,ProductNode0999Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 228617575 1161164241 762847017 843281170 0 0 0 0 1 0 0 0 0 0 0 0 2134185038 1970991776 1502477752 1557982905 0 0 0 0 215318966 984672370 117841122 253780428 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1000Value
def ProductNode1001 : WideExact := ProductNode0996 + ProductNode1000
theorem ProductNode1001Value : ProductNode1001 = (word 1462168010 1564409848 1405770857 687421429 0 0 0 0) := by
  unfold ProductNode1001
  rw [ProductNode0996Value,ProductNode1000Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1246849044 579737478 1287929735 433641001 0 0 0 0 1 0 0 0 0 0 0 0 215318966 984672370 117841122 253780428 0 0 0 0 1462168010 1564409848 1405770857 687421429 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1001Value
def ProductNode1002 : WideExact := ProductNode0995 + ProductNode1001
theorem ProductNode1002Value : ProductNode1002 = (word 2075315931 413393524 1638333785 766430763 0 0 0 0) := by
  unfold ProductNode1002
  rw [ProductNode0995Value,ProductNode1001Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 613147921 996467323 232562928 79009334 0 0 0 0 1 0 0 0 0 0 0 0 1462168010 1564409848 1405770857 687421429 0 0 0 0 2075315931 413393524 1638333785 766430763 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1002Value
def ProductNode1003 : WideExact := ProductNode0994 * ProductNode1002
theorem ProductNode1003Value : ProductNode1003 = (word 186018828 847091639 2138263161 425860036 851710198 184466414 585420268 763687763) := by
  unfold ProductNode1003
  rw [ProductNode0994Value,ProductNode1002Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1192937494 313475349 511523207 1285226793 470190963 584408544 1298274950 1800587129 2075315931 413393524 1638333785 766430763 0 0 0 0 186018828 847091639 2138263161 425860036 851710198 184466414 585420268 763687763
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1003Value
def ProductNode1004 : WideExact := ProductNode0921 * ProductNode0963
theorem ProductNode1004Value : ProductNode1004 = (word 201149203 2020683981 329421449 28144623 0 0 0 0) := by
  unfold ProductNode1004
  rw [ProductNode0921Value,ProductNode0963Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 115680383 1429707412 93402289 1558065559 0 0 0 0 727198570 1989137715 23624016 378154911 0 0 0 0 201149203 2020683981 329421449 28144623 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1004Value
def ProductNode1005 : WideExact := ProductNode0923 * ProductNode0964
theorem ProductNode1005Value : ProductNode1005 = (word 1617095454 875030982 1096712779 1387508742 0 0 0 0) := by
  unfold ProductNode1005
  rw [ProductNode0923Value,ProductNode0964Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1391948925 1359646253 1332623366 2021251234 0 0 0 0 331967879 1297974192 790798930 2028031222 0 0 0 0 1617095454 875030982 1096712779 1387508742 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1005Value
def ProductNode1006 : WideExact := ProductNode0925 * ProductNode0965
theorem ProductNode1006Value : ProductNode1006 = (word 1133308605 34035121 1866766096 1844078678 0 0 0 0) := by
  unfold ProductNode1006
  rw [ProductNode0925Value,ProductNode0965Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 488134743 282955627 892637400 1526782280 0 0 0 0 1933340851 1536859087 850619158 781968708 0 0 0 0 1133308605 34035121 1866766096 1844078678 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1006Value
def ProductNode1007 : WideExact := ProductNode0927 * ProductNode0966
theorem ProductNode1007Value : ProductNode1007 = (word 766339154 1805189205 1014896610 1619068656 0 0 0 0) := by
  unfold ProductNode1007
  rw [ProductNode0927Value,ProductNode0966Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 151719597 1222658002 1976304239 1336351868 0 0 0 0 1302459995 1618479947 482441543 1106812453 0 0 0 0 766339154 1805189205 1014896610 1619068656 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1007Value
def ProductNode1008 : WideExact := ProductNode1007 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1008Value : ProductNode1008 = (word 766339154 1805189205 1014896610 1619068656 0 0 0 0) := by
  unfold ProductNode1008
  rw [ProductNode1007Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1008Value
def ProductNode1009 : WideExact := ProductNode1006 + ProductNode1008
theorem ProductNode1009Value : ProductNode1009 = (word 1899647759 1839224326 734179059 1315663687 0 0 0 0) := by
  unfold ProductNode1009
  rw [ProductNode1006Value,ProductNode1008Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1133308605 34035121 1866766096 1844078678 0 0 0 0 1 0 0 0 0 0 0 0 766339154 1805189205 1014896610 1619068656 0 0 0 0 1899647759 1839224326 734179059 1315663687 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1009Value
def ProductNode1010 : WideExact := ProductNode1005 + ProductNode1009
theorem ProductNode1010Value : ProductNode1010 = (word 1369259566 566771661 1830891838 555688782 0 0 0 0) := by
  unfold ProductNode1010
  rw [ProductNode1005Value,ProductNode1009Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1617095454 875030982 1096712779 1387508742 0 0 0 0 1 0 0 0 0 0 0 0 1899647759 1839224326 734179059 1315663687 0 0 0 0 1369259566 566771661 1830891838 555688782 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1010Value
def ProductNode1011 : WideExact := ProductNode1004 + ProductNode1010
theorem ProductNode1011Value : ProductNode1011 = (word 1570408769 439971995 12829640 583833405 0 0 0 0) := by
  unfold ProductNode1011
  rw [ProductNode1004Value,ProductNode1010Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 201149203 2020683981 329421449 28144623 0 0 0 0 1 0 0 0 0 0 0 0 1369259566 566771661 1830891838 555688782 0 0 0 0 1570408769 439971995 12829640 583833405 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1011Value
def ProductNode1012 : WideExact := ProductNode1003 * ProductNode1011
theorem ProductNode1012Value : ProductNode1012 = (word 438586985 2029705341 1592642961 662148042 1304583005 2115728508 1386004795 865409881) := by
  unfold ProductNode1012
  rw [ProductNode1003Value,ProductNode1011Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 186018828 847091639 2138263161 425860036 851710198 184466414 585420268 763687763 1570408769 439971995 12829640 583833405 0 0 0 0 438586985 2029705341 1592642961 662148042 1304583005 2115728508 1386004795 865409881
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1012Value
def ProductNode1013 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0861
theorem ProductNode1013Value : ProductNode1013 = (word 1480039701 1197037227 836297659 517975969 0 0 0 0) := by
  unfold ProductNode1013
  rw [ProductNode0861Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1480039701 1197037227 836297659 517975969 0 0 0 0 1 0 0 0 0 0 0 0 667443947 950446420 1311185988 1629507678 0 0 0 0 1 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1013Value
def ProductNode1014 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0862
theorem ProductNode1014Value : ProductNode1014 = (word 44443108 29757077 446762601 38768132 0 0 0 0) := by
  unfold ProductNode1014
  rw [ProductNode0862Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 44443108 29757077 446762601 38768132 0 0 0 0 1 0 0 0 0 0 0 0 2103040540 2117726570 1700721046 2108715515 0 0 0 0 1 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1014Value
def ProductNode1015 : WideExact := ProductNode1013 * ProductNode1014
theorem ProductNode1015Value : ProductNode1015 = (word 231800394 483108695 722358939 712997451 0 0 0 0) := by
  unfold ProductNode1015
  rw [ProductNode1013Value,ProductNode1014Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1480039701 1197037227 836297659 517975969 0 0 0 0 44443108 29757077 446762601 38768132 0 0 0 0 231800394 483108695 722358939 712997451 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1015Value
def ProductNode1016 : WideExact := ProductNode0861 * ProductNode1014
theorem ProductNode1016Value : ProductNode1016 = (word 1960126361 1694132029 1871887309 1473254328 0 0 0 0) := by
  unfold ProductNode1016
  rw [ProductNode0861Value,ProductNode1014Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 667443947 950446420 1311185988 1629507678 0 0 0 0 44443108 29757077 446762601 38768132 0 0 0 0 1960126361 1694132029 1871887309 1473254328 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1016Value
def ProductNode1017 : WideExact := ProductNode1013 * ProductNode0862
theorem ProductNode1017Value : ProductNode1017 = (word 1248239307 713928532 113938720 1952462165 0 0 0 0) := by
  unfold ProductNode1017
  rw [ProductNode1013Value,ProductNode0862Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1480039701 1197037227 836297659 517975969 0 0 0 0 2103040540 2117726570 1700721046 2108715515 0 0 0 0 1248239307 713928532 113938720 1952462165 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1017Value
def ProductNode1018 : WideExact := ProductNode0921 * ProductNode1015
theorem ProductNode1018Value : ProductNode1018 = (word 363140661 1059427854 1815252882 289002554 0 0 0 0) := by
  unfold ProductNode1018
  rw [ProductNode0921Value,ProductNode1015Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 115680383 1429707412 93402289 1558065559 0 0 0 0 231800394 483108695 722358939 712997451 0 0 0 0 363140661 1059427854 1815252882 289002554 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1018Value
def ProductNode1019 : WideExact := ProductNode0923 * ProductNode1016
theorem ProductNode1019Value : ProductNode1019 = (word 77723056 211037937 2114238930 192957927 0 0 0 0) := by
  unfold ProductNode1019
  rw [ProductNode0923Value,ProductNode1016Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1391948925 1359646253 1332623366 2021251234 0 0 0 0 1960126361 1694132029 1871887309 1473254328 0 0 0 0 77723056 211037937 2114238930 192957927 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1019Value
def ProductNode1020 : WideExact := ProductNode0925 * ProductNode1017
theorem ProductNode1020Value : ProductNode1020 = (word 1916398676 1002228915 1021768993 368796842 0 0 0 0) := by
  unfold ProductNode1020
  rw [ProductNode0925Value,ProductNode1017Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 488134743 282955627 892637400 1526782280 0 0 0 0 1248239307 713928532 113938720 1952462165 0 0 0 0 1916398676 1002228915 1021768993 368796842 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1020Value
def ProductNode1021 : WideExact := ProductNode0927 * ProductNode0863
theorem ProductNode1021Value : ProductNode1021 = (word 1878362693 1577992081 727837272 1736207050 0 0 0 0) := by
  unfold ProductNode1021
  rw [ProductNode0927Value,ProductNode0863Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 151719597 1222658002 1976304239 1336351868 0 0 0 0 854801233 1403798038 1586782326 156253350 0 0 0 0 1878362693 1577992081 727837272 1736207050 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1021Value
def ProductNode1022 : WideExact := ProductNode1021 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1022Value : ProductNode1022 = (word 1878362693 1577992081 727837272 1736207050 0 0 0 0) := by
  unfold ProductNode1022
  rw [ProductNode1021Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1022Value
def ProductNode1023 : WideExact := ProductNode1020 + ProductNode1022
theorem ProductNode1023Value : ProductNode1023 = (word 1647277722 432737349 1749606265 2105003892 0 0 0 0) := by
  unfold ProductNode1023
  rw [ProductNode1020Value,ProductNode1022Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1916398676 1002228915 1021768993 368796842 0 0 0 0 1 0 0 0 0 0 0 0 1878362693 1577992081 727837272 1736207050 0 0 0 0 1647277722 432737349 1749606265 2105003892 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1023Value
def ProductNode1024 : WideExact := ProductNode1019 + ProductNode1023
theorem ProductNode1024Value : ProductNode1024 = (word 1725000778 643775286 1716361548 150478172 0 0 0 0) := by
  unfold ProductNode1024
  rw [ProductNode1019Value,ProductNode1023Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 77723056 211037937 2114238930 192957927 0 0 0 0 1 0 0 0 0 0 0 0 1647277722 432737349 1749606265 2105003892 0 0 0 0 1725000778 643775286 1716361548 150478172 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1024Value
def ProductNode1025 : WideExact := ProductNode1018 + ProductNode1024
theorem ProductNode1025Value : ProductNode1025 = (word 2088141439 1703203140 1384130783 439480726 0 0 0 0) := by
  unfold ProductNode1025
  rw [ProductNode1018Value,ProductNode1024Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 363140661 1059427854 1815252882 289002554 0 0 0 0 1 0 0 0 0 0 0 0 1725000778 643775286 1716361548 150478172 0 0 0 0 2088141439 1703203140 1384130783 439480726 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1025Value
def ProductNode1026 : WideExact := ProductNode0919 * ProductNode1025
theorem ProductNode1026Value : ProductNode1026 = (word 886180234 2028517404 633782827 649256154 1006339471 2092925358 1196870922 1088736211) := by
  unfold ProductNode1026
  rw [ProductNode0919Value,ProductNode1025Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1295145611 1085916993 253917992 1298763971 1230451543 695061931 1382275163 1255309522 2088141439 1703203140 1384130783 439480726 0 0 0 0 886180234 2028517404 633782827 649256154 1006339471 2092925358 1196870922 1088736211
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1026Value
def ProductNode1027 : WideExact := ProductNode0761 * (TerminalChallenges ⟨23,by omega⟩)
theorem ProductNode1027Value : ProductNode1027 = (word 1130715570 622796980 155976749 1019479228 940243049 616327278 793261987 922347014) := by
  unfold ProductNode1027
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  rw [ProductNode0761Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965 1285111356 318736469 67293026 2127609548 0 0 0 0 1130715570 622796980 155976749 1019479228 940243049 616327278 793261987 922347014
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1027Value
def ProductNode1028 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1027
theorem ProductNode1028Value : ProductNode1028 = (word 1130715571 622796980 155976749 1019479228 940243049 616327278 793261987 922347014) := by
  unfold ProductNode1028
  rw [ProductNode1027Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1130715570 622796980 155976749 1019479228 940243049 616327278 793261987 922347014 1130715571 622796980 155976749 1019479228 940243049 616327278 793261987 922347014
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1028Value
def ProductNode1029 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 0
theorem ProductNode1029Value : ProductNode1029 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1029
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1029Value
def ProductNode1030 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 1
theorem ProductNode1030Value : ProductNode1030 = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) := by
  unfold ProductNode1030
  have hp := ProductNode1029Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1030Value
def ProductNode1031 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 2
theorem ProductNode1031Value : ProductNode1031 = (word 1963658495 1602045474 1683038164 1787194801 0 0 0 0) := by
  unfold ProductNode1031
  have hp := ProductNode1030Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 1 = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 1 = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1963658495 1602045474 1683038164 1787194801 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1031Value
def ProductNode1032 : WideExact := ProductNode0760 * ProductNode1031
theorem ProductNode1032Value : ProductNode1032 = (word 996919725 1567681289 183815332 2105203286 362357221 2124964283 885771379 1830262890) := by
  unfold ProductNode1032
  rw [ProductNode0760Value,ProductNode1031Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 1963658495 1602045474 1683038164 1787194801 0 0 0 0 996919725 1567681289 183815332 2105203286 362357221 2124964283 885771379 1830262890
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1032Value
def ProductNode1033 : WideExact := ProductNode1028 + ProductNode1032
theorem ProductNode1033Value : ProductNode1033 = (word 2127635296 42994622 339792081 977198867 1302600270 593807914 1679033366 605126257) := by
  unfold ProductNode1033
  rw [ProductNode1028Value,ProductNode1032Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1130715571 622796980 155976749 1019479228 940243049 616327278 793261987 922347014 1 0 0 0 0 0 0 0 996919725 1567681289 183815332 2105203286 362357221 2124964283 885771379 1830262890 2127635296 42994622 339792081 977198867 1302600270 593807914 1679033366 605126257
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1033Value
def ProductNode1034 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 3
theorem ProductNode1034Value : ProductNode1034 = (word 1961499659 419988392 2075654311 1644725175 0 0 0 0) := by
  unfold ProductNode1034
  have hp := ProductNode1031Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 2 = (word 1963658495 1602045474 1683038164 1787194801 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 2 = (word 1963658495 1602045474 1683038164 1787194801 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 2 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1963658495 1602045474 1683038164 1787194801 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1961499659 419988392 2075654311 1644725175 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1034Value
def ProductNode1035 : WideExact := (Opening0Point) * ProductNode1034
theorem ProductNode1035Value : ProductNode1035 = (word 644078628 2101256566 1270601705 1874768608 1678951113 526669321 225980148 146442108) := by
  unfold ProductNode1035
  rw [show (Opening0Point) = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) from rfl]
  rw [ProductNode1034Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 1961499659 419988392 2075654311 1644725175 0 0 0 0 644078628 2101256566 1270601705 1874768608 1678951113 526669321 225980148 146442108
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1035Value
def ProductNode1036 : WideExact := ProductNode1033 + ProductNode1035
theorem ProductNode1036Value : ProductNode1036 = (word 624230277 2144251188 1610393786 704483828 834067736 1120477235 1905013514 751568365) := by
  unfold ProductNode1036
  rw [ProductNode1033Value,ProductNode1035Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 2127635296 42994622 339792081 977198867 1302600270 593807914 1679033366 605126257 1 0 0 0 0 0 0 0 644078628 2101256566 1270601705 1874768608 1678951113 526669321 225980148 146442108 624230277 2144251188 1610393786 704483828 834067736 1120477235 1905013514 751568365
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1036Value
def ProductNode1037 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode1036
theorem ProductNode1037Value : ProductNode1037 = (word 692928481 536062797 1476340270 176120957 208516934 1890732044 1549995202 724763003) := by
  unfold ProductNode1037
  rw [QuarterValue,ProductNode1036Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 624230277 2144251188 1610393786 704483828 834067736 1120477235 1905013514 751568365 692928481 536062797 1476340270 176120957 208516934 1890732044 1549995202 724763003
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1037Value
def ProductNode1038 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0756
theorem ProductNode1038Value : ProductNode1038 = (word 536870912 0 0 0 0 0 0 0) := by
  unfold ProductNode1038
  rw [QuarterValue,ProductNode0756Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1038Value
def ProductNode1039 : WideExact := ProductNode1038 * ProductNode1029
theorem ProductNode1039Value : ProductNode1039 = (word 536870912 0 0 0 0 0 0 0) := by
  unfold ProductNode1039
  rw [ProductNode1038Value,ProductNode1029Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1039Value
def ProductNode1040 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0772
theorem ProductNode1040Value : ProductNode1040 = (word 1062639603 164416191 1705910656 873683626 2100282076 1749354947 404148373 1618883831) := by
  unfold ProductNode1040
  rw [QuarterValue,ProductNode0772Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383 1062639603 164416191 1705910656 873683626 2100282076 1749354947 404148373 1618883831
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1040Value
def ProductNode1041 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 4
theorem ProductNode1041Value : ProductNode1041 = (word 22125766 366885294 1154149303 1371959251 0 0 0 0) := by
  unfold ProductNode1041
  have hp := ProductNode1034Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 3 = (word 1961499659 419988392 2075654311 1644725175 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 3 = (word 1961499659 419988392 2075654311 1644725175 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 3 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1961499659 419988392 2075654311 1644725175 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 22125766 366885294 1154149303 1371959251 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1041Value
def ProductNode1042 : WideExact := ProductNode1040 * ProductNode1041
theorem ProductNode1042Value : ProductNode1042 = (word 1761315491 905420337 1081437743 2044829887 2102958278 397727109 322278598 2105852378) := by
  unfold ProductNode1042
  rw [ProductNode1040Value,ProductNode1041Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1062639603 164416191 1705910656 873683626 2100282076 1749354947 404148373 1618883831 22125766 366885294 1154149303 1371959251 0 0 0 0 1761315491 905420337 1081437743 2044829887 2102958278 397727109 322278598 2105852378
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1042Value
def ProductNode1043 : WideExact := ProductNode1039 + ProductNode1042
theorem ProductNode1043Value : ProductNode1043 = (word 150702756 905420337 1081437743 2044829887 2102958278 397727109 322278598 2105852378) := by
  unfold ProductNode1043
  rw [ProductNode1039Value,ProductNode1042Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 536870912 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1761315491 905420337 1081437743 2044829887 2102958278 397727109 322278598 2105852378 150702756 905420337 1081437743 2044829887 2102958278 397727109 322278598 2105852378
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1043Value
def ProductNode1044 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0771
theorem ProductNode1044Value : ProductNode1044 = (word 875627239 1873706419 467461342 73732486 1724121208 1628532301 1162122336 1316826440) := by
  unfold ProductNode1044
  rw [QuarterValue,ProductNode0771Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466 875627239 1873706419 467461342 73732486 1724121208 1628532301 1162122336 1316826440
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1044Value
def ProductNode1045 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 5
theorem ProductNode1045Value : ProductNode1045 = (word 565544635 426037136 675099802 1829631294 0 0 0 0) := by
  unfold ProductNode1045
  have hp := ProductNode1041Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 4 = (word 22125766 366885294 1154149303 1371959251 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 4 = (word 22125766 366885294 1154149303 1371959251 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 4 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 22125766 366885294 1154149303 1371959251 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 565544635 426037136 675099802 1829631294 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1045Value
def ProductNode1046 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 6
theorem ProductNode1046Value : ProductNode1046 = (word 9216627 920188822 700407686 569571935 0 0 0 0) := by
  unfold ProductNode1046
  have hp := ProductNode1045Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 5 = (word 565544635 426037136 675099802 1829631294 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 5 = (word 565544635 426037136 675099802 1829631294 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 5 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 565544635 426037136 675099802 1829631294 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 9216627 920188822 700407686 569571935 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1046Value
def ProductNode1047 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 7
theorem ProductNode1047Value : ProductNode1047 = (word 159556631 323883850 888264656 2036789969 0 0 0 0) := by
  unfold ProductNode1047
  have hp := ProductNode1046Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 6 = (word 9216627 920188822 700407686 569571935 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 6 = (word 9216627 920188822 700407686 569571935 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 6 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 9216627 920188822 700407686 569571935 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 159556631 323883850 888264656 2036789969 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1047Value
def ProductNode1048 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 8
theorem ProductNode1048Value : ProductNode1048 = (word 1905349737 464960696 519275660 304669079 0 0 0 0) := by
  unfold ProductNode1048
  have hp := ProductNode1047Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 7 = (word 159556631 323883850 888264656 2036789969 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 7 = (word 159556631 323883850 888264656 2036789969 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 7 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 159556631 323883850 888264656 2036789969 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1905349737 464960696 519275660 304669079 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1048Value
def ProductNode1049 : WideExact := ProductNode1044 * ProductNode1048
theorem ProductNode1049Value : ProductNode1049 = (word 1640499475 506265487 1365807358 2060516107 441624793 1046143231 2003177092 527514314) := by
  unfold ProductNode1049
  rw [ProductNode1044Value,ProductNode1048Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 875627239 1873706419 467461342 73732486 1724121208 1628532301 1162122336 1316826440 1905349737 464960696 519275660 304669079 0 0 0 0 1640499475 506265487 1365807358 2060516107 441624793 1046143231 2003177092 527514314
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1049Value
end AspisRefine.PinnedArithmetic
