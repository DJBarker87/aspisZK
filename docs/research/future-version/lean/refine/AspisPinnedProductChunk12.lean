import AspisPinnedProductChunk11
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode0900 : WideExact := ProductNode0885 * ProductNode0899
theorem ProductNode0900Value : ProductNode0900 = (word 1040065886 190098021 1713215177 1856414301 11314137 748689586 1028958471 879513399) := by
  unfold ProductNode0900
  rw [ProductNode0885Value,ProductNode0899Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1622056099 810400247 1525423415 710619249 1487010542 274475515 1499385515 2126277812 241779674 1899446947 486451605 813313188 0 0 0 0 1040065886 190098021 1713215177 1856414301 11314137 748689586 1028958471 879513399
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0900Value
def ProductNode0901 : WideExact := ProductNode0003 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode0901Value : ProductNode0901 = (word 1384513091 1959066186 942373236 670261687 0 0 0 0) := by
  unfold ProductNode0901
  rw [ProductNode0003Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0901Value
def ProductNode0902 : WideExact := ProductNode0002 * ProductNode0901
theorem ProductNode0902Value : ProductNode0902 = (word 323836452 270823219 1310412563 2040462057 0 0 0 0) := by
  unfold ProductNode0902
  rw [ProductNode0002Value,ProductNode0901Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1269750089 385986535 531070076 1967866880 0 0 0 0 1384513091 1959066186 942373236 670261687 0 0 0 0 323836452 270823219 1310412563 2040462057 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0902Value
def ProductNode0903 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode0901
theorem ProductNode0903Value : ProductNode0903 = (word 1060676639 1688242967 1779444320 777283277 0 0 0 0) := by
  unfold ProductNode0903
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode0901Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1384513091 1959066186 942373236 670261687 0 0 0 0 1060676639 1688242967 1779444320 777283277 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0903Value
def ProductNode0904 : WideExact := (LiteralOpeningView.eK Final03Point) * (word 1 0 0 0 0 0 0 0)
theorem ProductNode0904Value : ProductNode0904 = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) := by
  unfold ProductNode0904
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0904Value
def ProductNode0905 : WideExact := ProductNode0002 * ProductNode0904
theorem ProductNode0905Value : ProductNode0905 = (word 945913637 115163316 1368141160 2074888470 0 0 0 0) := by
  unfold ProductNode0905
  rw [ProductNode0002Value,ProductNode0904Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1269750089 385986535 531070076 1967866880 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 945913637 115163316 1368141160 2074888470 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0905Value
def ProductNode0906 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode0904
theorem ProductNode0906Value : ProductNode0906 = (word 1964540567 73254145 1984452898 1549817137 0 0 0 0) := by
  unfold ProductNode0906
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode0904Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1964540567 73254145 1984452898 1549817137 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0906Value
def ProductNode0907 : WideExact := ProductNode0902 * ProductNode0857
theorem ProductNode0907Value : ProductNode0907 = (word 1144919472 66065288 1888327735 2136598153 0 0 0 0) := by
  unfold ProductNode0907
  rw [ProductNode0902Value,ProductNode0857Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 323836452 270823219 1310412563 2040462057 0 0 0 0 2140081764 2082408603 1069177437 1332722466 0 0 0 0 1144919472 66065288 1888327735 2136598153 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0907Value
def ProductNode0908 : WideExact := ProductNode0903 * ProductNode0858
theorem ProductNode0908Value : ProductNode0908 = (word 114929258 1253980242 1761464740 1076405032 0 0 0 0) := by
  unfold ProductNode0908
  rw [ProductNode0903Value,ProductNode0858Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1060676639 1688242967 1779444320 777283277 0 0 0 0 869774175 1893822222 1011013184 834635280 0 0 0 0 114929258 1253980242 1761464740 1076405032 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0908Value
def ProductNode0909 : WideExact := ProductNode0905 * ProductNode0859
theorem ProductNode0909Value : ProductNode0909 = (word 711703670 198033550 1490035097 2029304683 0 0 0 0) := by
  unfold ProductNode0909
  rw [ProductNode0905Value,ProductNode0859Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 945913637 115163316 1368141160 2074888470 0 0 0 0 483915177 380274805 1141094059 1840197546 0 0 0 0 711703670 198033550 1490035097 2029304683 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0909Value
def ProductNode0910 : WideExact := ProductNode0906 * ProductNode0860
theorem ProductNode0910Value : ProductNode0910 = (word 775696984 1312721563 36984581 1328569323 0 0 0 0) := by
  unfold ProductNode0910
  rw [ProductNode0906Value,ProductNode0860Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1964540567 73254145 1984452898 1549817137 0 0 0 0 801196179 2085945311 1073682614 287412002 0 0 0 0 775696984 1312721563 36984581 1328569323 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0910Value
def ProductNode0911 : WideExact := ProductNode0910 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0911Value : ProductNode0911 = (word 775696984 1312721563 36984581 1328569323 0 0 0 0) := by
  unfold ProductNode0911
  rw [ProductNode0910Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0911Value
def ProductNode0912 : WideExact := ProductNode0909 + ProductNode0911
theorem ProductNode0912Value : ProductNode0912 = (word 1487400654 1510755113 1527019678 1210390359 0 0 0 0) := by
  unfold ProductNode0912
  rw [ProductNode0909Value,ProductNode0911Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 711703670 198033550 1490035097 2029304683 0 0 0 0 1 0 0 0 0 0 0 0 775696984 1312721563 36984581 1328569323 0 0 0 0 1487400654 1510755113 1527019678 1210390359 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0912Value
def ProductNode0913 : WideExact := ProductNode0908 + ProductNode0912
theorem ProductNode0913Value : ProductNode0913 = (word 1602329912 617251708 1141000771 139311744 0 0 0 0) := by
  unfold ProductNode0913
  rw [ProductNode0908Value,ProductNode0912Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 114929258 1253980242 1761464740 1076405032 0 0 0 0 1 0 0 0 0 0 0 0 1487400654 1510755113 1527019678 1210390359 0 0 0 0 1602329912 617251708 1141000771 139311744 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0913Value
def ProductNode0914 : WideExact := ProductNode0907 + ProductNode0913
theorem ProductNode0914Value : ProductNode0914 = (word 599765737 683316996 881844859 128426250 0 0 0 0) := by
  unfold ProductNode0914
  rw [ProductNode0907Value,ProductNode0913Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1144919472 66065288 1888327735 2136598153 0 0 0 0 1 0 0 0 0 0 0 0 1602329912 617251708 1141000771 139311744 0 0 0 0 599765737 683316996 881844859 128426250 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0914Value
def ProductNode0915 : WideExact := ProductNode0900 * ProductNode0914
theorem ProductNode0915Value : ProductNode0915 = (word 1295145611 1085916993 253917992 1298763971 1230451543 695061931 1382275163 1255309522) := by
  unfold ProductNode0915
  rw [ProductNode0900Value,ProductNode0914Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1040065886 190098021 1713215177 1856414301 11314137 748689586 1028958471 879513399 599765737 683316996 881844859 128426250 0 0 0 0 1295145611 1085916993 253917992 1298763971 1230451543 695061931 1382275163 1255309522
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0915Value
def ProductNode0916 : WideExact := ProductNode0007 * ProductNode0863
theorem ProductNode0916Value : ProductNode0916 = (word 473977698 2052790779 341638065 656133383 0 0 0 0) := by
  unfold ProductNode0916
  rw [ProductNode0007Value,ProductNode0863Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 115680383 1429707412 93402289 1558065559 0 0 0 0 854801233 1403798038 1586782326 156253350 0 0 0 0 473977698 2052790779 341638065 656133383 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0916Value
def ProductNode0917 : WideExact := ProductNode0038 * ProductNode0864
theorem ProductNode0917Value : ProductNode0917 = (word 1957660433 1139304089 765698106 1146129635 0 0 0 0) := by
  unfold ProductNode0917
  rw [ProductNode0038Value,ProductNode0864Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1391948925 1359646253 1332623366 2021251234 0 0 0 0 1248239307 713928532 113938720 1952462165 0 0 0 0 1957660433 1139304089 765698106 1146129635 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0917Value
def ProductNode0918 : WideExact := ProductNode0070 * ProductNode0865
theorem ProductNode0918Value : ProductNode0918 = (word 787342164 576664864 212074762 1290206170 0 0 0 0) := by
  unfold ProductNode0918
  rw [ProductNode0070Value,ProductNode0865Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 488134743 282955627 892637400 1526782280 0 0 0 0 1960126361 1694132029 1871887309 1473254328 0 0 0 0 787342164 576664864 212074762 1290206170 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0918Value
def ProductNode0919 : WideExact := ProductNode0101 * ProductNode0866
theorem ProductNode0919Value : ProductNode0919 = (word 1230161236 630813591 1312933071 1932932168 0 0 0 0) := by
  unfold ProductNode0919
  rw [ProductNode0101Value,ProductNode0866Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 151719597 1222658002 1976304239 1336351868 0 0 0 0 231800394 483108695 722358939 712997451 0 0 0 0 1230161236 630813591 1312933071 1932932168 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0919Value
def ProductNode0920 : WideExact := ProductNode0919 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0920Value : ProductNode0920 = (word 1230161236 630813591 1312933071 1932932168 0 0 0 0) := by
  unfold ProductNode0920
  rw [ProductNode0919Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0920Value
def ProductNode0921 : WideExact := ProductNode0918 + ProductNode0920
theorem ProductNode0921Value : ProductNode0921 = (word 2017503400 1207478455 1525007833 1075654691 0 0 0 0) := by
  unfold ProductNode0921
  rw [ProductNode0918Value,ProductNode0920Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 787342164 576664864 212074762 1290206170 0 0 0 0 1 0 0 0 0 0 0 0 1230161236 630813591 1312933071 1932932168 0 0 0 0 2017503400 1207478455 1525007833 1075654691 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0921Value
def ProductNode0922 : WideExact := ProductNode0917 + ProductNode0921
theorem ProductNode0922Value : ProductNode0922 = (word 1827680186 199298897 143222292 74300679 0 0 0 0) := by
  unfold ProductNode0922
  rw [ProductNode0917Value,ProductNode0921Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1957660433 1139304089 765698106 1146129635 0 0 0 0 1 0 0 0 0 0 0 0 2017503400 1207478455 1525007833 1075654691 0 0 0 0 1827680186 199298897 143222292 74300679 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0922Value
def ProductNode0923 : WideExact := ProductNode0916 + ProductNode0922
theorem ProductNode0923Value : ProductNode0923 = (word 154174237 104606029 484860357 730434062 0 0 0 0) := by
  unfold ProductNode0923
  rw [ProductNode0916Value,ProductNode0922Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 473977698 2052790779 341638065 656133383 0 0 0 0 1 0 0 0 0 0 0 0 1827680186 199298897 143222292 74300679 0 0 0 0 154174237 104606029 484860357 730434062 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0923Value
def ProductNode0924 : WideExact := ProductNode0915 * ProductNode0923
theorem ProductNode0924Value : ProductNode0924 = (word 1778248909 1276136968 1880744395 1477113866 1195540652 333424544 1090429075 384153675) := by
  unfold ProductNode0924
  rw [ProductNode0915Value,ProductNode0923Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1295145611 1085916993 253917992 1298763971 1230451543 695061931 1382275163 1255309522 154174237 104606029 484860357 730434062 0 0 0 0 1778248909 1276136968 1880744395 1477113866 1195540652 333424544 1090429075 384153675
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0924Value
def ProductNode0925 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0824
theorem ProductNode0925Value : ProductNode0925 = (word 617168126 2137824783 1621586391 1360297133 0 0 0 0) := by
  unfold ProductNode0925
  rw [ProductNode0824Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1530315522 9658864 525897256 787186514 0 0 0 0) (word 617168126 2137824783 1621586391 1360297133 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 617168126 2137824783 1621586391 1360297133 0 0 0 0 1 0 0 0 0 0 0 0 1530315522 9658864 525897256 787186514 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0925Value
def ProductNode0926 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0828
theorem ProductNode0926Value : ProductNode0926 = (word 963910251 1091933872 2109851958 87824290 0 0 0 0) := by
  unfold ProductNode0926
  rw [ProductNode0828Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1183573397 1055549775 37631689 2059659357 0 0 0 0) (word 963910251 1091933872 2109851958 87824290 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 963910251 1091933872 2109851958 87824290 0 0 0 0 1 0 0 0 0 0 0 0 1183573397 1055549775 37631689 2059659357 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0926Value
def ProductNode0927 : WideExact := ProductNode0925 * ProductNode0926
theorem ProductNode0927Value : ProductNode0927 = (word 1161346428 678715952 538677627 268210906 0 0 0 0) := by
  unfold ProductNode0927
  rw [ProductNode0925Value,ProductNode0926Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 617168126 2137824783 1621586391 1360297133 0 0 0 0 963910251 1091933872 2109851958 87824290 0 0 0 0 1161346428 678715952 538677627 268210906 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0927Value
def ProductNode0928 : WideExact := ProductNode0824 * ProductNode0926
theorem ProductNode0928Value : ProductNode0928 = (word 1950047470 413217920 1571174331 1967097031 0 0 0 0) := by
  unfold ProductNode0928
  rw [ProductNode0824Value,ProductNode0926Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1530315522 9658864 525897256 787186514 0 0 0 0 963910251 1091933872 2109851958 87824290 0 0 0 0 1950047470 413217920 1571174331 1967097031 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0928Value
def ProductNode0929 : WideExact := ProductNode0925 * ProductNode0828
theorem ProductNode0929Value : ProductNode0929 = (word 1603305345 1459108831 1082908764 1092086227 0 0 0 0) := by
  unfold ProductNode0929
  rw [ProductNode0925Value,ProductNode0828Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 617168126 2137824783 1621586391 1360297133 0 0 0 0 1183573397 1055549775 37631689 2059659357 0 0 0 0 1603305345 1459108831 1082908764 1092086227 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0929Value
def ProductNode0930 : WideExact := ProductNode0824 * ProductNode0828
theorem ProductNode0930Value : ProductNode0930 = (word 1727751699 1743924591 1102206572 967573130 0 0 0 0) := by
  unfold ProductNode0930
  rw [ProductNode0824Value,ProductNode0828Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1530315522 9658864 525897256 787186514 0 0 0 0 1183573397 1055549775 37631689 2059659357 0 0 0 0 1727751699 1743924591 1102206572 967573130 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0930Value
def ProductNode0931 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0832
theorem ProductNode0931Value : ProductNode0931 = (word 1740803068 622204441 1585867432 1574389974 0 0 0 0) := by
  unfold ProductNode0931
  rw [ProductNode0832Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 406680580 1525279206 561616215 573093673 0 0 0 0) (word 1740803068 622204441 1585867432 1574389974 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1740803068 622204441 1585867432 1574389974 0 0 0 0 1 0 0 0 0 0 0 0 406680580 1525279206 561616215 573093673 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0931Value
def ProductNode0932 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0836
theorem ProductNode0932Value : ProductNode0932 = (word 823260133 699581855 1816133083 757604895 0 0 0 0) := by
  unfold ProductNode0932
  rw [ProductNode0836Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1324223515 1447901792 331350564 1389878752 0 0 0 0) (word 823260133 699581855 1816133083 757604895 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 823260133 699581855 1816133083 757604895 0 0 0 0 1 0 0 0 0 0 0 0 1324223515 1447901792 331350564 1389878752 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0932Value
def ProductNode0933 : WideExact := ProductNode0931 * ProductNode0932
theorem ProductNode0933Value : ProductNode0933 = (word 667701602 1476579154 1504646453 1903335608 0 0 0 0) := by
  unfold ProductNode0933
  rw [ProductNode0931Value,ProductNode0932Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1740803068 622204441 1585867432 1574389974 0 0 0 0 823260133 699581855 1816133083 757604895 0 0 0 0 667701602 1476579154 1504646453 1903335608 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0933Value
def ProductNode0934 : WideExact := ProductNode0832 * ProductNode0932
theorem ProductNode0934Value : ProductNode0934 = (word 155558531 1370486348 311486630 1001752934 0 0 0 0) := by
  unfold ProductNode0934
  rw [ProductNode0832Value,ProductNode0932Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 406680580 1525279206 561616215 573093673 0 0 0 0 823260133 699581855 1816133083 757604895 0 0 0 0 155558531 1370486348 311486630 1001752934 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0934Value
def ProductNode0935 : WideExact := ProductNode0931 * ProductNode0836
theorem ProductNode0935Value : ProductNode0935 = (word 1073101466 1293108934 81220979 1818538013 0 0 0 0) := by
  unfold ProductNode0935
  rw [ProductNode0931Value,ProductNode0836Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1740803068 622204441 1585867432 1574389974 0 0 0 0 1324223515 1447901792 331350564 1389878752 0 0 0 0 1073101466 1293108934 81220979 1818538013 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0935Value
def ProductNode0936 : WideExact := ProductNode0832 * ProductNode0836
theorem ProductNode0936Value : ProductNode0936 = (word 251122049 154792858 250129585 1718824386 0 0 0 0) := by
  unfold ProductNode0936
  rw [ProductNode0832Value,ProductNode0836Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 406680580 1525279206 561616215 573093673 0 0 0 0 1324223515 1447901792 331350564 1389878752 0 0 0 0 251122049 154792858 250129585 1718824386 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0936Value
def ProductNode0937 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0816
theorem ProductNode0937Value : ProductNode0937 = (word 954462343 1893376371 547579575 1295916620 0 0 0 0) := by
  unfold ProductNode0937
  rw [ProductNode0816Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1193021305 254107276 1599904072 851567027 0 0 0 0) (word 954462343 1893376371 547579575 1295916620 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 954462343 1893376371 547579575 1295916620 0 0 0 0 1 0 0 0 0 0 0 0 1193021305 254107276 1599904072 851567027 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0937Value
def ProductNode0938 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0820
theorem ProductNode0938Value : ProductNode0938 = (word 1863788792 1804093411 2055332881 1911607500 0 0 0 0) := by
  unfold ProductNode0938
  rw [ProductNode0820Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 283694856 343390236 92150766 235876147 0 0 0 0) (word 1863788792 1804093411 2055332881 1911607500 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1863788792 1804093411 2055332881 1911607500 0 0 0 0 1 0 0 0 0 0 0 0 283694856 343390236 92150766 235876147 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0938Value
def ProductNode0939 : WideExact := ProductNode0937 * ProductNode0938
theorem ProductNode0939Value : ProductNode0939 = (word 252696023 914869862 1971739947 22407401 0 0 0 0) := by
  unfold ProductNode0939
  rw [ProductNode0937Value,ProductNode0938Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 954462343 1893376371 547579575 1295916620 0 0 0 0 1863788792 1804093411 2055332881 1911607500 0 0 0 0 252696023 914869862 1971739947 22407401 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0939Value
def ProductNode0940 : WideExact := ProductNode0816 * ProductNode0938
theorem ProductNode0940Value : ProductNode0940 = (word 1611092769 889223549 83592934 1889200099 0 0 0 0) := by
  unfold ProductNode0940
  rw [ProductNode0816Value,ProductNode0938Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1193021305 254107276 1599904072 851567027 0 0 0 0 1863788792 1804093411 2055332881 1911607500 0 0 0 0 1611092769 889223549 83592934 1889200099 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0940Value
def ProductNode0941 : WideExact := ProductNode0937 * ProductNode0820
theorem ProductNode0941Value : ProductNode0941 = (word 701766320 978506509 723323275 1273509219 0 0 0 0) := by
  unfold ProductNode0941
  rw [ProductNode0937Value,ProductNode0820Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 954462343 1893376371 547579575 1295916620 0 0 0 0 283694856 343390236 92150766 235876147 0 0 0 0 701766320 978506509 723323275 1273509219 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0941Value
def ProductNode0942 : WideExact := ProductNode0816 * ProductNode0820
theorem ProductNode0942Value : ProductNode0942 = (word 1729412183 1512367374 1516311138 1109850575 0 0 0 0) := by
  unfold ProductNode0942
  rw [ProductNode0816Value,ProductNode0820Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1193021305 254107276 1599904072 851567027 0 0 0 0 283694856 343390236 92150766 235876147 0 0 0 0 1729412183 1512367374 1516311138 1109850575 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0942Value
def ProductNode0943 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0800
theorem ProductNode0943Value : ProductNode0943 = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) := by
  unfold ProductNode0943
  rw [ProductNode0800Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 476513294 315199761 62787849 1025436365 0 0 0 0) (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1 0 0 0 0 0 0 0 476513294 315199761 62787849 1025436365 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0943Value
def ProductNode0944 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0804
theorem ProductNode0944Value : ProductNode0944 = (word 793794296 2020870267 2142860051 1620134468 0 0 0 0) := by
  unfold ProductNode0944
  rw [ProductNode0804Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1353689352 126613380 4623596 527349179 0 0 0 0) (word 793794296 2020870267 2142860051 1620134468 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 793794296 2020870267 2142860051 1620134468 0 0 0 0 1 0 0 0 0 0 0 0 1353689352 126613380 4623596 527349179 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0944Value
def ProductNode0945 : WideExact := ProductNode0943 * ProductNode0944
theorem ProductNode0945Value : ProductNode0945 = (word 1441249173 1935069364 295789703 1100215671 0 0 0 0) := by
  unfold ProductNode0945
  rw [ProductNode0943Value,ProductNode0944Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 793794296 2020870267 2142860051 1620134468 0 0 0 0 1441249173 1935069364 295789703 1100215671 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0945Value
def ProductNode0946 : WideExact := ProductNode0800 * ProductNode0944
theorem ProductNode0946Value : ProductNode0946 = (word 1500028770 85800903 1847070348 519918797 0 0 0 0) := by
  unfold ProductNode0946
  rw [ProductNode0800Value,ProductNode0944Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 476513294 315199761 62787849 1025436365 0 0 0 0 793794296 2020870267 2142860051 1620134468 0 0 0 0 1500028770 85800903 1847070348 519918797 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0946Value
def ProductNode0947 : WideExact := ProductNode0943 * ProductNode0804
theorem ProductNode0947Value : ProductNode0947 = (word 229721181 2044698169 1788906095 21831611 0 0 0 0) := by
  unfold ProductNode0947
  rw [ProductNode0943Value,ProductNode0804Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1353689352 126613380 4623596 527349179 0 0 0 0 229721181 2044698169 1788906095 21831611 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0947Value
def ProductNode0948 : WideExact := ProductNode0800 * ProductNode0804
theorem ProductNode0948Value : ProductNode0948 = (word 1123968171 229398858 363201148 505517568 0 0 0 0) := by
  unfold ProductNode0948
  rw [ProductNode0800Value,ProductNode0804Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 476513294 315199761 62787849 1025436365 0 0 0 0 1353689352 126613380 4623596 527349179 0 0 0 0 1123968171 229398858 363201148 505517568 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0948Value
def ProductNode0949 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0808
theorem ProductNode0949Value : ProductNode0949 = (word 513055774 1378513155 874243174 1160123619 0 0 0 0) := by
  unfold ProductNode0949
  rw [ProductNode0808Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1634427874 768970492 1273240473 987360028 0 0 0 0) (word 513055774 1378513155 874243174 1160123619 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 513055774 1378513155 874243174 1160123619 0 0 0 0 1 0 0 0 0 0 0 0 1634427874 768970492 1273240473 987360028 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0949Value
def ProductNode0950 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode0812
theorem ProductNode0950Value : ProductNode0950 = (word 1059166449 1139628260 814422946 258702486 0 0 0 0) := by
  unfold ProductNode0950
  rw [ProductNode0812Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1088317199 1007855387 1333060701 1888781161 0 0 0 0) (word 1059166449 1139628260 814422946 258702486 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1059166449 1139628260 814422946 258702486 0 0 0 0 1 0 0 0 0 0 0 0 1088317199 1007855387 1333060701 1888781161 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0950Value
def ProductNode0951 : WideExact := ProductNode0949 * ProductNode0950
theorem ProductNode0951Value : ProductNode0951 = (word 727198570 1989137715 23624016 378154911 0 0 0 0) := by
  unfold ProductNode0951
  rw [ProductNode0949Value,ProductNode0950Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 513055774 1378513155 874243174 1160123619 0 0 0 0 1059166449 1139628260 814422946 258702486 0 0 0 0 727198570 1989137715 23624016 378154911 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0951Value
def ProductNode0952 : WideExact := ProductNode0808 * ProductNode0950
theorem ProductNode0952Value : ProductNode0952 = (word 331967879 1297974192 790798930 2028031222 0 0 0 0) := by
  unfold ProductNode0952
  rw [ProductNode0808Value,ProductNode0950Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1634427874 768970492 1273240473 987360028 0 0 0 0 1059166449 1139628260 814422946 258702486 0 0 0 0 331967879 1297974192 790798930 2028031222 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0952Value
def ProductNode0953 : WideExact := ProductNode0949 * ProductNode0812
theorem ProductNode0953Value : ProductNode0953 = (word 1933340851 1536859087 850619158 781968708 0 0 0 0) := by
  unfold ProductNode0953
  rw [ProductNode0949Value,ProductNode0812Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 513055774 1378513155 874243174 1160123619 0 0 0 0 1088317199 1007855387 1333060701 1888781161 0 0 0 0 1933340851 1536859087 850619158 781968708 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0953Value
def ProductNode0954 : WideExact := ProductNode0808 * ProductNode0812
theorem ProductNode0954Value : ProductNode0954 = (word 1302459995 1618479947 482441543 1106812453 0 0 0 0) := by
  unfold ProductNode0954
  rw [ProductNode0808Value,ProductNode0812Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1634427874 768970492 1273240473 987360028 0 0 0 0 1088317199 1007855387 1333060701 1888781161 0 0 0 0 1302459995 1618479947 482441543 1106812453 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0954Value
def ProductNode0955 : WideExact := ProductNode0927 * ProductNode0757
theorem ProductNode0955Value : ProductNode0955 = (word 1161346428 678715952 538677627 268210906 0 0 0 0) := by
  unfold ProductNode0955
  rw [ProductNode0927Value,ProductNode0757Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0955Value
def ProductNode0956 : WideExact := ProductNode0928 * ProductNode0761
theorem ProductNode0956Value : ProductNode0956 = (word 9595696 605237337 786230615 1221316910 479882638 792958295 1223257393 620070225) := by
  unfold ProductNode0956
  rw [ProductNode0928Value,ProductNode0761Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1950047470 413217920 1571174331 1967097031 0 0 0 0 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965 9595696 605237337 786230615 1221316910 479882638 792958295 1223257393 620070225
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0956Value
def ProductNode0957 : WideExact := ProductNode0929 * ProductNode0760
theorem ProductNode0957Value : ProductNode0957 = (word 572679696 1373452932 812757188 260639457 1872995284 1435471317 1641715448 1940979336) := by
  unfold ProductNode0957
  rw [ProductNode0929Value,ProductNode0760Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1603305345 1459108831 1082908764 1092086227 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 572679696 1373452932 812757188 260639457 1872995284 1435471317 1641715448 1940979336
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0957Value
def ProductNode0958 : WideExact := ProductNode0930 * ProductNode0759
theorem ProductNode0958Value : ProductNode0958 = (word 1512396170 201401556 1139753675 63567998 1997441668 188663872 177653702 892266997) := by
  unfold ProductNode0958
  rw [ProductNode0930Value,ProductNode0759Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1727751699 1743924591 1102206572 967573130 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 1512396170 201401556 1139753675 63567998 1997441668 188663872 177653702 892266997
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0958Value
def ProductNode0959 : WideExact := ProductNode0958 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0959Value : ProductNode0959 = (word 1512396170 201401556 1139753675 63567998 1997441668 188663872 177653702 892266997) := by
  unfold ProductNode0959
  rw [ProductNode0958Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0959Value
def ProductNode0960 : WideExact := ProductNode0957 + ProductNode0959
theorem ProductNode0960Value : ProductNode0960 = (word 2085075866 1574854488 1952510863 324207455 1722953305 1624135189 1819369150 685762686) := by
  unfold ProductNode0960
  rw [ProductNode0957Value,ProductNode0959Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 572679696 1373452932 812757188 260639457 1872995284 1435471317 1641715448 1940979336 1 0 0 0 0 0 0 0 1512396170 201401556 1139753675 63567998 1997441668 188663872 177653702 892266997 2085075866 1574854488 1952510863 324207455 1722953305 1624135189 1819369150 685762686
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0960Value
def ProductNode0961 : WideExact := ProductNode0956 + ProductNode0960
theorem ProductNode0961Value : ProductNode0961 = (word 2094671562 32608178 591257831 1545524365 55352296 269609837 895142896 1305832911) := by
  unfold ProductNode0961
  rw [ProductNode0956Value,ProductNode0960Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 9595696 605237337 786230615 1221316910 479882638 792958295 1223257393 620070225 1 0 0 0 0 0 0 0 2085075866 1574854488 1952510863 324207455 1722953305 1624135189 1819369150 685762686 2094671562 32608178 591257831 1545524365 55352296 269609837 895142896 1305832911
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0961Value
def ProductNode0962 : WideExact := ProductNode0955 + ProductNode0961
theorem ProductNode0962Value : ProductNode0962 = (word 1108534343 711324130 1129935458 1813735271 55352296 269609837 895142896 1305832911) := by
  unfold ProductNode0962
  rw [ProductNode0955Value,ProductNode0961Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1161346428 678715952 538677627 268210906 0 0 0 0 1 0 0 0 0 0 0 0 2094671562 32608178 591257831 1545524365 55352296 269609837 895142896 1305832911 1108534343 711324130 1129935458 1813735271 55352296 269609837 895142896 1305832911
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0962Value
def ProductNode0963 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0962
theorem ProductNode0963Value : ProductNode0963 = (word 1887746321 1251572856 1356225688 2064046553 13838074 604273371 223785724 1937070963) := by
  unfold ProductNode0963
  rw [QuarterValue,ProductNode0962Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1108534343 711324130 1129935458 1813735271 55352296 269609837 895142896 1305832911 1887746321 1251572856 1356225688 2064046553 13838074 604273371 223785724 1937070963
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0963Value
def ProductNode0964 : WideExact := ProductNode0933 * ProductNode0756
theorem ProductNode0964Value : ProductNode0964 = (word 667701602 1476579154 1504646453 1903335608 0 0 0 0) := by
  unfold ProductNode0964
  rw [ProductNode0933Value,ProductNode0756Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0964Value
def ProductNode0965 : WideExact := ProductNode0934 * ProductNode0772
theorem ProductNode0965Value : ProductNode0965 = (word 844186931 544204266 1400879232 853112528 1746478407 1698798203 671708474 857516881) := by
  unfold ProductNode0965
  rw [ProductNode0934Value,ProductNode0772Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 155558531 1370486348 311486630 1001752934 0 0 0 0 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383 844186931 544204266 1400879232 853112528 1746478407 1698798203 671708474 857516881
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0965Value
def ProductNode0966 : WideExact := ProductNode0935 * ProductNode0771
theorem ProductNode0966Value : ProductNode0966 = (word 808136948 1067614540 1188454983 2085009167 742448862 2092065111 1121908908 2122991332) := by
  unfold ProductNode0966
  rw [ProductNode0935Value,ProductNode0771Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1073101466 1293108934 81220979 1818538013 0 0 0 0 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466 808136948 1067614540 1188454983 2085009167 742448862 2092065111 1121908908 2122991332
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0966Value
def ProductNode0967 : WideExact := ProductNode0936 * ProductNode0770
theorem ProductNode0967Value : ProductNode0967 = (word 1179962658 1617929434 154887640 1661393481 471015718 423383940 2024102881 1789185076) := by
  unfold ProductNode0967
  rw [ProductNode0936Value,ProductNode0770Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 251122049 154792858 250129585 1718824386 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 1179962658 1617929434 154887640 1661393481 471015718 423383940 2024102881 1789185076
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0967Value
def ProductNode0968 : WideExact := ProductNode0967 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0968Value : ProductNode0968 = (word 1179962658 1617929434 154887640 1661393481 471015718 423383940 2024102881 1789185076) := by
  unfold ProductNode0968
  rw [ProductNode0967Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0968Value
def ProductNode0969 : WideExact := ProductNode0966 + ProductNode0968
theorem ProductNode0969Value : ProductNode0969 = (word 1988099606 538060327 1343342623 1598919001 1213464580 367965404 998528142 1764692761) := by
  unfold ProductNode0969
  rw [ProductNode0966Value,ProductNode0968Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 808136948 1067614540 1188454983 2085009167 742448862 2092065111 1121908908 2122991332 1 0 0 0 0 0 0 0 1179962658 1617929434 154887640 1661393481 471015718 423383940 2024102881 1789185076 1988099606 538060327 1343342623 1598919001 1213464580 367965404 998528142 1764692761
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0969Value
def ProductNode0970 : WideExact := ProductNode0965 + ProductNode0969
theorem ProductNode0970Value : ProductNode0970 = (word 684802890 1082264593 596738208 304547882 812459340 2066763607 1670236616 474725995) := by
  unfold ProductNode0970
  rw [ProductNode0965Value,ProductNode0969Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 844186931 544204266 1400879232 853112528 1746478407 1698798203 671708474 857516881 1 0 0 0 0 0 0 0 1988099606 538060327 1343342623 1598919001 1213464580 367965404 998528142 1764692761 684802890 1082264593 596738208 304547882 812459340 2066763607 1670236616 474725995
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0970Value
def ProductNode0971 : WideExact := ProductNode0964 + ProductNode0970
theorem ProductNode0971Value : ProductNode0971 = (word 1352504492 411360100 2101384661 60399843 812459340 2066763607 1670236616 474725995) := by
  unfold ProductNode0971
  rw [ProductNode0964Value,ProductNode0970Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 667701602 1476579154 1504646453 1903335608 0 0 0 0 1 0 0 0 0 0 0 0 684802890 1082264593 596738208 304547882 812459340 2066763607 1670236616 474725995 1352504492 411360100 2101384661 60399843 812459340 2066763607 1670236616 474725995
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0971Value
def ProductNode0972 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0971
theorem ProductNode0972Value : ProductNode0972 = (word 338126123 102840025 1062217077 1625712696 203114835 2127303637 417559154 1729294234) := by
  unfold ProductNode0972
  rw [QuarterValue,ProductNode0971Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1352504492 411360100 2101384661 60399843 812459340 2066763607 1670236616 474725995 338126123 102840025 1062217077 1625712696 203114835 2127303637 417559154 1729294234
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0972Value
def ProductNode0973 : WideExact := ProductNode0963 * ProductNode0972
theorem ProductNode0973Value : ProductNode0973 = (word 99358648 1244782853 272659108 1721417105 869193810 584659953 564464683 496234798) := by
  unfold ProductNode0973
  rw [ProductNode0963Value,ProductNode0972Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1887746321 1251572856 1356225688 2064046553 13838074 604273371 223785724 1937070963 338126123 102840025 1062217077 1625712696 203114835 2127303637 417559154 1729294234 99358648 1244782853 272659108 1721417105 869193810 584659953 564464683 496234798
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0973Value
def ProductNode0974 : WideExact := ProductNode0887 * ProductNode0939
theorem ProductNode0974Value : ProductNode0974 = (word 1336708714 385236095 1327164672 693486693 0 0 0 0) := by
  unfold ProductNode0974
  rw [ProductNode0887Value,ProductNode0939Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1130136217 1408506513 373945108 693745312 0 0 0 0 252696023 914869862 1971739947 22407401 0 0 0 0 1336708714 385236095 1327164672 693486693 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0974Value
end AspisRefine.PinnedArithmetic
