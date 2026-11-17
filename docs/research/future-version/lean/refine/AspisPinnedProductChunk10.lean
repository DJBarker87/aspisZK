import AspisPinnedProductChunk09
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode0750 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0749
theorem ProductNode0750Value : ProductNode0750 = (word 1937860306 412123018 260176314 1891335697 0 0 0 0) := by
  unfold ProductNode0750
  rw [ProductNode0749Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0750Value
def ProductNode0751 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0750
theorem ProductNode0751Value : ProductNode0751 = (word 1937860306 412123018 260176314 1891335697 0 0 0 0) := by
  unfold ProductNode0751
  rw [ProductNode0750Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0751Value
def ProductNode0752 : WideExact := ProductNode0248 + ProductNode0751
theorem ProductNode0752Value : ProductNode0752 = (word 581900738 1444061960 1631408028 480686809 0 0 0 0) := by
  unfold ProductNode0752
  rw [ProductNode0248Value,ProductNode0751Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 791524079 1031938942 1371231714 736834759 0 0 0 0 1 0 0 0 0 0 0 0 1937860306 412123018 260176314 1891335697 0 0 0 0 581900738 1444061960 1631408028 480686809 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0752Value
def ProductNode0753 : WideExact := ProductNode0197 + ProductNode0752
theorem ProductNode0753Value : ProductNode0753 = (word 1622912625 1221397004 851181166 985653827 0 0 0 0) := by
  unfold ProductNode0753
  rw [ProductNode0197Value,ProductNode0752Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1041011887 1924818691 1367256785 504967018 0 0 0 0 1 0 0 0 0 0 0 0 581900738 1444061960 1631408028 480686809 0 0 0 0 1622912625 1221397004 851181166 985653827 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0753Value
def ProductNode0754 : WideExact := ProductNode0195 + ProductNode0753
theorem ProductNode0754Value : ProductNode0754 = (word 2019540741 1989589431 643222374 1193098880 0 0 0 0) := by
  unfold ProductNode0754
  rw [ProductNode0195Value,ProductNode0753Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 396628116 768192427 1939524855 207445053 0 0 0 0 1 0 0 0 0 0 0 0 1622912625 1221397004 851181166 985653827 0 0 0 0 2019540741 1989589431 643222374 1193098880 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0754Value
def ProductNode0755 : WideExact := ((AspisR1.RoundPairing.quarter)) * ((AspisR1.RoundPairing.quarter))
theorem ProductNode0755Value : ProductNode0755 = (word 134217728 0 0 0 0 0 0 0) := by
  unfold ProductNode0755
  rw [QuarterValue]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 134217728 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0755Value
def ProductNode0756 : WideExact := (Opening1Point) ^ 0
theorem ProductNode0756Value : ProductNode0756 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode0756
  rw [show (Opening1Point) = (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode0756Value
def ProductNode0757 : WideExact := (Opening0Point) ^ 0
theorem ProductNode0757Value : ProductNode0757 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode0757
  rw [show (Opening0Point) = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode0757Value
def ProductNode0758 : WideExact := ProductNode0757 * ProductNode0695
theorem ProductNode0758Value : ProductNode0758 = (word 1012728425 1889488287 1497284649 1306637197 0 0 0 0) := by
  unfold ProductNode0758
  rw [ProductNode0757Value,ProductNode0695Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_left _
#print axioms ProductNode0758Value
def ProductNode0759 : WideExact := (Opening0Point) ^ 1
theorem ProductNode0759Value : ProductNode0759 = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) := by
  unfold ProductNode0759
  have hp := ProductNode0757Value
  change (Opening0Point) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [show (Opening0Point) = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) from rfl]
  exact product_power (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) (word 1 0 0 0 0 0 0 0) (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode0759Value
def ProductNode0760 : WideExact := (Opening0Point) ^ 2
theorem ProductNode0760Value : ProductNode0760 = (word 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519) := by
  unfold ProductNode0760
  have hp := ProductNode0759Value
  change (Opening0Point) ^ 1 = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) at hp
  change (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) ^ 1 = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) at hp
  rw [show (Opening0Point) = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) from rfl]
  exact product_power (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) (word 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode0760Value
def ProductNode0761 : WideExact := (Opening0Point) ^ 3
theorem ProductNode0761Value : ProductNode0761 = (word 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965) := by
  unfold ProductNode0761
  have hp := ProductNode0760Value
  change (Opening0Point) ^ 2 = (word 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519) at hp
  change (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) ^ 2 = (word 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519) at hp
  rw [show (Opening0Point) = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) from rfl]
  exact product_power (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) (word 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519) (word 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965) 2 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode0761Value
def ProductNode0762 : WideExact := ProductNode0761 * ProductNode0697
theorem ProductNode0762Value : ProductNode0762 = (word 697738345 2133292161 234426589 1360167198 1379269255 382237720 1643237861 1979980722) := by
  unfold ProductNode0762
  rw [ProductNode0761Value,ProductNode0697Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965 1722572069 1343960816 337986656 594225126 0 0 0 0 697738345 2133292161 234426589 1360167198 1379269255 382237720 1643237861 1979980722
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0762Value
def ProductNode0763 : WideExact := ProductNode0760 * ProductNode0697
theorem ProductNode0763Value : ProductNode0763 = (word 1782523314 963727113 48597594 1330033712 2116888397 733152242 971587252 1440014181) := by
  unfold ProductNode0763
  rw [ProductNode0760Value,ProductNode0697Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 1722572069 1343960816 337986656 594225126 0 0 0 0 1782523314 963727113 48597594 1330033712 2116888397 733152242 971587252 1440014181
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0763Value
def ProductNode0764 : WideExact := ProductNode0759 * ProductNode0697
theorem ProductNode0764Value : ProductNode0764 = (word 154005325 1805942501 1568329791 299696848 42956418 483544773 1937309505 1992769991) := by
  unfold ProductNode0764
  rw [ProductNode0759Value,ProductNode0697Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 1722572069 1343960816 337986656 594225126 0 0 0 0 154005325 1805942501 1568329791 299696848 42956418 483544773 1937309505 1992769991
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0764Value
def ProductNode0765 : WideExact := ProductNode0764 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0765Value : ProductNode0765 = (word 154005325 1805942501 1568329791 299696848 42956418 483544773 1937309505 1992769991) := by
  unfold ProductNode0765
  rw [ProductNode0764Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0765Value
def ProductNode0766 : WideExact := ProductNode0763 + ProductNode0765
theorem ProductNode0766Value : ProductNode0766 = (word 1936528639 622185967 1616927385 1629730560 12361168 1216697015 761413110 1285300525) := by
  unfold ProductNode0766
  rw [ProductNode0763Value,ProductNode0765Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1782523314 963727113 48597594 1330033712 2116888397 733152242 971587252 1440014181 1 0 0 0 0 0 0 0 154005325 1805942501 1568329791 299696848 42956418 483544773 1937309505 1992769991 1936528639 622185967 1616927385 1629730560 12361168 1216697015 761413110 1285300525
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0766Value
def ProductNode0767 : WideExact := ProductNode0762 + ProductNode0766
theorem ProductNode0767Value : ProductNode0767 = (word 486783337 607994481 1851353974 842414111 1391630423 1598934735 257167324 1117797600) := by
  unfold ProductNode0767
  rw [ProductNode0762Value,ProductNode0766Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 697738345 2133292161 234426589 1360167198 1379269255 382237720 1643237861 1979980722 1 0 0 0 0 0 0 0 1936528639 622185967 1616927385 1629730560 12361168 1216697015 761413110 1285300525 486783337 607994481 1851353974 842414111 1391630423 1598934735 257167324 1117797600
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0767Value
def ProductNode0768 : WideExact := ProductNode0758 + ProductNode0767
theorem ProductNode0768Value : ProductNode0768 = (word 1499511762 349999121 1201154976 1567661 1391630423 1598934735 257167324 1117797600) := by
  unfold ProductNode0768
  rw [ProductNode0758Value,ProductNode0767Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1012728425 1889488287 1497284649 1306637197 0 0 0 0 1 0 0 0 0 0 0 0 486783337 607994481 1851353974 842414111 1391630423 1598934735 257167324 1117797600 1499511762 349999121 1201154976 1567661 1391630423 1598934735 257167324 1117797600
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0768Value
def ProductNode0769 : WideExact := ProductNode0756 * ProductNode0768
theorem ProductNode0769Value : ProductNode0769 = (word 1499511762 349999121 1201154976 1567661 1391630423 1598934735 257167324 1117797600) := by
  unfold ProductNode0769
  rw [ProductNode0756Value,ProductNode0768Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_left _
#print axioms ProductNode0769Value
def ProductNode0770 : WideExact := (Opening1Point) ^ 1
theorem ProductNode0770Value : ProductNode0770 = (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) := by
  unfold ProductNode0770
  have hp := ProductNode0756Value
  change (Opening1Point) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [show (Opening1Point) = (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) from rfl]
  exact product_power (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) (word 1 0 0 0 0 0 0 0) (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode0770Value
def ProductNode0771 : WideExact := (Opening1Point) ^ 2
theorem ProductNode0771Value : ProductNode0771 = (word 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466) := by
  unfold ProductNode0771
  have hp := ProductNode0770Value
  change (Opening1Point) ^ 1 = (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) at hp
  change (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) ^ 1 = (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) at hp
  rw [show (Opening1Point) = (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) from rfl]
  exact product_power (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) (word 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode0771Value
def ProductNode0772 : WideExact := (Opening1Point) ^ 3
theorem ProductNode0772Value : ProductNode0772 = (word 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383) := by
  unfold ProductNode0772
  have hp := ProductNode0771Value
  change (Opening1Point) ^ 2 = (word 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466) at hp
  change (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) ^ 2 = (word 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466) at hp
  rw [show (Opening1Point) = (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) from rfl]
  exact product_power (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) (word 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466) (word 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383) 2 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode0772Value
def ProductNode0773 : WideExact := ProductNode0757 * ProductNode0697
theorem ProductNode0773Value : ProductNode0773 = (word 1722572069 1343960816 337986656 594225126 0 0 0 0) := by
  unfold ProductNode0773
  rw [ProductNode0757Value,ProductNode0697Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_left _
#print axioms ProductNode0773Value
def ProductNode0774 : WideExact := ProductNode0760 * ProductNode0708
theorem ProductNode0774Value : ProductNode0774 = (word 1012328978 1002913740 48935155 309391916 1950651169 1483874640 450339340 1939971861) := by
  unfold ProductNode0774
  rw [ProductNode0760Value,ProductNode0708Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 906887106 1366048491 1700968143 2100299625 0 0 0 0 1012328978 1002913740 48935155 309391916 1950651169 1483874640 450339340 1939971861
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0774Value
def ProductNode0775 : WideExact := ProductNode0759 * ProductNode0711
theorem ProductNode0775Value : ProductNode0775 = (word 1016486506 699195614 822750025 1711074198 592511620 129770760 1375754807 1950177204) := by
  unfold ProductNode0775
  rw [ProductNode0759Value,ProductNode0711Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 366612501 228416111 1709218370 1331059885 0 0 0 0 1016486506 699195614 822750025 1711074198 592511620 129770760 1375754807 1950177204
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0775Value
def ProductNode0776 : WideExact := ProductNode0775 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0776Value : ProductNode0776 = (word 1016486506 699195614 822750025 1711074198 592511620 129770760 1375754807 1950177204) := by
  unfold ProductNode0776
  rw [ProductNode0775Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0776Value
def ProductNode0777 : WideExact := ProductNode0774 + ProductNode0776
theorem ProductNode0777Value : ProductNode0777 = (word 2028815484 1702109354 871685180 2020466114 395679142 1613645400 1826094147 1742665418) := by
  unfold ProductNode0777
  rw [ProductNode0774Value,ProductNode0776Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1012328978 1002913740 48935155 309391916 1950651169 1483874640 450339340 1939971861 1 0 0 0 0 0 0 0 1016486506 699195614 822750025 1711074198 592511620 129770760 1375754807 1950177204 2028815484 1702109354 871685180 2020466114 395679142 1613645400 1826094147 1742665418
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0777Value
def ProductNode0778 : WideExact := ProductNode0762 + ProductNode0777
theorem ProductNode0778Value : ProductNode0778 = (word 579070182 1687917868 1106111769 1233149665 1774948397 1995883120 1321848361 1575162493) := by
  unfold ProductNode0778
  rw [ProductNode0762Value,ProductNode0777Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 697738345 2133292161 234426589 1360167198 1379269255 382237720 1643237861 1979980722 1 0 0 0 0 0 0 0 2028815484 1702109354 871685180 2020466114 395679142 1613645400 1826094147 1742665418 579070182 1687917868 1106111769 1233149665 1774948397 1995883120 1321848361 1575162493
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0778Value
def ProductNode0779 : WideExact := ProductNode0773 + ProductNode0778
theorem ProductNode0779Value : ProductNode0779 = (word 154158604 884395037 1444098425 1827374791 1774948397 1995883120 1321848361 1575162493) := by
  unfold ProductNode0779
  rw [ProductNode0773Value,ProductNode0778Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1722572069 1343960816 337986656 594225126 0 0 0 0 1 0 0 0 0 0 0 0 579070182 1687917868 1106111769 1233149665 1774948397 1995883120 1321848361 1575162493 154158604 884395037 1444098425 1827374791 1774948397 1995883120 1321848361 1575162493
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0779Value
def ProductNode0780 : WideExact := ProductNode0772 * ProductNode0779
theorem ProductNode0780Value : ProductNode0780 = (word 1954387682 1426616074 479097637 954716746 1751127896 2051253064 334289244 613150723) := by
  unfold ProductNode0780
  rw [ProductNode0772Value,ProductNode0779Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383 154158604 884395037 1444098425 1827374791 1774948397 1995883120 1321848361 1575162493 1954387682 1426616074 479097637 954716746 1751127896 2051253064 334289244 613150723
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0780Value
def ProductNode0781 : WideExact := ProductNode0757 * ProductNode0723
theorem ProductNode0781Value : ProductNode0781 = (word 1027262096 395094163 2112976340 1905711811 0 0 0 0) := by
  unfold ProductNode0781
  rw [ProductNode0757Value,ProductNode0723Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_left _
#print axioms ProductNode0781Value
def ProductNode0782 : WideExact := ProductNode0781 + ProductNode0767
theorem ProductNode0782Value : ProductNode0782 = (word 1514045433 1003088644 1816846667 600642275 1391630423 1598934735 257167324 1117797600) := by
  unfold ProductNode0782
  rw [ProductNode0781Value,ProductNode0767Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1027262096 395094163 2112976340 1905711811 0 0 0 0 1 0 0 0 0 0 0 0 486783337 607994481 1851353974 842414111 1391630423 1598934735 257167324 1117797600 1514045433 1003088644 1816846667 600642275 1391630423 1598934735 257167324 1117797600
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0782Value
def ProductNode0783 : WideExact := ProductNode0771 * ProductNode0782
theorem ProductNode0783Value : ProductNode0783 = (word 1998192670 2041267927 535184367 1386873031 32002372 2125140878 120015852 751768437) := by
  unfold ProductNode0783
  rw [ProductNode0771Value,ProductNode0782Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466 1514045433 1003088644 1816846667 600642275 1391630423 1598934735 257167324 1117797600 1998192670 2041267927 535184367 1386873031 32002372 2125140878 120015852 751768437
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0783Value
def ProductNode0784 : WideExact := ProductNode0761 * ProductNode0733
theorem ProductNode0784Value : ProductNode0784 = (word 781551059 1193943621 581917012 405992943 1611088452 2096482415 1858544807 288057416) := by
  unfold ProductNode0784
  rw [ProductNode0761Value,ProductNode0733Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965 1135648103 927141497 1056409110 2051854470 0 0 0 0 781551059 1193943621 581917012 405992943 1611088452 2096482415 1858544807 288057416
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0784Value
def ProductNode0785 : WideExact := ProductNode0760 * ProductNode0743
theorem ProductNode0785Value : ProductNode0785 = (word 224235369 1228848204 1130775845 595003863 223969739 358936854 932825999 94274481) := by
  unfold ProductNode0785
  rw [ProductNode0760Value,ProductNode0743Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 317514635 1958676310 795630403 468778300 0 0 0 0 224235369 1228848204 1130775845 595003863 223969739 358936854 932825999 94274481
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0785Value
def ProductNode0786 : WideExact := ProductNode0759 * ProductNode0754
theorem ProductNode0786Value : ProductNode0786 = (word 1911132488 1048099804 896330894 157013847 2114580748 1361609875 285911816 101609723) := by
  unfold ProductNode0786
  rw [ProductNode0759Value,ProductNode0754Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 2019540741 1989589431 643222374 1193098880 0 0 0 0 1911132488 1048099804 896330894 157013847 2114580748 1361609875 285911816 101609723
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0786Value
def ProductNode0787 : WideExact := ProductNode0786 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0787Value : ProductNode0787 = (word 1911132488 1048099804 896330894 157013847 2114580748 1361609875 285911816 101609723) := by
  unfold ProductNode0787
  rw [ProductNode0786Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0787Value
def ProductNode0788 : WideExact := ProductNode0785 + ProductNode0787
theorem ProductNode0788Value : ProductNode0788 = (word 2135367857 129464361 2027106739 752017710 191066840 1720546729 1218737815 195884204) := by
  unfold ProductNode0788
  rw [ProductNode0785Value,ProductNode0787Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 224235369 1228848204 1130775845 595003863 223969739 358936854 932825999 94274481 1 0 0 0 0 0 0 0 1911132488 1048099804 896330894 157013847 2114580748 1361609875 285911816 101609723 2135367857 129464361 2027106739 752017710 191066840 1720546729 1218737815 195884204
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0788Value
def ProductNode0789 : WideExact := ProductNode0784 + ProductNode0788
theorem ProductNode0789Value : ProductNode0789 = (word 769435269 1323407982 461540104 1158010653 1802155292 1669545497 929798975 483941620) := by
  unfold ProductNode0789
  rw [ProductNode0784Value,ProductNode0788Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 781551059 1193943621 581917012 405992943 1611088452 2096482415 1858544807 288057416 1 0 0 0 0 0 0 0 2135367857 129464361 2027106739 752017710 191066840 1720546729 1218737815 195884204 769435269 1323407982 461540104 1158010653 1802155292 1669545497 929798975 483941620
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0789Value
def ProductNode0790 : WideExact := ProductNode0773 + ProductNode0789
theorem ProductNode0790Value : ProductNode0790 = (word 344523691 519885151 799526760 1752235779 1802155292 1669545497 929798975 483941620) := by
  unfold ProductNode0790
  rw [ProductNode0773Value,ProductNode0789Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1722572069 1343960816 337986656 594225126 0 0 0 0 1 0 0 0 0 0 0 0 769435269 1323407982 461540104 1158010653 1802155292 1669545497 929798975 483941620 344523691 519885151 799526760 1752235779 1802155292 1669545497 929798975 483941620
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0790Value
def ProductNode0791 : WideExact := ProductNode0770 * ProductNode0790
theorem ProductNode0791Value : ProductNode0791 = (word 808262929 466447826 1504836644 1197006468 1848241994 452714639 1290819320 1197316343) := by
  unfold ProductNode0791
  rw [ProductNode0770Value,ProductNode0790Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 344523691 519885151 799526760 1752235779 1802155292 1669545497 929798975 483941620 808262929 466447826 1504836644 1197006468 1848241994 452714639 1290819320 1197316343
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0791Value
def ProductNode0792 : WideExact := ProductNode0791 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0792Value : ProductNode0792 = (word 808262929 466447826 1504836644 1197006468 1848241994 452714639 1290819320 1197316343) := by
  unfold ProductNode0792
  rw [ProductNode0791Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0792Value
def ProductNode0793 : WideExact := ProductNode0783 + ProductNode0792
theorem ProductNode0793Value : ProductNode0793 = (word 658971952 360232106 2040021011 436395852 1880244366 430371870 1410835172 1949084780) := by
  unfold ProductNode0793
  rw [ProductNode0783Value,ProductNode0792Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1998192670 2041267927 535184367 1386873031 32002372 2125140878 120015852 751768437 1 0 0 0 0 0 0 0 808262929 466447826 1504836644 1197006468 1848241994 452714639 1290819320 1197316343 658971952 360232106 2040021011 436395852 1880244366 430371870 1410835172 1949084780
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0793Value
def ProductNode0794 : WideExact := ProductNode0780 + ProductNode0793
theorem ProductNode0794Value : ProductNode0794 = (word 465875987 1786848180 371635001 1391112598 1483888615 334141287 1745124416 414751856) := by
  unfold ProductNode0794
  rw [ProductNode0780Value,ProductNode0793Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1954387682 1426616074 479097637 954716746 1751127896 2051253064 334289244 613150723 1 0 0 0 0 0 0 0 658971952 360232106 2040021011 436395852 1880244366 430371870 1410835172 1949084780 465875987 1786848180 371635001 1391112598 1483888615 334141287 1745124416 414751856
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0794Value
def ProductNode0795 : WideExact := ProductNode0769 + ProductNode0794
theorem ProductNode0795Value : ProductNode0795 = (word 1965387749 2136847301 1572789977 1392680259 728035391 1933076022 2002291740 1532549456) := by
  unfold ProductNode0795
  rw [ProductNode0769Value,ProductNode0794Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1499511762 349999121 1201154976 1567661 1391630423 1598934735 257167324 1117797600 1 0 0 0 0 0 0 0 465875987 1786848180 371635001 1391112598 1483888615 334141287 1745124416 414751856 1965387749 2136847301 1572789977 1392680259 728035391 1933076022 2002291740 1532549456
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0795Value
def ProductNode0796 : WideExact := ProductNode0755 * ProductNode0795
theorem ProductNode0796Value : ProductNode0796 = (word 793925374 804641596 1306258925 489695700 2058768131 926123619 1735755969 95784341) := by
  unfold ProductNode0796
  rw [ProductNode0755Value,ProductNode0795Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 134217728 0 0 0 0 0 0 0 1965387749 2136847301 1572789977 1392680259 728035391 1933076022 2002291740 1532549456 793925374 804641596 1306258925 489695700 2058768131 926123619 1735755969 95784341
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0796Value
def ProductNode0797 : WideExact := (TerminalChallenges ⟨24,by omega⟩) + (word 1 0 0 0 0 0 0 0)
theorem ProductNode0797Value : ProductNode0797 = (word 1670970355 1832283886 2084695798 1122047282 0 0 0 0) := by
  unfold ProductNode0797
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1670970355 1832283886 2084695798 1122047282 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0797Value
def ProductNode0798 : WideExact := (TerminalChallenges ⟨24,by omega⟩) * (word 1 0 0 0 0 0 0 0)
theorem ProductNode0798Value : ProductNode0798 = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) := by
  unfold ProductNode0798
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0798Value
def ProductNode0799 : WideExact := ProductNode0798 + ProductNode0798
theorem ProductNode0799Value : ProductNode0799 = (word 1194457061 1517084125 2021907949 96610917 0 0 0 0) := by
  unfold ProductNode0799
  rw [ProductNode0798Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1194457061 1517084125 2021907949 96610917 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0799Value
def ProductNode0800 : WideExact := ProductNode0797 - ProductNode0799
theorem ProductNode0800Value : ProductNode0800 = (word 476513294 315199761 62787849 1025436365 0 0 0 0) := by
  unfold ProductNode0800
  rw [ProductNode0797Value,ProductNode0799Value]
  exact product_sub (word 1670970355 1832283886 2084695798 1122047282 0 0 0 0) (word 1194457061 1517084125 2021907949 96610917 0 0 0 0) (word 476513294 315199761 62787849 1025436365 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 476513294 315199761 62787849 1025436365 0 0 0 0 1 0 0 0 0 0 0 0 1194457061 1517084125 2021907949 96610917 0 0 0 0 1670970355 1832283886 2084695798 1122047282 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0800Value
def ProductNode0801 : WideExact := (TerminalChallenges ⟨23,by omega⟩) + ProductNode0798
theorem ProductNode0801Value : ProductNode0801 = (word 808598063 3536708 4505177 1102173183 0 0 0 0) := by
  unfold ProductNode0801
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  rw [ProductNode0798Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1285111356 318736469 67293026 2127609548 0 0 0 0 1 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 808598063 3536708 4505177 1102173183 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0801Value
def ProductNode0802 : WideExact := (TerminalChallenges ⟨23,by omega⟩) * ProductNode0798
theorem ProductNode0802Value : ProductNode0802 = (word 801196179 2085945311 1073682614 287412002 0 0 0 0) := by
  unfold ProductNode0802
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  rw [ProductNode0798Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 801196179 2085945311 1073682614 287412002 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0802Value
def ProductNode0803 : WideExact := ProductNode0802 + ProductNode0802
theorem ProductNode0803Value : ProductNode0803 = (word 1602392358 2024406975 2147365228 574824004 0 0 0 0) := by
  unfold ProductNode0803
  rw [ProductNode0802Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 801196179 2085945311 1073682614 287412002 0 0 0 0 1 0 0 0 0 0 0 0 801196179 2085945311 1073682614 287412002 0 0 0 0 1602392358 2024406975 2147365228 574824004 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0803Value
def ProductNode0804 : WideExact := ProductNode0801 - ProductNode0803
theorem ProductNode0804Value : ProductNode0804 = (word 1353689352 126613380 4623596 527349179 0 0 0 0) := by
  unfold ProductNode0804
  rw [ProductNode0801Value,ProductNode0803Value]
  exact product_sub (word 808598063 3536708 4505177 1102173183 0 0 0 0) (word 1602392358 2024406975 2147365228 574824004 0 0 0 0) (word 1353689352 126613380 4623596 527349179 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1353689352 126613380 4623596 527349179 0 0 0 0 1 0 0 0 0 0 0 0 1602392358 2024406975 2147365228 574824004 0 0 0 0 808598063 3536708 4505177 1102173183 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0804Value
def ProductNode0805 : WideExact := (TerminalChallenges ⟨22,by omega⟩) + ProductNode0802
theorem ProductNode0805Value : ProductNode0805 = (word 133752233 1135498891 1909980273 805387971 0 0 0 0) := by
  unfold ProductNode0805
  rw [show (TerminalChallenges ⟨22,by omega⟩) = (word 1480039701 1197037227 836297659 517975969 0 0 0 0) from rfl]
  rw [ProductNode0802Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1480039701 1197037227 836297659 517975969 0 0 0 0 1 0 0 0 0 0 0 0 801196179 2085945311 1073682614 287412002 0 0 0 0 133752233 1135498891 1909980273 805387971 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0805Value
def ProductNode0806 : WideExact := (TerminalChallenges ⟨22,by omega⟩) * ProductNode0802
theorem ProductNode0806Value : ProductNode0806 = (word 323404003 1257006023 318369900 982755795 0 0 0 0) := by
  unfold ProductNode0806
  rw [show (TerminalChallenges ⟨22,by omega⟩) = (word 1480039701 1197037227 836297659 517975969 0 0 0 0) from rfl]
  rw [ProductNode0802Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1480039701 1197037227 836297659 517975969 0 0 0 0 801196179 2085945311 1073682614 287412002 0 0 0 0 323404003 1257006023 318369900 982755795 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0806Value
def ProductNode0807 : WideExact := ProductNode0806 + ProductNode0806
theorem ProductNode0807Value : ProductNode0807 = (word 646808006 366528399 636739800 1965511590 0 0 0 0) := by
  unfold ProductNode0807
  rw [ProductNode0806Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 323404003 1257006023 318369900 982755795 0 0 0 0 1 0 0 0 0 0 0 0 323404003 1257006023 318369900 982755795 0 0 0 0 646808006 366528399 636739800 1965511590 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0807Value
def ProductNode0808 : WideExact := ProductNode0805 - ProductNode0807
theorem ProductNode0808Value : ProductNode0808 = (word 1634427874 768970492 1273240473 987360028 0 0 0 0) := by
  unfold ProductNode0808
  rw [ProductNode0805Value,ProductNode0807Value]
  exact product_sub (word 133752233 1135498891 1909980273 805387971 0 0 0 0) (word 646808006 366528399 636739800 1965511590 0 0 0 0) (word 1634427874 768970492 1273240473 987360028 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1634427874 768970492 1273240473 987360028 0 0 0 0 1 0 0 0 0 0 0 0 646808006 366528399 636739800 1965511590 0 0 0 0 133752233 1135498891 1909980273 805387971 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0808Value
def ProductNode0809 : WideExact := (TerminalChallenges ⟨21,by omega⟩) + ProductNode0806
theorem ProductNode0809Value : ProductNode0809 = (word 367847111 1286763100 765132501 1021523927 0 0 0 0) := by
  unfold ProductNode0809
  rw [show (TerminalChallenges ⟨21,by omega⟩) = (word 44443108 29757077 446762601 38768132 0 0 0 0) from rfl]
  rw [ProductNode0806Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 44443108 29757077 446762601 38768132 0 0 0 0 1 0 0 0 0 0 0 0 323404003 1257006023 318369900 982755795 0 0 0 0 367847111 1286763100 765132501 1021523927 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0809Value
def ProductNode0810 : WideExact := (TerminalChallenges ⟨21,by omega⟩) * ProductNode0806
theorem ProductNode0810Value : ProductNode0810 = (word 1787248603 1213195680 1863519547 1713855030 0 0 0 0) := by
  unfold ProductNode0810
  rw [show (TerminalChallenges ⟨21,by omega⟩) = (word 44443108 29757077 446762601 38768132 0 0 0 0) from rfl]
  rw [ProductNode0806Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 44443108 29757077 446762601 38768132 0 0 0 0 323404003 1257006023 318369900 982755795 0 0 0 0 1787248603 1213195680 1863519547 1713855030 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0810Value
def ProductNode0811 : WideExact := ProductNode0810 + ProductNode0810
theorem ProductNode0811Value : ProductNode0811 = (word 1427013559 278907713 1579555447 1280226413 0 0 0 0) := by
  unfold ProductNode0811
  rw [ProductNode0810Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1787248603 1213195680 1863519547 1713855030 0 0 0 0 1 0 0 0 0 0 0 0 1787248603 1213195680 1863519547 1713855030 0 0 0 0 1427013559 278907713 1579555447 1280226413 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0811Value
def ProductNode0812 : WideExact := ProductNode0809 - ProductNode0811
theorem ProductNode0812Value : ProductNode0812 = (word 1088317199 1007855387 1333060701 1888781161 0 0 0 0) := by
  unfold ProductNode0812
  rw [ProductNode0809Value,ProductNode0811Value]
  exact product_sub (word 367847111 1286763100 765132501 1021523927 0 0 0 0) (word 1427013559 278907713 1579555447 1280226413 0 0 0 0) (word 1088317199 1007855387 1333060701 1888781161 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1088317199 1007855387 1333060701 1888781161 0 0 0 0 1 0 0 0 0 0 0 0 1427013559 278907713 1579555447 1280226413 0 0 0 0 367847111 1286763100 765132501 1021523927 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0812Value
def ProductNode0813 : WideExact := (TerminalChallenges ⟨20,by omega⟩) + ProductNode0810
theorem ProductNode0813Value : ProductNode0813 = (word 1445722220 1251449170 255879048 1373129851 0 0 0 0) := by
  unfold ProductNode0813
  rw [show (TerminalChallenges ⟨20,by omega⟩) = (word 1805957264 38253490 539843148 1806758468 0 0 0 0) from rfl]
  rw [ProductNode0810Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1805957264 38253490 539843148 1806758468 0 0 0 0 1 0 0 0 0 0 0 0 1787248603 1213195680 1863519547 1713855030 0 0 0 0 1445722220 1251449170 255879048 1373129851 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0813Value
def ProductNode0814 : WideExact := (TerminalChallenges ⟨20,by omega⟩) * ProductNode0810
theorem ProductNode0814Value : ProductNode0814 = (word 1200092281 498670947 1475471135 260781412 0 0 0 0) := by
  unfold ProductNode0814
  rw [show (TerminalChallenges ⟨20,by omega⟩) = (word 1805957264 38253490 539843148 1806758468 0 0 0 0) from rfl]
  rw [ProductNode0810Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1805957264 38253490 539843148 1806758468 0 0 0 0 1787248603 1213195680 1863519547 1713855030 0 0 0 0 1200092281 498670947 1475471135 260781412 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0814Value
def ProductNode0815 : WideExact := ProductNode0814 + ProductNode0814
theorem ProductNode0815Value : ProductNode0815 = (word 252700915 997341894 803458623 521562824 0 0 0 0) := by
  unfold ProductNode0815
  rw [ProductNode0814Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1200092281 498670947 1475471135 260781412 0 0 0 0 1 0 0 0 0 0 0 0 1200092281 498670947 1475471135 260781412 0 0 0 0 252700915 997341894 803458623 521562824 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0815Value
def ProductNode0816 : WideExact := ProductNode0813 - ProductNode0815
theorem ProductNode0816Value : ProductNode0816 = (word 1193021305 254107276 1599904072 851567027 0 0 0 0) := by
  unfold ProductNode0816
  rw [ProductNode0813Value,ProductNode0815Value]
  exact product_sub (word 1445722220 1251449170 255879048 1373129851 0 0 0 0) (word 252700915 997341894 803458623 521562824 0 0 0 0) (word 1193021305 254107276 1599904072 851567027 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1193021305 254107276 1599904072 851567027 0 0 0 0 1 0 0 0 0 0 0 0 252700915 997341894 803458623 521562824 0 0 0 0 1445722220 1251449170 255879048 1373129851 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0816Value
def ProductNode0817 : WideExact := (TerminalChallenges ⟨19,by omega⟩) + ProductNode0814
theorem ProductNode0817Value : ProductNode0817 = (word 339988160 1837836726 1352960307 1652768112 0 0 0 0) := by
  unfold ProductNode0817
  rw [show (TerminalChallenges ⟨19,by omega⟩) = (word 1287379526 1339165779 2024972819 1391986700 0 0 0 0) from rfl]
  rw [ProductNode0814Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1287379526 1339165779 2024972819 1391986700 0 0 0 0 1 0 0 0 0 0 0 0 1200092281 498670947 1475471135 260781412 0 0 0 0 339988160 1837836726 1352960307 1652768112 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0817Value
def ProductNode0818 : WideExact := (TerminalChallenges ⟨19,by omega⟩) * ProductNode0814
theorem ProductNode0818Value : ProductNode0818 = (word 28146652 747223245 1704146594 1782187806 0 0 0 0) := by
  unfold ProductNode0818
  rw [show (TerminalChallenges ⟨19,by omega⟩) = (word 1287379526 1339165779 2024972819 1391986700 0 0 0 0) from rfl]
  rw [ProductNode0814Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1287379526 1339165779 2024972819 1391986700 0 0 0 0 1200092281 498670947 1475471135 260781412 0 0 0 0 28146652 747223245 1704146594 1782187806 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0818Value
def ProductNode0819 : WideExact := ProductNode0818 + ProductNode0818
theorem ProductNode0819Value : ProductNode0819 = (word 56293304 1494446490 1260809541 1416891965 0 0 0 0) := by
  unfold ProductNode0819
  rw [ProductNode0818Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 28146652 747223245 1704146594 1782187806 0 0 0 0 1 0 0 0 0 0 0 0 28146652 747223245 1704146594 1782187806 0 0 0 0 56293304 1494446490 1260809541 1416891965 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0819Value
def ProductNode0820 : WideExact := ProductNode0817 - ProductNode0819
theorem ProductNode0820Value : ProductNode0820 = (word 283694856 343390236 92150766 235876147 0 0 0 0) := by
  unfold ProductNode0820
  rw [ProductNode0817Value,ProductNode0819Value]
  exact product_sub (word 339988160 1837836726 1352960307 1652768112 0 0 0 0) (word 56293304 1494446490 1260809541 1416891965 0 0 0 0) (word 283694856 343390236 92150766 235876147 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 283694856 343390236 92150766 235876147 0 0 0 0 1 0 0 0 0 0 0 0 56293304 1494446490 1260809541 1416891965 0 0 0 0 339988160 1837836726 1352960307 1652768112 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0820Value
def ProductNode0821 : WideExact := (TerminalChallenges ⟨18,by omega⟩) + ProductNode0818
theorem ProductNode0821Value : ProductNode0821 = (word 500392667 43685328 171997496 1168237174 0 0 0 0) := by
  unfold ProductNode0821
  rw [show (TerminalChallenges ⟨18,by omega⟩) = (word 472246015 1443945730 615334549 1533533015 0 0 0 0) from rfl]
  rw [ProductNode0818Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 472246015 1443945730 615334549 1533533015 0 0 0 0 1 0 0 0 0 0 0 0 28146652 747223245 1704146594 1782187806 0 0 0 0 500392667 43685328 171997496 1168237174 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0821Value
def ProductNode0822 : WideExact := (TerminalChallenges ⟨18,by omega⟩) * ProductNode0818
theorem ProductNode0822Value : ProductNode0822 = (word 558780396 17013232 1970533767 190525330 0 0 0 0) := by
  unfold ProductNode0822
  rw [show (TerminalChallenges ⟨18,by omega⟩) = (word 472246015 1443945730 615334549 1533533015 0 0 0 0) from rfl]
  rw [ProductNode0818Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 472246015 1443945730 615334549 1533533015 0 0 0 0 28146652 747223245 1704146594 1782187806 0 0 0 0 558780396 17013232 1970533767 190525330 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0822Value
def ProductNode0823 : WideExact := ProductNode0822 + ProductNode0822
theorem ProductNode0823Value : ProductNode0823 = (word 1117560792 34026464 1793583887 381050660 0 0 0 0) := by
  unfold ProductNode0823
  rw [ProductNode0822Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 558780396 17013232 1970533767 190525330 0 0 0 0 1 0 0 0 0 0 0 0 558780396 17013232 1970533767 190525330 0 0 0 0 1117560792 34026464 1793583887 381050660 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0823Value
def ProductNode0824 : WideExact := ProductNode0821 - ProductNode0823
theorem ProductNode0824Value : ProductNode0824 = (word 1530315522 9658864 525897256 787186514 0 0 0 0) := by
  unfold ProductNode0824
  rw [ProductNode0821Value,ProductNode0823Value]
  exact product_sub (word 500392667 43685328 171997496 1168237174 0 0 0 0) (word 1117560792 34026464 1793583887 381050660 0 0 0 0) (word 1530315522 9658864 525897256 787186514 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1530315522 9658864 525897256 787186514 0 0 0 0 1 0 0 0 0 0 0 0 1117560792 34026464 1793583887 381050660 0 0 0 0 500392667 43685328 171997496 1168237174 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0824Value
end AspisRefine.PinnedArithmetic
